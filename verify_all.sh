#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
WITH_SAT=0
if [[ "${1:-}" == "--with-sat" ]]; then WITH_SAT=1; fi

LEAN="${LEAN_BIN:-$(command -v lean || true)}"
if [[ -z "$LEAN" ]]; then
  echo "ERROR: lean 4 not found in PATH (set LEAN_BIN=/path/to/lean)" >&2
  exit 1
fi

echo '=== 1. Checking Lean modules and defensive cover ==='
LEAN_PATH="$(mktemp -d)"
export LEAN_PATH
trap 'rm -rf "$LEAN_PATH"' EXIT
# Quick review: build only the shared Keccak round from source, skipping
# unrelated large enumerations. The full gate imports the entire module.
mods=(Sha2ScheduleAndRecords Blake3)
if [[ ${1:-} == --board ]]; then
  awk '/^namespace |^end HashFrontier/; /^def rcGenAux /{p=1} /^def digAsym /{p=0} p' \
    "$ROOT/proofs/Keccak.lean" > "$LEAN_PATH/Keccak.lean"
  "$LEAN" -j1 -R "$LEAN_PATH" -o "$LEAN_PATH/Keccak.olean" "$LEAN_PATH/Keccak.lean"
else
  mods+=(Keccak Chi5DerivativeLinearization Sha2DoubleClaw SlhDsaAttacks Blake3R4Weaknesses BigThreeSafety UnifiedCryptanalysisTheory Wave3SymmetricBarriers KeccakDoor3Universal)
  mods+=(Blake3FoldAndParityObstructions Blake3R2MsbEraserAndFactP Blake3ArxC3Algebra Blake3R3RotSlideAndSignLaws)
  mods+=(Sha256ExpansionBijectionAndExtensionBarriers Sha2WeirdTransformationsAndClaws Sha256KShiftSameCVBarriers Sha256RotationEquivarianceAndBidirectionalInvariants Gc2BitSound Sha256QuotientAndGaugeBijection Sha256R40QuotientAndObstructions Sha256NoetherMod15 Sha256R39Q2bAlgebra Sha256R39SuperconductorBit13AndD11 Sha256R39M9AdjointAndE8HyperAlgebra Sha256R39ModeCAndStep17Barriers)
fi
for m in "${mods[@]}" Spec Encoding Permutation Frontier; do
  f="$ROOT/proofs/$m.lean"
  name="$(basename "$f")"
  if grep -qE '^\s*(sorry|admit)\b|by\s+(sorry|admit|native_decide)\b' "$f"; then
    echo "FAIL: forbidden sorry/admit/native_decide in $name" >&2
    exit 1
  fi
  printf "  Compiling %-36s ... " "$name"
  out="$("$LEAN" -j1 -R "$ROOT/proofs" -o "$LEAN_PATH/$m.olean" "$f" 2>&1)" || { echo "$out" >&2; exit 1; }
  if grep -qE 'sorryAx|Lean\.ofReduceBool' <<<"$out"; then
    echo "FAIL (axiom check)" >&2
    echo "$out" >&2
    exit 1
  fi
  if [[ $m == Frontier ]]; then
    diff -u - <(printf '%s\n' "$out") <<'AXIOMS'
'HashFrontier.D1.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'HashFrontier.D2.cover' depends on axioms: [propext, Quot.sound]
'HashFrontier.D3.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'HashFrontier.D4.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'HashFrontier.D5.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'HashFrontier.D6.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
AXIOMS
    printf '\n%s\n' "$out"
  else
    echo OK
  fi
done
if [[ ${1:-} == --board ]]; then exit 0; fi

echo "=== 2. Running tool KAT, truth-table, & solver self-tests ==="
python3 "$ROOT/tools/_sat_core.py"
python3 "$ROOT/tools/audit_omergoldz_blake3_r3.py"
python3 "$ROOT/tools/blake3_r3_shorter_auditor.py" --self-test
python3 "$ROOT/tools/qrom_bounds_auditor.py" --self-test
python3 "$ROOT/tools/blake3_arx_sat.py" --self-test
python3 "$ROOT/tools/blake3_r2r3_decoupled_solver.py" --self-test
python3 "$ROOT/tools/blake3_r4_defensive_audit.py" --self-test
python3 "$ROOT/tools/blake3_r4_weakness_auditor.py" --self-test
python3 "$ROOT/tools/blake3_multiblock_chaining_auditor.py" --self-test
python3 "$ROOT/tools/blake3_signed_naf_auditor.py" --self-test
python3 "$ROOT/tools/blake3_signed_sat_auditor.py" --self-test
python3 "$ROOT/tools/blake3_wallen_linear_auditor.py" --self-test
python3 "$ROOT/tools/mix64_blake3_auditor.py" --self-test
python3 "$ROOT/tools/keccak_door3_rot24_auditor.py" --self-test
python3 "$ROOT/tools/slincs_vnext_ref_audit.py" --self-test
python3 "$ROOT/tools/slh_dsa_keccak_auditor.py" --self-test
python3 "$ROOT/tools/sha2_naf_schedule_sat.py" --self-test
python3 "$ROOT/tools/sha2_tail_auditor.py" --self-test
python3 "$ROOT/tools/sha2_domino_solver.py" --self-test
python3 "$ROOT/tools/sha256_r39_sub80_barriers_auditor.py" --self-test
python3 "$ROOT/tools/sha256_r39_sub80_nonmin_auditor.py" --self-test
python3 "$ROOT/tools/sha3_w_inf_auditor.py" --self-test
python3 "$ROOT/tools/sha3_bilinear_connector.py" --self-test

echo "=== 3. Checking C sweeper compilation (both 2r & fast 3r HAS_DA3_L paths) ==="
if command -v cc >/dev/null 2>&1; then
  TMPH="$(mktemp /tmp/subspace_test_XXXXXX.h)"
  TMPB="$(mktemp /tmp/sha3_sweeper_test_XXXXXX)"
  cat > "$TMPH" << 'EOF'
#define RATE_LANES 17
#define NBASIS 1
static const uint64_t M0_L[17] = {0};
static const uint64_t DM_L[17] = {0};
static const uint64_t BASIS[1][17] = {{0}};
EOF
  cc -O3 -Wall -Wextra -fopenmp -DSUBSPACE_HEADER="\"$TMPH\"" "$ROOT/tools/sha3_sweeper.c" -o "$TMPB" -lm
  cat >> "$TMPH" << 'EOF'
#define HAS_DA3_L 1
static const uint64_t DA3_L[25] = {0};
EOF
  cc -O3 -Wall -Wextra -fopenmp -DSUBSPACE_HEADER="\"$TMPH\"" "$ROOT/tools/sha3_sweeper.c" -o "$TMPB" -lm
  rm -f "$TMPH" "$TMPB"
  echo "  tools/sha3_sweeper.c: CLEAN COMPILE PASS (2r + fast 3r)!"
else
  echo "  SKIP (cc not installed)"
fi
if command -v g++ >/dev/null 2>&1; then
  TMPCPP="$(mktemp /tmp/sha3_a4_kv_test_XXXXXX)"
  g++ -O3 -Wall -Wextra -std=c++20 -fopenmp "$ROOT/tools/sha3_a4_kv_sweeper.cpp" -o "$TMPCPP"
  "$TMPCPP" --hw 2 | grep -q 'killed=20000/20000'
  rm -f "$TMPCPP"
  echo "  tools/sha3_a4_kv_sweeper.cpp: CLEAN COMPILE & 1.28M hw=2 PASS!"
  TMPXOF="$(mktemp /tmp/b3_xof64_pnb_test_XXXXXX)"
  g++ -O3 -Wall -Wextra -std=c++20 -fopenmp "$ROOT/tools/blake3_xof64_pnb_auditor.cpp" -o "$TMPXOF"
  "$TMPXOF" --self-test
  rm -f "$TMPXOF"
fi

echo "=== 4. Validating JSON datasets ==="
python3 - "$ROOT" << 'PYEOF'
import json, glob, sys, os
for p in sorted(glob.glob(os.path.join(sys.argv[1], "datasets", "*.json"))):
    d = json.load(open(p))
    print(f"  {os.path.basename(p)}: valid JSON ({len(d)} top keys)")
PYEOF

if [[ "$WITH_SAT" -eq 1 ]]; then
  echo "=== 5. Replaying fast live SAT / drat-trim certificates ==="
  python3 "$ROOT/tools/blake3_arx_sat.py" --cipher blake3 --half-rounds 5 --iv fixed --target full --active-words 10,13 --msb-only --max-w -1 --drat-out /tmp/v_b3.drat
  python3 "$ROOT/tools/blake3_arx_sat.py" --g-audit g-fold-floor --delta 0x80000000 --max-hw 3 --drat-out /tmp/v_b3_g.drat
  python3 "$ROOT/tools/sha2_naf_schedule_sat.py" --arch sha256 --rounds 39 --quiet-start 16 --quiet-len 13 --max-naf 2 --drat-out /tmp/v_s256.drat
  python3 "$ROOT/tools/sha2_tail_auditor.py" --verify-preset k31-naf5 --check-t10-17
  python3 "$ROOT/tools/sha3_w_inf_auditor.py" --audit-hw 1 --drat-out /tmp/v_s3.drat
  python3 "$ROOT/tools/sha3_w_inf_auditor.py" --audit-a4-orbit "0,0,0;0,1,0" --drat-out /tmp/v_s3_a4.drat
  python3 "$ROOT/tools/sha3_bilinear_connector.py" --profile sha3-256 --mode 3r --max-ddt2 42 --verify-live 64
  rm -f /tmp/v_b3.drat /tmp/v_b3_g.drat /tmp/v_s256.drat /tmp/v_s3.drat /tmp/v_s3_a4.drat
fi

echo "ALL CHECKS PASSED!"
