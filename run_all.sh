#!/usr/bin/env bash
# Reproduces every computational result in the paper. Run from the project root:
#     bash run_all.sh
# Logs are written to output/. Reference logs from the author's run are in expected_output/.
set -u
mkdir -p output
status=0

echo "[1/5] Building the Lean library (kernel check of every proof)"
# Lean prints one warning per Mathlib import about its newer module system. They are harmless and
# number in the thousands, so they are left out of the log.
lake build 2>&1 | grep -v "designed for use with the module system" > output/01_lean_build.log
if [ ${PIPESTATUS[0]} -eq 0 ] && ! grep -q "error" output/01_lean_build.log; then echo "      build succeeded"; else echo "      BUILD FAILED, see output/01_lean_build.log"; status=1; fi
if grep -q "declaration uses .sorry" output/01_lean_build.log; then echo "      UNFINISHED PROOF FOUND"; status=1; fi

echo "[2/5] Axiom audit of every theorem in the library"
lake env lean checks/AxiomAudit.lean > output/02_axiom_audit.log 2>&1
if [ $? -eq 0 ]; then grep "AXIOM AUDIT" output/02_axiom_audit.log | sed 's/^/      /'; else echo "      AXIOM AUDIT FAILED, see output/02_axiom_audit.log"; status=1; fi

echo "[3/5] Numerical checks for Leland's Table II (Table 3 of the paper)"
# Use a Python that can import numpy: uv first, then python3, python and the Windows launcher py.
# Each candidate is tested first, because on Windows python3 can be a placeholder that only
# prints "Python was not found", and some terminals (such as MSYS2) do not see uv.
PY=""
if command -v uv > /dev/null 2>&1 && uv run --frozen python -c "import numpy" > /dev/null 2>&1; then
  PY="uv run --frozen python"
else
  for cand in python3 python "py -3"; do
    if $cand -c "import numpy" > /dev/null 2>&1; then PY="$cand"; break; fi
  done
fi
if [ -z "$PY" ]; then
  echo "      NO USABLE PYTHON: none of uv, python3, python or py could import numpy."
  echo "      See Instructions to Replicators in README.md."
  status=1
else
  echo "      Python used: $PY"
  for s in sweep ushape leverage_proof_check market_ratio_fixed_coupon; do
    if ! $PY numerical/$s.py > output/03_$s.log 2>&1; then
      echo "      $s.py FAILED. Last lines of output/03_$s.log:"
      tail -n 5 output/03_$s.log | sed 's/^/        /'
      status=1
    fi
  done
  grep -c "strict sign holds everywhere" output/03_sweep.log | sed 's/^/      signs that hold strictly at every grid point: /'
  grep "FAILS" output/03_sweep.log && status=1
fi

# Steps 4 and 5 compile files that are not part of the library. The import of all of Mathlib is
# replaced by the modules in checks/mathlib_modules.txt, so that a full Mathlib build is not needed.
compile_block () {   # $1 = source file, $2 = work file, $3 = log file
  lake env lean "$2" > "$3" 2>&1; rc=$?
  n=$(grep -c "declaration uses .sorry" "$3")
  if [ $rc -eq 0 ]; then echo "      $(basename "$1"): compiles, proofs left open: $n"; else echo "      $(basename "$1"): does not compile"; fi
}
mkdir -p output/work

echo "[4/5] Teaching illustrations (Section 4) and the first AI experiment (Section 3)"
for f in illustrations/AuditVersion1.lean illustrations/AuditVersion2.lean illustrations/AuditVersion3.lean; do
  compile_block "$f" "$f" "output/04_$(basename "$f" .lean).log"
done
for f in experiment/runA_fable.lean experiment/runB_sonnet.lean experiment/runC_haiku.lean; do
  w="output/work/$(basename "$f")"
  { cat checks/mathlib_modules.txt; grep -v "^import Mathlib$" "$f"; } > "$w"
  compile_block "$f" "$w" "output/04_$(basename "$f" .lean).log"
done

echo "[5/5] Second AI experiment (Section 7, Table 5): compile the archived replies"
for f in experiment_profitability/run1_fable.md experiment_profitability/run2_opus.md experiment_profitability/run3_sonnet.md experiment_profitability/run4_haiku.md; do
  w="output/work/$(basename "$f" .md).lean"
  { cat checks/mathlib_modules.txt; awk '/^```lean/{f=1;next} /^```/{f=0} f' "$f" | grep -v "^import Mathlib$"; } > "$w"
  compile_block "$f" "$w" "output/05_$(basename "$f" .md).log"
done

if [ $status -eq 0 ]; then echo "ALL REQUIRED CHECKS PASSED"; else echo "SOME REQUIRED CHECKS FAILED"; fi
exit $status
