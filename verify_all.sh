#!/usr/bin/env bash
# verify_all.sh: one-command verification of the Python suites, metadata, LaTeX, and Lean 4.37.0 library.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--python-only | --lean-only] [Lean options]

Part 1  Five deterministic Python verification suites (verify/*.py) under
        python3 -B -W error, YAML validation of lean/formalization.yaml, and
        a temp-directory LaTeX compilation check (if tectonic or pdflatex is
        installed).
Part 2  Complete 5-gate Lean 4.37.0 audit (lean/verify_all.sh):
        source hygiene, lake build --wfail, leanchecker -v kernel replay,
        135-declaration Audit.lean + full reachable AxiomSweep, and
        KernelCompare of PalomarChallenge against PalomarSolution.

  --python-only   Run Part 1 only (Python suites, YAML check, temp LaTeX check).
  --lean-only     Run Part 2 only (5-gate Lean 4.37.0 verification).
  --help          Show this text.

Options for Part 2 (--lean-only or default):
  --keep-build    Build incrementally, for example after an interrupted run.
  --skip-build    Repeat the audit on an existing build, compiling nothing.
  --build-only    Stop after Gate 2 (hygiene and lake build --wfail).
  --jobs N        Limit the number of threads for build and kernel replay.

Part 1 needs Python 3 (mpmath is installed into a temporary venv if absent).
Part 2 needs git and elan (https://github.com/leanprover/elan).
EOF
}

RUN_PYTHON=1
RUN_LEAN=1
BUILD_ONLY=0
PART1_SKIPPED=0
LEAN_ARGS=()
MODE=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --python-only|--lean-only)
      [[ -z "$MODE" || "$MODE" == "$1" ]] || { echo "Choose one verification mode" >&2; exit 2; }
      MODE="$1" ;;
  esac
  case "$1" in
    --python-only) RUN_LEAN=0 ;;
    --lean-only) RUN_PYTHON=0 ;;
    --build-only) BUILD_ONLY=1; LEAN_ARGS+=("$1") ;;
    --skip-build|--keep-build|--jobs=*) LEAN_ARGS+=("$1") ;;
    --jobs)
      [[ $# -ge 2 ]] || { echo "--jobs needs a positive integer" >&2; exit 2; }
      LEAN_ARGS+=("--jobs" "$2")
      shift
      ;;
    -h|--help) usage; exit 0 ;;
    *) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
  shift
done
if [[ "${#LEAN_ARGS[@]}" -gt 0 && "$RUN_LEAN" -eq 0 ]]; then
  echo "Lean build options cannot be combined with --python-only" >&2
  exit 2
fi

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_VERIFY="$DIR/lean/verify_all.sh"
PYTHON="${PYTHON:-python3}"

command -v "$PYTHON" >/dev/null || { echo "$PYTHON not found. Python 3 is required." >&2; exit 1; }
if [[ "$RUN_LEAN" -eq 1 ]]; then
  if ! PATH="$HOME/.elan/bin:$PATH" command -v lake >/dev/null; then
    echo "lake not found. Install elan (https://github.com/leanprover/elan)," >&2
    echo "or run only the Python checks: ./verify_all.sh --python-only" >&2
    exit 1
  fi
fi

PYTHON_RESULT="not run"
LEAN_RESULT="not run"

if [[ "$RUN_PYTHON" -eq 1 ]]; then
  echo "=== Part 1: Deterministic Python suites, YAML check, and temp-dir LaTeX build"
  unset PYTHONOPTIMIZE
  export PYTHONDONTWRITEBYTECODE=1
  PY_START=$SECONDS
  OUT="$(mktemp -d)"
  trap 'rm -rf "$OUT"' EXIT

  if ! "$PYTHON" -B -c 'import mpmath' 2>/dev/null; then
    echo "  Installing mpmath in a temporary environment."
    if ! { "$PYTHON" -m venv "$OUT/venv" && "$OUT/venv/bin/python" -m pip install --quiet --disable-pip-version-check mpmath; }; then
      echo "Install mpmath and retry." >&2
      exit 1
    fi
    PYTHON="$OUT/venv/bin/python"
  fi

  SCRIPTS=(
    "verify/verify_core_identities.py"
    "verify/verify_thm1_crossover.py"
    "verify/verify_thm2_binomial_law.py"
    "verify/verify_thm3_sparse_and_critical.py"
    "verify/verify_thm4_dense_window.py"
  )
  PY_JOBS="${PYTHON_JOBS:-2}"
  FAILED=0
  RUNNING=0
  PIDS=()
  NAMES=()
  for s in "${SCRIPTS[@]}"; do
    bname="$(basename "$s" .py)"
    "$PYTHON" -B -W error "$DIR/$s" >"$OUT/$bname.out" 2>"$OUT/$bname.err" &
    PIDS+=("$!")
    NAMES+=("$s")
    RUNNING=$((RUNNING + 1))
    if [[ "$PY_JOBS" -gt 0 && "$RUNNING" -ge "$PY_JOBS" ]]; then
      if wait "${PIDS[0]}"; then
        echo "  PASS: ${NAMES[0]}"
      else
        echo "  FAIL: ${NAMES[0]}" >&2
        cat "$OUT/$(basename "${NAMES[0]}" .py).out" "$OUT/$(basename "${NAMES[0]}" .py).err" >&2
        FAILED=1
      fi
      PIDS=("${PIDS[@]:1}")
      NAMES=("${NAMES[@]:1}")
      RUNNING=$((RUNNING - 1))
    fi
  done
  for i in "${!PIDS[@]}"; do
    if wait "${PIDS[$i]}"; then
      echo "  PASS: ${NAMES[$i]}"
    else
      echo "  FAIL: ${NAMES[$i]}" >&2
      cat "$OUT/$(basename "${NAMES[$i]}" .py).out" "$OUT/$(basename "${NAMES[$i]}" .py).err" >&2
      FAILED=1
    fi
  done

  if [[ "$FAILED" -ne 0 ]]; then
    echo "PYTHON CHECKS FAILED" >&2
    exit 1
  fi

  if command -v ruby >/dev/null 2>&1; then
    ruby -ryaml -e 'YAML.safe_load(File.read(ARGV[0]))' "$DIR/lean/formalization.yaml"
    echo "  PASS: lean/formalization.yaml parsed cleanly (ruby YAML)"
  elif "$PYTHON" -B -c 'import yaml' 2>/dev/null; then
    "$PYTHON" -B -c 'import sys, yaml; yaml.safe_load(open(sys.argv[1]))' "$DIR/lean/formalization.yaml"
    echo "  PASS: lean/formalization.yaml parsed cleanly (PyYAML)"
  else
    echo "  SKIP: neither ruby nor PyYAML found for formalization.yaml validation"
    PART1_SKIPPED=1
  fi

  mkdir -p "$OUT/tex"
  cp "$DIR/paper/paper.tex" "$OUT/tex/paper.tex"
  if command -v tectonic >/dev/null 2>&1; then
    (cd "$OUT/tex" && tectonic -X compile paper.tex --keep-logs >/dev/null && test -s paper.pdf)
    echo "  PASS: paper/paper.tex temp-dir build (tectonic)"
  elif command -v pdflatex >/dev/null 2>&1; then
    (cd "$OUT/tex" && pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null && pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null && test -s paper.pdf)
    echo "  PASS: paper/paper.tex temp-dir build (pdflatex)"
  else
    echo "  SKIP: neither tectonic nor pdflatex found; skipped temp-dir LaTeX build"
    PART1_SKIPPED=1
  fi

  PY_ELAPSED=$((SECONDS - PY_START))
  if [[ "$PART1_SKIPPED" -eq 1 ]]; then
    PYTHON_RESULT="PARTIAL (${#SCRIPTS[@]} of ${#SCRIPTS[@]} scripts passed; YAML or LaTeX check skipped, $((PY_ELAPSED / 60))m $((PY_ELAPSED % 60))s)"
  else
    PYTHON_RESULT="PASS (${#SCRIPTS[@]} of ${#SCRIPTS[@]} scripts + YAML + LaTeX, $((PY_ELAPSED / 60))m $((PY_ELAPSED % 60))s)"
  fi
fi

if [[ "$RUN_LEAN" -eq 1 ]]; then
  echo
  echo "=== Part 2: Full 5-gate Lean 4.37.0 proof audit"
  [[ -x "$LEAN_VERIFY" ]] || { echo "Not found or not executable: $LEAN_VERIFY" >&2; exit 1; }
  LEAN_START=$SECONDS
  "$LEAN_VERIFY" ${LEAN_ARGS[@]+"${LEAN_ARGS[@]}"} || {
    echo "LEAN VERIFICATION FAILED" >&2
    exit 1
  }
  LEAN_ELAPSED=$((SECONDS - LEAN_START))
  if [[ "$BUILD_ONLY" -eq 1 ]]; then
    LEAN_RESULT="PASS (2 of 5 gates, gates 3-5 skipped, $((LEAN_ELAPSED / 60))m $((LEAN_ELAPSED % 60))s)"
  else
    LEAN_RESULT="PASS (5 of 5 gates, $((LEAN_ELAPSED / 60))m $((LEAN_ELAPSED % 60))s)"
  fi
fi

echo
echo "Result"
echo "  Python checks: $PYTHON_RESULT"
echo "  Lean proof:    $LEAN_RESULT"
if [[ "$RUN_PYTHON" -eq 1 && "$RUN_LEAN" -eq 1 && "$BUILD_ONLY" -eq 0 && "$PART1_SKIPPED" -eq 0 ]]; then
  echo "EVERYTHING PASSED."
elif [[ "$BUILD_ONLY" -eq 1 || "$PART1_SKIPPED" -eq 1 ]]; then
  echo "Partial verification completed (some optional checks or gates were skipped)."
else
  echo "The requested part passed."
fi
