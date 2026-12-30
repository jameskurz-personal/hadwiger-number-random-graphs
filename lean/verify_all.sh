#!/usr/bin/env bash
# verify_all.sh: one-command 5-gate verification of the HadwigerGnp Lean 4 library.
# Called by ../verify_all.sh, and can be run on its own. Works with bash 3.2 (macOS) and later.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--skip-build | --keep-build] [--build-only] [--jobs N] [--help]

Runs five gates and exits 0 only if all five pass.
  1  Toolchain and source hygiene
  2  Strict build               lake build --wfail
  3  Kernel replay              leanchecker, every module
  4  Axiom audit                #print axioms (135 declarations) + full reachable sweep
  5  Statement comparator       PalomarChallenge.lean against PalomarSolution.lean

By default the library's own build products (.lake/build) are deleted first, so
every file is compiled from source. Mathlib comes from its official build cache.

  --skip-build   Compile nothing. Lake first confirms that the existing build
                 matches the sources, then all other checks run.
  --keep-build   Build incrementally, for example after an interrupted run.
  --build-only   Stop after gate 2.
  --jobs N       Threads for the build and the replay.
  --help         Show this text.

Requires elan (https://github.com/leanprover/elan), git and Python 3.
Full logs are written to .lake/verify/.
EOF
}

SKIP_BUILD=0
KEEP_BUILD=0
BUILD_ONLY=0
JOBS=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --skip-build) SKIP_BUILD=1 ;;
    --keep-build) KEEP_BUILD=1 ;;
    --build-only) BUILD_ONLY=1 ;;
    --jobs) shift; JOBS="${1:-}"; [[ -n "$JOBS" ]] || JOBS="missing" ;;
    --jobs=*) JOBS="${1#--jobs=}"; [[ -n "$JOBS" ]] || JOBS="missing" ;;
    -h|--help) usage; exit 0 ;;
    *) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
  shift
done
if [[ -n "$JOBS" && ! "$JOBS" =~ ^[1-9][0-9]*$ ]]; then
  echo "--jobs needs a positive integer" >&2
  exit 2
fi
if [[ "$SKIP_BUILD" -eq 1 && $((KEEP_BUILD + BUILD_ONLY)) -gt 0 ]]; then
  echo "--skip-build cannot be combined with --keep-build or --build-only" >&2
  exit 2
fi

cd "$(dirname "${BASH_SOURCE[0]}")"
export PATH="$HOME/.elan/bin:$PATH"
LOGS=".lake/verify"
CONFIG="comparator_hadwiger_gnp.json"

GATE_NAMES=("Toolchain and hygiene" "Strict build (--wfail)" "Kernel replay (leanchecker)" "Axiom audit and sweep" "Statement comparator")
GATE_RESULTS=("not run" "not run" "not run" "not run" "not run")
GATE_TIMES=("-" "-" "-" "-" "-")
GATE_NOTES=("" "" "" "" "")
GATE=-1
GATE_START=0
HEARTBEAT=""

elapsed() { printf '%dh %02dm %02ds' $(($1 / 3600)) $(($1 % 3600 / 60)) $(($1 % 60)); }

summary() {
  local i
  echo
  echo "================================================================================"
  printf '%-4s %-29s %-8s %-12s %s\n' "Gate" "Check" "Result" "Time" "Detail"
  echo "--------------------------------------------------------------------------------"
  for i in 0 1 2 3 4; do
    printf '%-4s %-29s %-8s %-12s %s\n' "$((i + 1))" "${GATE_NAMES[$i]}" "${GATE_RESULTS[$i]}" "${GATE_TIMES[$i]}" "${GATE_NOTES[$i]}"
  done
  echo "================================================================================"
}

stop_heartbeat() {
  if [[ -n "$HEARTBEAT" ]]; then
    kill "$HEARTBEAT" 2>/dev/null || true
    wait "$HEARTBEAT" 2>/dev/null || true
    HEARTBEAT=""
  fi
}

finish() {
  local code=$? i passed=0
  trap - EXIT
  stop_heartbeat
  if [[ "$GATE" -lt 0 ]]; then
    exit "$code"
  fi
  if [[ "${GATE_RESULTS[$GATE]}" == "running" ]]; then
    GATE_RESULTS[GATE]="FAIL"
    GATE_TIMES[GATE]="$(elapsed $((SECONDS - GATE_START)))"
    [[ "$code" -ne 0 ]] || code=1
  fi
  for i in 0 1 2 3 4; do
    if [[ "${GATE_RESULTS[$i]}" == "PASS" ]]; then passed=$((passed + 1)); fi
  done
  summary
  if [[ "$code" -eq 0 && "$passed" -eq 5 ]]; then
    echo "ALL 5 GATES PASSED in $(elapsed "$SECONDS")."
    exit 0
  fi
  if [[ "$code" -eq 0 && "$BUILD_ONLY" -eq 1 && "$passed" -eq 2 ]]; then
    echo "Gates 1 and 2 passed. Gates 3 to 5 have NOT run: continue with --skip-build."
    exit 0
  fi
  [[ "$code" -ne 0 ]] || code=1
  echo "VERIFICATION FAILED after $(elapsed "$SECONDS"). Logs: $PWD/$LOGS" >&2
  exit "$code"
}
trap finish EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

die() { echo "  ERROR: $*" >&2; exit 1; }

begin() {
  GATE=$1
  GATE_START=$SECONDS
  GATE_RESULTS[GATE]="running"
  echo
  echo "=== Gate $((GATE + 1)) of 5: ${GATE_NAMES[$GATE]}"
}

pass() {
  GATE_RESULTS[GATE]="PASS"
  GATE_TIMES[GATE]="$(elapsed $((SECONDS - GATE_START)))"
  GATE_NOTES[GATE]="$1"
  echo "  PASS: $1"
}

run_logged() {
  local log="$LOGS/$1" code=0 start=$SECONDS
  shift
  echo "  \$ $*"
  : >"$log"
  (
    trap - EXIT
    while :; do
      for _ in 1 2 3 4 5 6 7 8 9 10 11 12; do sleep 5 >/dev/null 2>&1; done
      step="$({ grep -oE '\[[0-9]+/[0-9]+\]' "$log" || true; } | tail -n 1)"
      echo "    still running after $(elapsed $((SECONDS - start))) $step"
    done
  ) &
  HEARTBEAT=$!
  "$@" >"$log" 2>&1 || code=$?
  stop_heartbeat
  if [[ "$code" -ne 0 ]]; then
    echo "  Command failed with exit code $code. Last lines of $log:" >&2
    tail -n 25 "$log" >&2
  fi
  return "$code"
}

echo "HadwigerGnp: full 5-gate verification"

# ------------------------------------------------------------------------------
begin 0
# ------------------------------------------------------------------------------
command -v python3 >/dev/null || die "python3 not found"
command -v lake >/dev/null || die "lake not found. Install elan: https://github.com/leanprover/elan"
grep -q '^name = "hadwiger_gnp"$' lakefile.toml 2>/dev/null || die "lakefile.toml of hadwiger_gnp not found in $PWD"
mkdir -p "$LOGS"

TOOLCHAIN="$(tr -d '[:space:]' <lean-toolchain)"
[[ "$TOOLCHAIN" == "leanprover/lean4:v4.37.0" ]] || die "lean-toolchain is '$TOOLCHAIN', expected leanprover/lean4:v4.37.0"
run_logged toolchain.log lean --version || die "could not start Lean"
grep -q 'version 4\.37\.0[, )]' "$LOGS/toolchain.log" || die "Lean 4.37.0 expected, got: $(cat "$LOGS/toolchain.log")"
for tool in tools/AxiomSweep.lean tools/KernelCompare.lean; do
  [[ -f "$tool" ]] || die "$tool is missing, so gates 4 and 5 cannot run"
done

python3 -I - "$LOGS" "$CONFIG" <<'PY' || die "source hygiene check failed"
"""Checks the sources with comments removed, and lists the modules for the later gates."""
import json, pathlib, re, sys

logs, config = pathlib.Path(sys.argv[1]), sys.argv[2]
CHALLENGE = "PalomarChallenge.lean"
TOP = ["HadwigerGnp.lean", "PalomarSolution.lean", "Audit.lean", CHALLENGE]
problems = []


def code_only(text):
    """Drops line comments and (nested) block comments. String literals are kept."""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if depth == 0 and text[i] == '"':
            m = re.compile(r'"(?:\\.|[^"\\])*"', re.S).match(text, i)
            if m:
                out.append(m.group(0))
                i = m.end()
                continue
        if two == "/-":
            depth += 1
            i += 2
        elif two == "-/" and depth:
            depth -= 1
            i += 2
        elif two == "--" and depth == 0:
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            if depth == 0 or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


files = [str(p) for p in sorted(pathlib.Path("HadwigerGnp").rglob("*.lean"))] + TOP
missing = [f for f in files if not pathlib.Path(f).is_file()]
if missing or len(files) == len(TOP):
    sys.exit("  missing source files: " + (", ".join(missing) or "HadwigerGnp/*.lean"))

FORBIDDEN = ["axiom", "native_decide", "admit", "sorryAx", "ofReduceBool", "trustCompiler",
             "implemented_by", "unsafe"]
imports, lines, built_lines, stubs = {}, 0, 0, 0
for f in files:
    text = pathlib.Path(f).read_text(encoding="utf-8")
    code = code_only(text)
    lc = text.count("\n")
    lines += lc
    if f != CHALLENGE:
        built_lines += lc
    if (code.split() or [""])[0] != "module":
        problems.append(f"{f}: no `module` header")
    for number, line in enumerate(code.split("\n"), 1):
        for word in FORBIDDEN:
            if re.search(rf"\b{word}\b", line):
                problems.append(f"{f}:{number}: `{word}`")
        if "skipKernelTC" in line:
            problems.append(f"{f}:{number}: kernel check disabled")
        if re.search(r"\bsorry\b", line):
            if f == CHALLENGE:
                stubs += 1
            else:
                problems.append(f"{f}:{number}: `sorry`")
    imports[f[:-5].replace("/", ".")] = re.findall(
        r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)", code)

sol_code = code_only(pathlib.Path("PalomarSolution.lean").read_text(encoding="utf-8"))
for tok in [r"\bby\b", r"\bsorry\b", r"\bprivate\b", r"\bnative_decide\b"]:
    if re.search(tok, sol_code):
        problems.append(f"PalomarSolution.lean: forbidden token {tok}")

targets = ["HadwigerGnp", "PalomarSolution", "Audit"]
m = re.search(r"(?m)^defaultTargets\s*=\s*\[([^\]]*)\]", pathlib.Path("lakefile.toml").read_text())
if not m or not set(targets) <= set(re.findall(r'"([^"]+)"', m.group(1))):
    problems.append("lakefile.toml: default targets must include " + ", ".join(targets))
seen, todo = set(), list(targets)
while todo:
    name = todo.pop()
    if name in imports and name not in seen:
        seen.add(name)
        todo += imports[name]
for name in sorted(set(imports) - seen - {"PalomarChallenge"}):
    problems.append(f"{name}: not imported by any default target")

for name in imports["PalomarChallenge"]:
    if name.split(".")[0] != "Mathlib":
        problems.append(f"{CHALLENGE}: imports {name}, only Mathlib is allowed")
theorems = json.loads(pathlib.Path(config).read_text())["theorem_names"]
if not theorems or len(set(theorems)) != len(theorems) or stubs != len(theorems):
    problems.append(f"{CHALLENGE}: {stubs} open statements, {len(theorems)} names in {config}")

if problems:
    print("\n".join("  " + p for p in problems[:40]), file=sys.stderr)
    sys.exit(f"  {len(problems)} problem(s) found")
modules = sorted(set(imports) - {"PalomarChallenge"})
(logs / "modules.txt").write_text("\n".join(modules) + "\n")
(logs / "hygiene.txt").write_text(
    f"{len(files)} files ({built_lines:,} built / {lines:,} total lines), 0 axiom, 0 native_decide, 0 sorry in proofs"
)
PY
MODULE_COUNT="$(wc -l <"$LOGS/modules.txt" | tr -d ' ')"
pass "$(cat "$LOGS/hygiene.txt")"

# ------------------------------------------------------------------------------
begin 1
# ------------------------------------------------------------------------------
if [[ "$SKIP_BUILD" -eq 1 ]]; then
  code=0
  run_logged build.log lake build --no-build --wfail || code=$?
  [[ "$code" -ne 3 ]] || die "the existing build is missing or older than the sources. Run without --skip-build."
  [[ "$code" -eq 0 ]] || die "the existing build did not pass"
else
  if [[ ! -d ".lake/packages/mathlib/.lake/build" ]]; then
    run_logged cache.log lake exe cache get || die "lake exe cache get failed"
  else
    echo "  Mathlib prebuilt cache already present."
  fi
  if [[ "$KEEP_BUILD" -eq 0 ]]; then
    echo "  Removing .lake/build (this library only, Mathlib is kept)"
    rm -rf .lake/build
  fi
  if [[ -n "$JOBS" ]]; then
    run_logged build.log env LEAN_NUM_THREADS="$JOBS" lake build --wfail || die "lake build --wfail failed"
  else
    run_logged build.log lake build --wfail || die "lake build --wfail failed"
  fi
fi
if [[ "$SKIP_BUILD" -eq 0 ]]; then
  run_logged challenge.log lake build PalomarChallenge || die "PalomarChallenge.lean does not compile"
fi
if [[ "$SKIP_BUILD" -eq 0 ]]; then
  grep -q '^Build completed successfully' "$LOGS/build.log" || die "no success line in $LOGS/build.log"
fi
if grep -qE '(^|[[:space:]])(warning|error):' "$LOGS/build.log"; then die "warnings or errors in $LOGS/build.log"; fi
BUILD_JOBS="$(sed -n 's/^Build completed successfully (\([0-9]*\) jobs).*/\1/p' "$LOGS/build.log" | tail -n 1)"
if [[ "$SKIP_BUILD" -eq 1 ]]; then
  pass "existing build is current (0 warnings, --no-build exit 0)"
else
  pass "0 warnings, 0 errors, ${BUILD_JOBS:-?} jobs"
fi
if [[ "$BUILD_ONLY" -eq 1 ]]; then exit 0; fi

# ------------------------------------------------------------------------------
begin 2
# ------------------------------------------------------------------------------
CORES="$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)"
DEFAULT_REPLAY=$((CORES < 2 ? CORES : 2))
if [[ -n "${CI:-}" ]]; then DEFAULT_REPLAY=1; fi
REPLAY_JOBS="${JOBS:-$DEFAULT_REPLAY}"
run_logged leanchecker.log env LEAN_NUM_THREADS="$REPLAY_JOBS" \
  lake env leanchecker -v HadwigerGnp PalomarSolution Audit || die "leanchecker rejected a module"
sed -n 's/^replaying \([^ ]*\).*/\1/p' "$LOGS/leanchecker.log" | sort -u >"$LOGS/replayed.txt"
LC_ALL=C sort -u "$LOGS/modules.txt" >"$LOGS/a.txt"
LC_ALL=C sort -u "$LOGS/replayed.txt" >"$LOGS/b.txt"
NOT_REPLAYED="$(LC_ALL=C comm -23 "$LOGS/a.txt" "$LOGS/b.txt" | tr '\n' ' ')"
rm -f "$LOGS/a.txt" "$LOGS/b.txt"
[[ -z "$NOT_REPLAYED" ]] || die "modules not replayed: $NOT_REPLAYED"
pass "$MODULE_COUNT of $MODULE_COUNT modules accepted by the kernel"

# ------------------------------------------------------------------------------
begin 3
# ------------------------------------------------------------------------------
run_logged print_axioms.log lake env lean Audit.lean || die "Audit.lean failed"
run_logged axiom_sweep.log lake env lean --run tools/AxiomSweep.lean HadwigerGnp PalomarSolution Audit || die "axiom sweep failed"
python3 -I - "$LOGS" "$CONFIG" "$MODULE_COUNT" <<'PY' || die "axiom audit failed"
import json, pathlib, re, sys

logs, config, modules = pathlib.Path(sys.argv[1]), sys.argv[2], int(sys.argv[3])
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
named = (logs / "print_axioms.log").read_text()
sweep = (logs / "axiom_sweep.log").read_text()

if re.search(r"(?m)(^|\s)(warning|error)(\([^)]*\))?:|sorryAx", named):
    sys.exit("  warning, error or sorryAx in the #print axioms output")
found = {n: {a.strip() for a in axioms.split(",") if a.strip()}
         for n, axioms in re.findall(r"'(\S+)'\s+depends\s+on\s+axioms:\s*\[([^\]]*)\]", named)}
found.update({n: set() for n in re.findall(r"'(\S+)'\s+does\s+not\s+depend\s+on\s+any\s+axioms", named)})
for name, axioms in found.items():
    if not axioms <= ALLOWED:
        sys.exit(f"  {name} uses {sorted(axioms - ALLOWED)}")
source = re.sub(r"/-.*?-/", "", pathlib.Path("Audit.lean").read_text(), flags=re.S)
asked = set(re.findall(r"(?m)^#print axioms (\S+)", source))
if len(asked) != 135 or set(found) != asked:
    sys.exit(f"  expected 135 matching declarations in Audit.lean, got asked={len(asked)}, found={len(found)}")
absent = set(json.loads(pathlib.Path(config).read_text())["theorem_names"]) - set(found)
if absent:
    sys.exit(f"  main theorems without an axiom report: {sorted(absent)}")

number = lambda p: int((re.search(p, sweep) or sys.exit(f"  sweep output lacks: {p}")).group(1))
swept, constants = number(r"project modules: (\d+)"), number(r"project constants swept: (\d+)")
reachable = number(r"constants reachable including Mathlib and core: (\d+)")
m = re.search(r"axioms reachable: \[([^\]]*)\]", sweep)
used = {a.strip() for a in m.group(1).split(",") if a.strip()} if m else None
if used is None or not used <= ALLOWED or "AXIOM SWEEP PASSED" not in sweep:
    sys.exit(f"  axiom sweep did not pass: {used}")
if swept != modules:
    sys.exit(f"  the sweep saw {swept} modules, expected {modules}")
print(f"  Named: {len(found):,} declarations. Swept: {constants:,} project constants, {reachable:,} reachable with Mathlib.")
(logs / "axioms.txt").write_text(f"{len(found):,} declarations, {constants:,} constants, only the 3 standard axioms")
PY
pass "$(cat "$LOGS/axioms.txt")"

# ------------------------------------------------------------------------------
begin 4
# ------------------------------------------------------------------------------
if [[ "$SKIP_BUILD" -eq 1 ]]; then
  run_logged challenge.log lake build --no-build PalomarChallenge \
    || die "PalomarChallenge has no current build. Run without --skip-build."
fi
run_logged comparator.log lake env lean --run tools/KernelCompare.lean "$CONFIG" || die "the statements differ"
python3 -I - "$LOGS" "$CONFIG" <<'PY' || die "comparator output not accepted"
import json, pathlib, re, sys

logs = pathlib.Path(sys.argv[1])
text = (logs / "comparator.log").read_text()
theorems = len(json.loads(pathlib.Path(sys.argv[2]).read_text())["theorem_names"])
m = re.search(r"compared: (\d+) flagship theorem types, (\d+) definitions", text)
if not m or theorems != 26 or int(m.group(1)) != theorems:
    sys.exit(f"  expected 26 compared theorems (config={theorems}, match={m.groups() if m else None})")
if not re.search(r"(?m)^TOTAL MISMATCHES: 0$", text) or "KERNEL COMPARATOR PASSED" not in text:
    sys.exit("  mismatches reported")
(logs / "comparator.txt").write_text(f"{m.group(1)} theorems, {m.group(2)} definitions, 0 mismatches")
PY
pass "$(cat "$LOGS/comparator.txt")"
