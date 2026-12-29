#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
work="${QW_CACHE:-$root/.cache}"
mkdir -p "$work"; work="$(realpath "$work")"
cd "$work"
bash "$root/scripts/bootstrap.sh"
export PATH="$work/LeanCycleToolchain/lean-4.36.0-linux/bin:$PATH"
cd CycleMathlib
# The external proof genuinely imports Mathlib; obtain its complete pinned cache.
lake exe cache get Mathlib
export LEAN_PATH="$work/CycleMathlib/.lake/build/lib/lean:$(find "$work/CycleMathlib/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
tmp="$(mktemp -d "$work/independent-check.XXXXXX")"
export QW_JOBS="${QW_JOBS:-2}"
echo "Build outputs and logs: $tmp"
if [[ "${1:-all}" != linked ]]; then
  python "$root/scripts/build_dag.py" "$root/legacy" "$tmp/legacy" --stock-check \
    CyclePilotIndependentGapClassification CyclePilotGaloisMixingObstruction CyclePilotSchanuelAdapter CyclePilotSyncPhysical | tee "$tmp/legacy.log"
  grep -qx 'DONE 95' "$tmp/legacy.log"
fi
if [[ "${1:-all}" == legacy ]]; then exit 0; fi
# Do not vendor upstream proofs; clone the exact public port and exact split patch.
git clone -q --no-checkout https://github.com/carlok/openai-math-v436-four-exp.git "$tmp/external"
git -C "$tmp/external" checkout -q --detach 68ad32753b8f72b8a2127f1d81a84c538bbe8738
git clone -q https://gist.github.com/f336f76c945e8437eb6fda6e58293f97.git "$tmp/split"
git -C "$tmp/split" checkout -q --detach e9d5b0379a6598120f5a8fca4c95b3845ac8ebc6
(cd "$tmp/external" && git apply -p2 "$tmp/split/schanuel-smaller-build.patch" && sha256sum -c "$root/proof/external-source-sha256.txt" > "$tmp/external-source-check.log")
python "$root/scripts/build_dag.py" "$tmp/external" "$tmp/external-compiled" --external OAI.NumberTheory.Transcendence.Schanuel | tee "$tmp/external.log"
grep -qx 'DONE 1710' "$tmp/external.log"
export LEAN_PATH="$tmp/external-compiled:$LEAN_PATH"
python "$root/scripts/port_modules.py" "$root/legacy" "$tmp/ported" > "$tmp/ported-module-sha256.txt"
cmp "$tmp/ported-module-sha256.txt" "$root/proof/ported-module-sha256.txt"
for m in LocalSchanuelInterface LocalSchanuel IntegratedIndependentGapClassification IntegratedGaloisMixing IntegratedColumnClassification IntegratedSynchronization; do cp "$root/lean/$m.lean" "$tmp/ported/"; done
python "$root/scripts/build_dag.py" "$tmp/ported" "$tmp/linked" IntegratedColumnClassification IntegratedGaloisMixing IntegratedSynchronization | tee "$tmp/linked.log"
grep -qx 'DONE 101' "$tmp/linked.log"
export LEAN_PATH="$tmp/linked:$LEAN_PATH"
for m in LocalSchanuelInterface LocalSchanuel IntegratedIndependentGapClassification IntegratedGaloisMixing IntegratedColumnClassification IntegratedSynchronization; do
    lean --run "$root/scripts/ModuleAwareReplay.lean" "$m"
done | tee "$tmp/replay.log"
python - "$tmp/linked/logs" <<'PY'
import pathlib,re,sys
p=pathlib.Path(sys.argv[1]); bad={'sorryAx'}; reports=[]
for f in p.glob('*.compile.log'):
    for v in re.findall(r'depends on axioms: \[([^]]*)\]',f.read_text()):
        axioms=set(filter(None,(z.strip() for z in v.split(','))))
        assert axioms <= {'propext','Classical.choice','Quot.sound'},(f,axioms)
        reports.append(v)
assert len(reports)>7
print('PASS',len(reports),'standard-only explicit axiom reports')
PY
