"""The recheck outbox in the workflows (the reviews of a4ebb677 and 984e3a7, P1-2/P1-3/P1-4): every accepting lane keeps
its re-check mismatches past its runner, and no restart runs before they are durable.

- batch-pr.yml's batch job: SITE_RECHECK_ARTIFACTS names the artifact of every shard and every site lane (SITE_LANES);
  the step that keeps an outbox whose 3 uploads failed (--recheck-lost) runs BEFORE the restarts, and they run only when
  it was skipped or kept a durable record (durable=1);
- the split's land job (site_land) and the gate's workers (site-gate.yml): the outbox, the artifacts and the lost tags set
  for their site_batch.sh, and a last step that runs --recheck-lost when the outbox was left non-empty, before the restart
  (site_land) or with the gate's restart waiting on the workers (next).
"""
import os
import sys

import yaml

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GATE = "(steps.outbox_lost.outcome == 'skipped' || steps.outbox_lost.outputs.durable == '1')"


def load(name):
    with open(os.path.join(HERE, ".github", "workflows", name)) as f:
        return yaml.safe_load(f)


def main():
    bp = load("batch-pr.yml")
    batch = bp["jobs"]["batch"]
    env = batch["env"]
    arts = env["SITE_RECHECK_ARTIFACTS"].split()
    lanes = env["SITE_LANES"].split()
    for x in ["oma-recheck-outbox-%d" % i for i in range(6)] + ["oma-recheck-outbox-" + l for l in lanes]:
        assert x in arts, (x, arts)
    steps = batch["steps"]
    names = [s.get("name") or s.get("id") for s in steps]
    ids = [s.get("id") for s in steps]
    lost = ids.index("outbox_lost")
    assert "--recheck-lost" in steps[lost]["run"] and 'echo "durable=1" >> "$GITHUB_OUTPUT"' in steps[lost]["run"]
    assert lost > ids.index("outbox_up3"), names
    for n in ("Start the next loop", "Start this lane again"):
        k = names.index(n)
        assert lost < k, (n, names)
        assert GATE in steps[k]["if"], (n, steps[k]["if"])
    land = bp["jobs"]["site_land"]["steps"]
    lids = [s.get("id") for s in land]
    lnames = [s.get("name") for s in land]
    work = land[lids.index("land")]["env"]
    assert work["SITE_RECHECK_LOST_REF"] == "refs/tags/oma-recheck-lost" and work["SITE_RECHECK_OUTBOX"]
    assert set(work["SITE_RECHECK_ARTIFACTS"].split()) == set(arts), work["SITE_RECHECK_ARTIFACTS"]
    k = lids.index("outbox_lost")
    assert "--recheck-lost" in land[k]["run"] and "always()" in land[k]["if"]
    assert land[k]["env"]["SITE_RECHECK_OUTBOX"] == work["SITE_RECHECK_OUTBOX"]
    again = lnames.index("Start this lane again")
    assert k < again and GATE in land[again]["if"], land[again]["if"]

    sg = load("site-gate.yml")
    w = sg["jobs"]["worker"]
    assert w["env"]["SITE_RECHECK_LOST_REF"] == "refs/tags/oma-recheck-lost" and w["env"]["SITE_RECHECK_OUTBOX"]
    assert set(w["env"]["SITE_RECHECK_ARTIFACTS"].split()) == set(arts)
    assert w["permissions"].get("actions") == "write" and w["permissions"].get("contents") == "write"
    last = w["steps"][-1]
    assert "--recheck-lost" in last["run"] and last["if"] == "${{ always() }}", last
    assert "needs.worker.result != 'failure'" in sg["jobs"]["next"]["if"], sg["jobs"]["next"]["if"]
    print("recheck outbox workflows: all checks passed")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print("FAIL:", e)
        sys.exit(1)
