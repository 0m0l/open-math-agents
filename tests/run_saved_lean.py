#!/usr/bin/env python3
"""check-proof's own steps for Lean, on a GitHub runner, with the artifact main has saved: the time each one takes.
No submission is read. Usage: GH_TOKEN=... python3 tests/run_saved_lean.py (it fills /mnt/oma)"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

import yaml

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = yaml.safe_load((ROOT / ".github/workflows/check-proof.yml").read_text(encoding="utf-8"))
TEMP = Path(os.environ["RUNNER_TEMP"])
steps = {step.get("name"): step for step in WORKFLOW["jobs"]["check"]["steps"]}
values = {"${{ github.token }}": os.environ.pop("GH_TOKEN")}  # for the step that asks for it
(TEMP / "check-source").mkdir(exist_ok=True)
shutil.copy(ROOT / ".github/check_source.py", TEMP / "check-source")
report = []
for name in ("Pinned formal-conjectures", "Saved Lean copy", "Unpack the saved Lean copy", "Lean toolchain and Mathlib cache"):
    step, out = steps[name], TEMP / "step-output"
    out.write_text("")
    env = {**os.environ, **{key: str(value) for key, value in {**WORKFLOW.get("env", {}), **WORKFLOW["jobs"]["check"].get("env", {})}.items()},
           **{key: values[value] for key, value in step.get("env", {}).items()}, "GITHUB_OUTPUT": str(out)}
    started = time.monotonic()
    code = subprocess.run(["bash", "-e", "-c", step["run"]], cwd=ROOT, env=env).returncode
    report.append(f"{name}: {time.monotonic() - started:.0f} s")
    print(report[-1], flush=True)
    for line in out.read_text().splitlines():
        key, _, value = line.partition("=")
        values[f"${{{{ steps.{step.get('id')}.outputs.{key} }}}}"] = value
    if code or (name == "Unpack the saved Lean copy" and values.get("${{ steps.unpack.outputs.hit }}") != "true"):
        sys.exit(f"::error::{name} did not work with main's artifact")
if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
    Path(summary).write_text("".join(f"- {line}\n" for line in report))
