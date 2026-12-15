"""Exercise the actual generated shell steps with an offline partial clone."""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import textwrap

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = (ROOT / ".github/workflows/batch-check.yml").read_text()


def shell_step(name):
    header = "      - name: " + name + "\n"
    assert WORKFLOW.count(header) == 1
    step = WORKFLOW.split(header, 1)[1].split("\n      - ", 1)[0]
    return textwrap.dedent(step.split("        run: |\n", 1)[1])


def main(work):
    if not __debug__:
        raise RuntimeError("Run tests without -O")
    env = dict(os.environ, RUNNER_TEMP=str(work), GITHUB_OUTPUT=str(work / "outputs"),
               GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", GIT_ALLOW_PROTOCOL="file")
    for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_ALTERNATE_OBJECT_DIRECTORIES",
                "GIT_OBJECT_DIRECTORY", "GIT_COMMON_DIR"):
        env.pop(key, None)

    def git(cwd, *args, **extra):
        return subprocess.check_output(["git", *args], cwd=cwd, env={**env, **extra})

    def run(cwd, name, success=True, **extra):
        result = subprocess.run(["bash", "-c", shell_step(name)], cwd=cwd, env={**env, **extra})
        assert (result.returncode == 0) == success, name

    source = work / "source"
    source.mkdir()
    git(source, "init", "-q", "-b", "main")
    git(source, "config", "uploadpack.allowFilter", "true")
    git(source, "config", "uploadpack.allowAnySHA1InWant", "true")
    paths = ["tools/check.sh", "data/catalog.json", "statements/a.lean",
             "reductions/b.lean", ".env.example", "tools/tab\there", "é"]
    for path in paths + ["proofs/excluded.lean"]:
        file = source / path
        file.parent.mkdir(exist_ok=True)
        file.write_text(path)

    def commit():
        git(source, "add", "-A")
        git(source, "-c", "user.name=Test", "-c", "user.email=t@example.invalid",
            "commit", "-qm", "seed")

    commit()
    run(source, "Pack sparse blobs only")
    folder = work / "shared-blobs"
    folder.mkdir()
    pack = folder / "sparse.pack"
    (work / "sparse.pack").rename(pack)
    digest = hashlib.sha256(pack.read_bytes()).hexdigest()
    outputs = work / "outputs"
    assert outputs.read_text() == "digest=" + digest + "\n"
    verify = "Verify the pack before use"
    run(work, verify, False, EXPECT="0" * 64)
    run(work, verify, EXPECT=digest)
    store = folder / "objects.git"
    alternate = str(store / "objects")
    assert outputs.read_text().endswith("alternate=" + alternate + "\n")
    expected = {git(source, "rev-parse", "HEAD:" + path).strip() for path in paths}
    actual = git(store, "cat-file", "--batch-all-objects", "--batch-check=%(objectname)")
    assert set(actual.splitlines()) == expected

    def checkout(name, warmed):
        dest = work / name
        dest.mkdir()
        git(dest, "init", "-q")
        git(dest, "remote", "add", "origin", source.as_uri())
        git(dest, "config", "remote.origin.promisor", "true")
        git(dest, "config", "remote.origin.partialclonefilter", "blob:none")
        git(dest, "fetch", "-q", "--depth=1", "--filter=blob:none", "origin", "main")
        git(dest, "sparse-checkout", "set", "--cone", "tools", "data", "statements", "reductions")
        git(dest, "checkout", "--detach", "-q", "FETCH_HEAD",
            GIT_ALTERNATE_OBJECT_DIRECTORIES=alternate if warmed else "")
        if warmed:
            run(dest, "Keep the verified alternate for this checkout")
        assert not (dest / "proofs/excluded.lean").exists()
        for path in paths:
            contents = (source / path).read_bytes()
            assert (dest / path).read_bytes() == contents
            assert git(dest, "--no-lazy-fetch", "show", "HEAD:" + path) == contents
        assert not git(dest, "status", "--porcelain")

    checkout("cold", False)
    checkout("warm", True)
    (source / paths[0]).write_text("new main")
    commit()
    checkout("changed", True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        main(Path(folder).resolve())
