#!/usr/bin/env python3
"""Reuse compiled prerequisites between Lean checks (tools/batch_check.sh, OMA_PREREQ_REUSE=1; docs/prereq-reuse.md).

A proof of a step imports a chain of merged statements and reductions, and a proof of a problem imports that problem's
file. Every check compiles that chain again, although main holds the same bytes as last time. This keeps the compiled
files of each such module in a store on the runner, and hands them to the next check that needs exactly them.

  prereq_store.py overlay WORK STORE [--seconds N] [--ahead FILE] [-- PREFIX...]
      WORK is a prepared check (tools/batch_check.sh prepare: root/, lint.json). Compiles what the store lacks, each
      module in its own sandbox, then writes WORK/reuse/build: formal-conjectures' prebuilt libraries plus the compiled
      prerequisites. The check mounts that read-only in place of the template's .lake/build. Prints one JSON line.
      Storing a module costs more than compiling it once (a sandbox, Lake's start and the kernel replay), and most are
      never needed again. FILE names the files the job still has to check, this one included: a statement or reduction
      is stored when at least WORTH_STORING of them need it. Without FILE, and for a formal-conjectures problem, which
      names do not map to files, also the second time a check needs it.
      Exit 0: something can be reused; 1: nothing can (the check runs as it always did). PREFIX: put before each
      sandbox's command (the memory cap).
  prereq_store.py harvest MODULE BUILD OUT      inside the build sandbox (tools/prereq_build.sh)

What makes a stored module safe to use:
- It is compiled only from the trusted tree the check itself reads (WORK/root: main, and in a batch the files accepted
  before this one) or from the pinned formal-conjectures checkout,
  in a sandbox of its own that never holds a submission. Nothing a submission's check writes is ever read back.
- Its key is a SHA-256 over its source, the keys of every module it imports, and everything else that decides how it
  compiles (environment()). A change anywhere in the chain is a new key.
- Lean's kernel checks its declarations again from the compiled file, in a second sandbox, before it is stored.
- Every file is hashed when it is stored and again each time it is used.
- `lake build` still runs in the check and still decides: it compares each module's trace with main's sources and
  compiles again whatever does not match. This tool only saves it the work.
Any doubt (an import it cannot read, a missing source, a failed build) means less reuse, never a different verdict.
"""
import argparse
import contextlib
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time

VERSION = 1
# What `lake build` leaves for one module (Lean 4.33), as folder and suffix.
SUFFIXES = {
    "lib/lean": [s + h for s in (".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".ir.sig")
                 for h in ("", ".hash")] + [".trace"],
    "ir": [".c", ".c.hash", ".setup.json"],
}
REQUIRED = [("lib/lean", ".olean"), ("lib/lean", ".ilean"), ("lib/lean", ".trace")]
MAX_FILE = 512 * 1024 * 1024
MAX_CHAIN = 200
MAX_STORE = 4 * 1024 ** 3  # bytes of modules kept; past it the least recently used go
FAILED_FOR = 3600  # seconds before a module that could not be stored is tried again
# Storing a module costs about 25 s and saves about 9 s at every use, this one included.
WORTH_STORING = 3
LIBRARIES = {"OMAStatements": "statements", "OMAReductions": "reductions"}
BASE = {"Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "FormalConjecturesUtil",
        "FormalConjecturesForMathlib"}
PART = r"(?:«[^«»\n\r/\\]+»|[A-Za-z_][A-Za-z0-9_']*)"
NAME = re.compile(rf"{PART}(?:\.{PART})*")
IMPORT = re.compile(rf"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?({NAME.pattern})(?=\s|\Z)")


class Unsure(Exception):
    """Not something this tool can vouch for: the check builds it, and whatever imports it, as always."""


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(path):
    digest = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            digest.update(chunk)
    return digest.hexdigest()


def parts(module):
    if not NAME.fullmatch(module):
        raise Unsure(f"module name {module!r}")
    names = [p.strip("«»") for p in re.findall(PART, module)]
    if any(p in ("", ".", "..") for p in names):
        raise Unsure(f"module name {module!r}")
    return names


def imports(source):
    """The modules a file imports. Stops at the first token that is not a comment, `module` or an import; a header it
    misreads costs reuse only, since Lake reads the header again in the check."""
    text = source.decode("utf-8")
    found, i = [], 0
    while True:
        while i < len(text) and text[i] in " \t\r\n":
            i += 1
        if text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end + 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while depth:
                at = re.compile(r"/-|-/").search(text, i)
                if not at:
                    raise Unsure("unclosed comment")
                depth += 1 if at[0] == "/-" else -1
                i = at.end()
        elif not found and (m := re.compile(r"module(?=\s)").match(text, i)):
            i = m.end()
        elif m := IMPORT.match(text, i):
            found.append(m[1])
            i = m.end()
        elif re.compile(r"(?:public\s+|meta\s+)*import\b|prelude\b").match(text, i):
            raise Unsure("unusual import")
        else:
            return found


class Chain:
    """The prerequisites of one check, dependencies first, each with its source and its key."""

    def __init__(self, work, fc):
        self.root, self.fc = work / "root", fc
        lint = json.loads((work / "lint.json").read_text(encoding="utf-8"))
        if lint.get("ok") is not True or not isinstance(lint.get("imports"), str):
            raise Unsure("no lint result")
        self.submission = lint["file"]
        self.sources = self.merged(self.submission)
        self.env = environment(self.root, fc)
        self.modules = {}
        self.visit(lint["imports"], ())

    def merged(self, submission):
        """Module name -> path for the merged files this submission can depend on (its ancestors, by name). Two files
        of main can share a module name; if check.sh stages the other one, Lake sees another source and rebuilds."""
        listed = subprocess.run([sys.executable, "-I", self.root / "tools/proof_checkout.py", "--prerequisites",
                                 submission], stdout=subprocess.PIPE, check=True, timeout=30).stdout.decode()
        found = {}
        for line in listed.splitlines():
            folder, _, name = line.partition("/")
            for library, source in LIBRARIES.items():
                if folder == source and name.endswith(".lean"):
                    module = library[3] + "_" + re.sub(r"[^A-Za-z0-9]", "_", name[:-5])
                    found[f"{library}.{module}"] = self.root / line
        return found

    def ahead(self, paths):
        """Module -> how many of these files would import it, by their names. A guess that only decides what is worth
        storing."""
        def root(stem):
            return re.sub(r"(?:\.R\d{1,2}(?:\.H\d{1,2})?)+$", "", stem)
        stems = [path.split("/", 1)[1][:-5] for path in paths if "/" in path and path.endswith(".lean")
                 and not path.startswith("statements/")]
        problem = root(self.submission.split("/", 1)[1][:-5])
        found = {}
        for module in self.modules:
            path = self.sources.get(module)
            if path is None:  # the problem's own file in formal-conjectures
                found[module] = sum(root(stem) == problem for stem in stems)
                continue
            stem = path.name[:-5]
            if path.parent.name == "statements":
                found[module] = sum(root(other) == stem for other in stems)
            else:
                found[module] = sum(other.startswith(stem + ".H") for other in stems)
        return found

    def visit(self, module, above):
        """The key of a module; None for one that comes with the project."""
        if module in self.modules:
            return self.modules[module]["key"]
        names = parts(module)
        if names[0] in BASE:
            return None
        if module in above or len(self.modules) + len(above) >= MAX_CHAIN:
            raise Unsure("import cycle or an endless chain")
        relative = "/".join(names) + ".lean"
        if names[0] in LIBRARIES:
            path = self.sources.get(module)
        elif names[0] == "FormalConjectures":
            path = self.fc / relative
            if (self.fc / ".lake/build/lib/lean" / relative).with_suffix(".olean").exists():
                return None  # prebuilt with the template (tools/lean_warm_modules.txt)
        else:
            path = None
        if path is None or not path.is_file():
            raise Unsure(f"no source for {module}")
        source = path.read_bytes()
        below = {}
        for name in imports(source):
            below[name] = self.visit(name, above + (module,))
        key = sha(json.dumps([VERSION, self.env, module, sha(source), sorted(below.items())]).encode())
        needs = {n for name, k in below.items() if k for n in [name, *self.modules[name]["needs"]]}
        self.modules[module] = dict(key=key, source=source, relative=relative, needs=sorted(needs))
        return key


def environment(root, fc):
    """Everything besides its own source and imports that a module's compiled file depends on, as one hash."""
    head = subprocess.run(["git", "-c", "safe.directory=*", "-C", fc, "rev-parse", "HEAD"], stdout=subprocess.PIPE,
                          check=True, timeout=30).stdout.decode().strip()
    digest = [str(fc), head, platform.machine()]
    for path in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        digest.append(sha_file(fc / path))
    for path in ("check.sh", "prereq_build.sh", "prereq_store.py"):
        digest.append(sha_file(root / "tools" / path))
    build = fc / ".lake/build/lib/lean"
    digest += [f"{p.relative_to(build)}:{p.read_text()}" for p in sorted(build.rglob("*.hash"))]
    return sha(json.dumps(digest).encode())


def module_files(module):
    base = "/".join(parts(module))
    return [(folder, base + suffix) for folder, suffixes in SUFFIXES.items() for suffix in suffixes]


def regular(path, limit=MAX_FILE):
    """True for a plain file: the sandbox that wrote it could have left a link, a FIFO or a device."""
    try:
        info = os.lstat(path)
    except FileNotFoundError:
        return False
    if not stat.S_ISREG(info.st_mode) or info.st_size > limit:
        raise Unsure(f"{path.name} is not a plain file")
    return True


def harvest(module, build, out):
    for folder, name in module_files(module):
        if (build / folder / name).is_file():
            target = out / "files" / folder / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(build / folder / name, target)


class Store:
    def __init__(self, path, work, fc, prefix, seconds):
        self.seconds, self.deadline = seconds, time.monotonic() + seconds
        self.path, self.work, self.fc, self.prefix = path, work, fc, prefix
        for folder in ("modules", "wanted", "failed", "locks", "tmp"):
            (path / folder).mkdir(parents=True, exist_ok=True)
        for left in (path / "tmp").iterdir():  # by a run that was killed
            with contextlib.suppress(FileNotFoundError):
                if time.time() - left.stat().st_mtime > 2 * 3600:
                    shutil.rmtree(left, ignore_errors=True)

    def read(self, module, key):
        """The files of a stored module, each checked against the hash it was stored with; None if it is not there.
        A damaged entry is removed."""
        entry = self.path / "modules" / key
        try:
            manifest = json.loads((entry / "manifest.json").read_text())
        except FileNotFoundError:
            return None
        except ValueError:
            manifest = {}
        files = manifest.get("files") or {}
        allowed = {f"{folder}/{name}" for folder, name in module_files(module)}
        try:
            good = (manifest.get("key") == key and manifest.get("module") == module and files
                    and set(files) <= allowed
                    and all(regular(entry / "files" / f) and sha_file(entry / "files" / f) == h
                            for f, h in files.items()))
        except (OSError, Unsure):
            good = False
        if good:
            os.utime(entry)
            return {f: entry / "files" / f for f in files}
        print(f"prerequisites: stored {module} is damaged: removed", file=sys.stderr)
        shutil.rmtree(entry, ignore_errors=True)
        return None

    def sandbox(self, command, module, binds):
        left = self.deadline - time.monotonic()
        if left < 5:
            raise Unsure("out of time")
        elan, fc = os.environ["ELAN_HOME"], str(self.fc)
        args = [*self.prefix, "timeout", "-k", "10", str(int(left)),
                "bwrap", "--unshare-all", "--die-with-parent", "--new-session", "--clearenv",
                "--ro-bind", "/usr", "/usr", "--symlink", "usr/bin", "/bin", "--symlink", "usr/sbin", "/sbin",
                "--symlink", "usr/lib", "/lib", "--symlink", "usr/lib64", "/lib64", "--ro-bind", "/etc", "/etc",
                "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--ro-bind", elan, elan, *binds,
                "--ro-bind", str(self.fc / ".lake/packages"), fc + "/.lake/packages",
                "--ro-bind", str(self.work / "root/tools"), "/work/root/tools", "--chdir", "/work",
                "--setenv", "PATH", f"{elan}/bin:/usr/bin:/bin", "--setenv", "HOME", "/tmp",
                "--setenv", "LANG", "C.UTF-8", "--setenv", "ELAN_HOME", elan, "--setenv", "OMA_FC", fc,
                "--setenv", "OMA_FC_TEMPLATE", "/work/fc-template",
                "bash", "/work/root/tools/prereq_build.sh", command, module]
        with tempfile.TemporaryFile() as log:
            code = subprocess.run(args, stdin=subprocess.DEVNULL, stdout=log, stderr=log).returncode
            if code:  # what it printed stays out of the result, which the lanes log
                log.seek(0, os.SEEK_END)
                log.seek(max(0, log.tell() - 2000))
                sys.stderr.write(log.read().decode("utf-8", "replace"))
                raise Unsure(f"{command} of {module} ended with {code}")

    def fill(self, module, chain):
        """Compile one module from main's source, replay it, store it. Its prerequisites are in the store already."""
        info = chain.modules[module]
        failed = self.path / "failed" / info["key"]
        with open(self.path / "locks" / info["key"], "w") as lock:
            while True:  # another lane may be compiling the same module
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except BlockingIOError:
                    if time.monotonic() > self.deadline:
                        raise Unsure("out of time") from None
                    time.sleep(0.2)
            if files := self.read(module, info["key"]):
                return files, False
            if failed.exists() and time.time() - failed.stat().st_mtime < FAILED_FOR:
                raise Unsure(f"{module} could not be stored earlier")
            fair = self.deadline - time.monotonic() > self.seconds / 2 > 5
            temp = Path(tempfile.mkdtemp(dir=self.path / "tmp"))
            try:
                below = {f: p for name in info["needs"] for f, p in self.read_or_stop(name, chain).items()}
                self.assemble(temp / "build", below)
                (temp / "sources").mkdir()
                for name in [module, *info["needs"]]:
                    if parts(name)[0] not in LIBRARIES:
                        continue  # a formal-conjectures problem: mounted below, where Lake looks for it
                    target = temp / "sources" / chain.modules[name]["relative"]
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(chain.modules[name]["source"])
                for folder in ("project/.lake/packages", "out", "entry"):
                    (temp / folder).mkdir(parents=True)
                binds = ["--bind", str(temp / "project"), str(self.fc)]
                for source in sorted(self.fc.iterdir()):  # the project's folders, read-only (as tools/batch_check.sh)
                    if source.is_dir() and not source.is_symlink() and source.name not in (".lake", *LIBRARIES):
                        binds += ["--ro-bind", str(source), str(source)]
                self.sandbox("build", module, [
                    *binds, "--ro-bind", str(self.fc), "/work/fc-template",
                    "--ro-bind", str(temp / "build"), "/work/fc-template/.lake/build",
                    "--ro-bind", str(temp / "sources"), "/work/sources", "--bind", str(temp / "out"), "/work/out"])
                files = {}
                for folder, name in module_files(module):
                    made = temp / "out/files" / folder / name
                    if regular(made):
                        kept = temp / "entry/files" / folder / name
                        kept.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copyfile(made, kept)
                        files[f"{folder}/{name}"] = sha_file(kept)
                    elif any(suffix == name[len("/".join(parts(module))):] and folder == where
                             for where, suffix in REQUIRED):
                        raise Unsure(f"{module} left no {name}")
                # A sandbox that never ran the module's own code: what the store keeps, read-only.
                self.assemble(temp / "replay", {**below, **{f: temp / "entry/files" / f for f in files}})
                (temp / "blank/.lake/packages").mkdir(parents=True)
                (temp / "blank/.lake/build").mkdir()
                shutil.copyfile(self.fc / "lean-toolchain", temp / "blank/lean-toolchain")
                self.sandbox("replay", module, [
                    "--ro-bind", str(temp / "blank"), str(self.fc),
                    "--ro-bind", str(temp / "replay"), f"{self.fc}/.lake/build"])
                (temp / "entry/manifest.json").write_text(
                    json.dumps(dict(module=module, key=info["key"], files=files, replayed=True)))
                os.rename(temp / "entry", self.path / "modules" / info["key"])
            except Unsure:
                # (a module cut short behind others gets another try; one that had half the time or more does not)
                if fair or time.monotonic() < self.deadline - 5:
                    failed.touch()
                raise
            finally:
                shutil.rmtree(temp, ignore_errors=True)
            return self.read_or_stop(module, chain), True

    def wanted_before(self, key):
        mark = self.path / "wanted" / key
        before = mark.exists()
        mark.touch()
        return before

    def read_or_stop(self, module, chain):
        files = self.read(module, chain.modules[module]["key"])
        if not files:
            raise Unsure(f"{module} is not stored")
        return files

    def prune(self):
        entries = []
        for entry in (self.path / "modules").iterdir():
            try:
                size = sum(p.stat().st_size for p in entry.rglob("*") if p.is_file())
                entries.append((entry.stat().st_mtime, size, entry))
            except FileNotFoundError:  # another lane removed it
                continue
        total = sum(size for _, size, _ in entries)
        for _, size, entry in sorted(entries):
            if total <= MAX_STORE:
                break
            shutil.rmtree(entry, ignore_errors=True)
            total -= size

    def assemble(self, target, files):
        """The template's prebuilt libraries plus these files. Hard links: every sandbox mounts the result read-only
        and works on a copy of its own (tools/check.sh copies the template's build folder)."""
        def link(source, destination):
            try:
                os.link(source, destination)
            except OSError:
                shutil.copyfile(source, destination)
        shutil.copytree(self.fc / ".lake/build", target, symlinks=True, copy_function=link)
        for name, path in files.items():
            (target / name).parent.mkdir(parents=True, exist_ok=True)
            link(path, target / name)


def overlay(work, store_path, seconds, prefix, ahead=None):
    started = time.monotonic()
    fc = Path(os.environ["OMA_FC"])
    shutil.rmtree(work / "reuse", ignore_errors=True)
    result = dict(modules=0, reused=0, built=0, why="")
    files = {}
    try:
        chain = Chain(work, fc)
        store = Store(store_path, work, fc, prefix, seconds)
        result["modules"] = len(chain.modules)
        coming = chain.ahead(ahead) if ahead is not None else None
        stored = set()
        for module, info in chain.modules.items():  # dependencies first
            before = store.wanted_before(info["key"])
            if not stored.issuperset(info["needs"]):
                continue
            try:
                found = store.read(module, info["key"])
                built = False
                # (a formal-conjectures file can hold many problems, which their names do not show: stored the second
                # time too)
                by_name = coming is not None and module in chain.sources
                if not found and not (coming is not None and coming[module] >= WORTH_STORING) and (by_name or not before):
                    result["why"] = "too few files left that need it" if by_name else "needed for the first time"
                    continue
                if not found:
                    found, built = store.fill(module, chain)
            except Unsure as error:
                result["why"] = str(error)
                continue
            stored.add(module)
            files.update(found)
            result["built" if built else "reused"] += 1
        if files:
            store.assemble(work / "reuse/build", files)
        if result["built"]:
            store.prune()
    except (Unsure, OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        files = {}
        result["why"] = f"{type(error).__name__}: {error}"
    result["seconds"] = round(time.monotonic() - started, 2)
    result["why"] = re.sub(r"[^ -~]+", " ", result["why"])[:500]
    print(json.dumps(result))
    if not files:
        shutil.rmtree(work / "reuse", ignore_errors=True)
    return 0 if files else 1


def main():
    argv = sys.argv[1:]
    prefix = []
    if "--" in argv:
        prefix = argv[argv.index("--") + 1:]
        argv = argv[:argv.index("--")]
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="command", required=True)
    over = commands.add_parser("overlay")
    over.add_argument("work", type=Path)
    over.add_argument("store", type=Path)
    over.add_argument("--seconds", type=int, default=200)
    over.add_argument("--ahead", type=Path)  # the files this job still has to check, this one included
    take = commands.add_parser("harvest")
    take.add_argument("module")
    take.add_argument("build", type=Path)
    take.add_argument("out", type=Path)
    args = parser.parse_args(argv)
    if args.command == "harvest":
        harvest(args.module, args.build, args.out)
        return 0
    ahead = None
    try:
        ahead = args.ahead.read_text(encoding="utf-8").splitlines() if args.ahead else None
    except (OSError, ValueError):
        pass
    return overlay(args.work.resolve(), args.store.resolve(), args.seconds, prefix, ahead)


if __name__ == "__main__":
    sys.exit(main())
