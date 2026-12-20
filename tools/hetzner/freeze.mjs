/** Review-only retirement plan. Never writes the checkout, index or refs. See docs/hetzner-freeze.md. */
import { execFileSync } from "node:child_process";
import { existsSync, lstatSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve, sep } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { isDeepStrictEqual } from "node:util";
import { pathToFileURL } from "node:url";
import { gzipSync } from "node:zlib";
import { statementSignature } from "../../lib/auditstatic.ts";
import { PATH_RE } from "../../lib/submitcore.ts";
import { restoreBackup } from "./backup.mjs";
import { publishSnapshot } from "./snapshot.mjs";
import { digest, requireThat, setting } from "./store.mjs";

const folders = ["proofs", "statements", "reductions"];
const oid = /^[0-9a-f]{40}$/;
const sha = /^[0-9a-f]{64}$/;
const json = value => JSON.stringify(value) + "\n";

function git(repo, ...args) {
  return execFileSync("git", ["--no-replace-objects", "-C", repo, ...args], {
    encoding: "utf8", maxBuffer: 256 * 1024 * 1024,
    env: { ...process.env, GIT_NO_LAZY_FETCH: "1", GIT_OPTIONAL_LOCKS: "0" },
  });
}

function inventory(repo, base, head) {
  requireThat(git(repo, "rev-parse", "HEAD").trim() === head, "unexpected_head");
  const list = revision => git(repo, "ls-tree", "-r", "-z", revision, "--", ...folders);
  const tree = list(base);
  requireThat(tree === list(head), "post_freeze_tree_change");
  const paths = new Map();
  for (const line of tree.split("\0")) {
    if (!line) continue;
    const [, mode, id, path] = /^(\d+) blob ([0-9a-f]{40})\t(.+)$/.exec(line) ?? [];
    requireThat(path && !folders.some(f => path === f + "/README.md"), "unexpected_tree_or_existing_pointer");
    if (!path.endsWith(".lean")) continue;
    requireThat(PATH_RE.test(path) && /^(100644|100755)$/.test(mode), "unsupported_tree_member");
    paths.set(path, id);
  }
  requireThat(!git(repo, "ls-tree", head, "--", "data/hetzner-build.json.gz", "data/hetzner-snapshot.json"),
    "existing_build_snapshot");
  return paths;
}

function publicCopy(directory, snapshot) {
  function object(info, extension) {
    requireThat(sha.test(info.sha256), "bad_object_hash");
    const file = join(directory, info.sha256 + extension);
    const stat = lstatSync(file);
    requireThat(stat.isFile() && stat.size === info.bytes, "missing_or_truncated_public_object");
    const bytes = readFileSync(file);
    requireThat(digest(bytes) === info.sha256, "corrupt_public_object");
    return bytes;
  }
  const manifest = JSON.parse(object(snapshot, ".json"));
  for (const page of manifest.receipts) object(page, ".ndjson.gz");
  for (const page of manifest.catalogue) {
    object(page.entries, ".ndjson.gz");
    object(page.files, ".ndjson.gz");
  }
}

function projection(db, files, snapshot) {
  for (const k of ["promoted", "activated", "pr", "reviews", "keys", "catalogue", "proof_history"])
    requireThat(setting(db, k), "incomplete_migration");
  requireThat(!db.prepare("SELECT 1 FROM sub_meta WHERE k='accept_kill'").get() &&
    !db.prepare("SELECT 1 FROM sub_queue WHERE state='quarantined' AND reason='verification disagreement'").get(),
    "verification_blocked");
  const originals = new Map();
  for (const row of db.prepare(`SELECT path,git_blob FROM hz_catalogue JOIN sub_blobs USING(sha256)
      WHERE generation=0`).iterate()) {
    requireThat(files.get(row.path) === row.git_blob && !originals.has(row.path), "base_blob_mismatch");
    originals.set(row.path, row.git_blob);
  }
  requireThat(originals.size === files.size && folders.every(f => [...files.keys()].some(p => p.startsWith(f + "/"))),
    "incomplete_base");
  const reviewed = new Set(Object.values(JSON.parse(readFileSync(new URL("../../docs/oeis-v2/index.json", import.meta.url))).records)
    .map(r => r.id));
  const statements = [], proofs = [];
  for (const row of db.prepare(`SELECT c.path,b.content FROM hz_catalogue c JOIN sub_blobs b USING(sha256)
    WHERE c.path GLOB 'statements/*' ORDER BY c.path`).iterate()) {
    const id = row.path.slice("statements/".length, -5);
    requireThat(statements.at(-1)?.[0] !== id, "mutable_statement");
    // Preserve only the reviewed OEIS originals for the existing edition regression test.
    statements.push([id, statementSignature(row.content), reviewed.has(id) ? row.content : null]);
  }
  for (const { path } of db.prepare("SELECT DISTINCT path FROM hz_catalogue WHERE path GLOB 'proofs/*' ORDER BY path").iterate())
    proofs.push(path.slice("proofs/".length, -5));
  return gzipSync(json({ snapshot: snapshot.sha256, statements, proofs }));
}

export async function plan(repo, backup, published, pin, output, treeReader = inventory) {
  const { snapshot, recovery, head, archive } = pin;
  const url = new URL(archive);
  requireThat(url.protocol === "https:" && !url.search && !url.hash && !url.username && !url.password &&
    url.href === archive && archive.endsWith("/") && !/[()<>]/.test(archive), "bad_archive_url");
  requireThat(pin.recoveryWindowClosed === true && pin.legacyLanesDrained === true &&
    pin.publicDownloadVerified === true && oid.test(head) && oid.test(snapshot.base) &&
    snapshot.format === "lts-snapshot-v1" && snapshot.generation > 0 && snapshot.head.seq > 0 &&
    sha.test(recovery.sha256) && recovery.seq === snapshot.head.seq && recovery.hash === snapshot.head.hash,
    "unverified_cutover");
  const parent = realpathSync(dirname(resolve(output))) + sep;
  requireThat(!existsSync(output) && !parent.startsWith(realpathSync(repo) + sep), "unsafe_output");
  const scratch = mkdtempSync(join(tmpdir(), "lts-freeze-"));
  try {
    const file = join(scratch, "recovered.sqlite");
    await restoreBackup(backup, file, recovery.sha256, recovery.seq, recovery.hash);
    // Re-export the restored checkpoint with the same version of Node and zlib.
    const rebuilt = publishSnapshot(file, join(scratch, "rebuilt"));
    requireThat(isDeepStrictEqual(snapshot, rebuilt), "restored_snapshot_mismatch");
    publicCopy(published, rebuilt);
    const files = treeReader(repo, snapshot.base, head);
    const db = new DatabaseSync(file, { readOnly: true });
    let packed;
    try {
      db.exec("PRAGMA trusted_schema=OFF; PRAGMA query_only=ON");
      packed = projection(db, files, snapshot);
    } finally { db.close(); }
    const pointer = { ...snapshot, archive, projection: digest(packed) };
    const removals = [...files.keys()].sort().join("\0") + "\0";
    mkdirSync(output, { mode: 0o700 });
    const overlay = join(output, "overlay");
    mkdirSync(join(overlay, "data"), { recursive: true });
    writeFileSync(join(overlay, "data", "hetzner-snapshot.json"), json(pointer));
    writeFileSync(join(overlay, "data", "hetzner-build.json.gz"), packed);
    for (const folder of folders) {
      mkdirSync(join(overlay, folder));
      writeFileSync(join(overlay, folder, "README.md"), [
        "# Left to Solve " + folder, "",
        "Use [the live catalogue](https://lefttosolve.com/api/catalogue) for current submissions.",
        "The [frozen manifest](" + archive + snapshot.sha256 + ".json) covers generation " + snapshot.generation + ".",
        "Verify its SHA-256 against `" + snapshot.sha256 + "`.",
        "See [snapshot verification](../docs/hetzner-snapshot.md) for the page format.",
        "Historical Git sources remain at commit `" + snapshot.base + "`.", "",
      ].join("\n"));
    }
    writeFileSync(join(output, "remove.nul"), removals);
    const summary = { head, files: files.size, removeSha256: digest(removals), ...pointer };
    writeFileSync(join(output, "review.json"), json(summary));
    return summary;
  } finally { rmSync(scratch, { recursive: true, force: true }); }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  requireThat(process.argv.length === 7, "usage: freeze.mjs REPO BACKUP PUBLIC_DIR CHECKPOINT_JSON NEW_OUTPUT");
  const [repo, backup, published, pin, output] = process.argv.slice(2);
  console.log(json(await plan(repo, backup, published, JSON.parse(readFileSync(pin)), output)));
}
