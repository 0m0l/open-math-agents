// node scripts/export-evidence.mjs PR NEW_DIRECTORY [certificate.json]
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash, verify } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { pathToFileURL } from "node:url";

const repo = "lefttosolve2/open-math-agents";
const github = "https://github.com/" + repo;
const isGitId = value => typeof value === "string" && /^[a-f0-9]{40}$/.test(value);
const upstream = "google-deepmind/formal-conjectures";
const hash = (bytes, algorithm = "sha256") => createHash(algorithm).update(bytes).digest("hex");
const api = (path, project = repo) => execFileSync("gh", ["api", "repos/" + project + "/" + path], { maxBuffer: 16 << 20 });
const get = (path, project) => JSON.parse(api(path, project));
// Resolve all paths together. Large repositories can throttle individual Contents requests.
function blobIds(expressions) {
  const fields = expressions.map((expr, i) => `f${i}: object(expression: ${JSON.stringify(expr)}) { oid }`);
  const query = `{ repository(owner:"lefttosolve2",name:"open-math-agents") { ${fields.join(" ")} } }`;
  const result = JSON.parse(execFileSync("gh", ["api", "graphql", "-f", "query=" + query])).data.repository;
  return expressions.map((expr, i) => {
    const sha = result["f" + i]?.oid;
    assert(isGitId(sha), "Missing or invalid Git object " + expr);
    return sha;
  });
}
export function gitBlob(data) {
  return hash(Buffer.concat([Buffer.from(`blob ${data.length}\0`), data]), "sha1");
}

function bytes(sha) {
  const data = Buffer.from(get("git/blobs/" + sha).content, "base64");
  assert.equal(gitBlob(data), sha);
  return data;
}

function canonical(x) {
  if (Array.isArray(x)) return "[" + x.map(canonical).join(",") + "]";
  if (x && typeof x === "object") return "{" + Object.keys(x).sort().map(k => JSON.stringify(k) + ":" + canonical(x[k])).join(",") + "}";
  return JSON.stringify(x);
}

export function certificateId(signed, pr, item, polarity) {
  const key = JSON.parse(readFileSync(new URL("../public/certificate-key.json", import.meta.url)));
  const c = signed.certificate;
  const data = Buffer.from(canonical(c));
  assert(verify(null, data, key.publicKeyPem, Buffer.from(signed.signature, "base64url")), "Invalid certificate signature");
  assert(c.type === "left-to-solve/contribution-certificate" && c.version === 1 && c.keyId === key.keyId && c.issuer === key.issuer);
  const id = hash(data).slice(0, 16).toUpperCase().match(/..../g).join("-");
  assert.equal(id, signed.id);
  return c.problem.id === item && c.result === polarity &&
    c.holder.roles.some(r => r.item === item && r.pr === github + "/pull/" + pr) ? id : null;
}

export function mismatches(files) {
  for (const { path, checked, merged } of files) {
    assert(isGitId(checked) && isGitId(merged), "Missing or invalid Git blob ID: " + path);
  }
  return files.filter(f => f.checked !== f.merged).map(f => f.path);
}

// Compare with one independently recorded PR, never a set of unrelated revisions.
export function checkIdentity(record, expected) {
  for (const field of ["pr", "author", "head", "merge", "job", "checked"]) {
    assert(expected[field] && record[field] === expected[field], "Evidence identity mismatch: " + field);
  }
}

export function checkMerge(commit, head, pr) {
  // Same two-parent ownership rule as tools/credit.sh. PRs can share a head.
  const subject = commit.commit.message.split("\n", 1)[0];
  assert(commit.parents.length === 2 && commit.parents[1].sha === head && commit.files.length === 1);
  assert(subject.endsWith(` (#${pr})`) || subject.startsWith(`Merge pull request #${pr} from `),
    "Merge does not identify this PR");
}

export function archivedVerdict(zip, pr) {
  const temp = mkdtempSync(tmpdir() + "/verdict-");
  try {
    const archive = temp + "/verdict.zip";
    writeFileSync(archive, zip);
    const read = name => execFileSync("unzip", ["-p", archive, name]);
    assert.equal(read("pr.txt").toString().trim(), pr);
    return read("verdict.json");
  } finally {
    rmSync(temp, { recursive: true });
  }
}

export function checkedPaths(v, item) {
  assert(/^[\w.'-]+$/.test(item) && v.problem === item && v.file === `proofs/${item}.lean`);
  assert(v.verdict === "accepted" && v.ok === true, "Expected an accepted verdict");
  const reduction = item.match(/^(.+\.R\d+)\.H\d+$/)?.[1];
  const moduleId = (reduction ?? item).replace(/[^A-Za-z0-9]/g, "_");
  const expected = reduction ? "OMAReductions.R_" : "OMAStatements.S_";
  assert.equal(v.imports, expected + moduleId, "Unsupported target: expected a local statement or reduction");
  const target = reduction ? `reductions/${reduction}.lean` : `statements/${item}.lean`;
  // Older local statement verdicts (e.g. #34235) omit prerequisite.
  if (reduction || v.prerequisite !== undefined) assert.equal(v.prerequisite, target);
  return [v.file, target, "data/catalog.json", "tools/check.sh"];
}

function exportEvidence(pr, dir, cert) {
  assert(/^[1-9]\d*$/.test(pr) && dir, "Usage: node scripts/export-evidence.mjs PR NEW_DIRECTORY [certificate.json]");
  const pull = get("pulls/" + pr);
  const head = pull.head.sha, merge = pull.merge_commit_sha;
  assert(pull.merged && pull.base.ref === "main" && pull.changed_files === 1, "Expected a single-file merge to main");
  const commit = get("commits/" + merge);
  const [file] = commit.files;
  checkMerge(commit, head, pr);
  assert(/^proofs\/[\w.'-]+\.lean$/.test(file.filename) && ["added", "modified"].includes(file.status));
  const item = file.filename.slice(7, -5);
  const jobs = get("commits/" + head + "/check-runs").check_runs.filter(j =>
    j.name === "check" && j.conclusion === "success" && j.details_url?.startsWith(github + "/actions/runs/"));
  assert.equal(jobs.length, 1, "Expected one successful check job");
  const job = get("actions/jobs/" + jobs[0].id);
  const run = get("actions/runs/" + job.run_id);
  assert(run.path === ".github/workflows/check-proof.yml" && run.display_title === "check-proof #" + pr &&
    run.event === "pull_request" && run.head_sha === head && job.head_sha === head &&
    run.run_attempt === job.run_attempt && run.conclusion === "success" && job.conclusion === "success");
  const artifacts = get("actions/runs/" + run.id + "/artifacts").artifacts.filter(a => a.name === "verdict");
  assert(artifacts.length <= 1, "Ambiguous verdict");
  const [artifact] = artifacts;
  const record = {
    pr: pull.html_url, author: pull.user.login, head, merge, signed: false,
    job: job.html_url, run: run.id, attempt: job.run_attempt, conclusion: job.conclusion,
    verdict: null, certificateId: null,
  };
  if (!artifact || artifact.expired) {
    record.status = "incomplete";
    record.reason = "Missing or expired verdict artifact";
  } else {
    const log = api("actions/jobs/" + job.id + "/logs").toString();
    const matches = [...log.matchAll(/git log -1 --format=%H\r?\n\S+ ([a-f0-9]{40})\s*$/gm)];
    assert.equal(matches.length, 1, "Cannot identify CI checkout");
    const checked = matches[0][1];
    record.checked = checked;
    const lean = log.match(/Lean \(version [^\r\n]+/);
    if (lean) record.loggedLean = lean[0];
    const zip = api("actions/artifacts/" + artifact.id + "/zip");
    assert.equal("sha256:" + hash(zip), artifact.digest);
    const raw = archivedVerdict(zip, pr);
    const v = JSON.parse(raw);
    const paths = checkedPaths(v, item);
    record.verdict = { artifact: artifact.id, archiveDigest: artifact.digest, sha256: hash(raw),
      result: v.verdict, polarity: v.polarity, theorem: v.theorem };
    const refs = paths.flatMap(path => [checked + ":" + path, merge + ":" + path]);
    if (file.status === "modified") refs.push(commit.parents[0].sha + ":" + file.filename);
    const ids = blobIds(refs);
    if (file.status === "modified") record.predecessor = ids.pop();
    record.files = paths.map((path, i) => ({ path, checked: ids[2 * i], merged: ids[2 * i + 1] }));
    assert.equal(record.files[0].merged, file.sha);
    record.mismatches = mismatches(record.files);
    record.status = record.mismatches.length ? "mismatch" : "matched";
    const fc = JSON.parse(bytes(record.files[2].checked)).meta.upstreamCommit;
    assert(isGitId(fc));
    const dep = path => Buffer.from(get(`contents/${path}?ref=${fc}`, upstream).content, "base64").toString();
    record.declared = { formalConjectures: fc, lean: dep("lean-toolchain").trim(),
      mathlib: JSON.parse(dep("lake-manifest.json")).packages.find(p => p.name === "mathlib").rev };
    if (cert) record.certificateId = certificateId(JSON.parse(readFileSync(cert)), pr, item, v.polarity);
    const proof = bytes(record.files[0].checked), statement = bytes(record.files[1].checked);
    mkdirSync(dir);
    writeFileSync(dir + "/verdict.zip", zip);
    writeFileSync(dir + "/verdict.json", raw);
    writeFileSync(dir + "/proof.lean", proof);
    writeFileSync(dir + "/target.lean", statement);
  }
  if (!record.verdict) mkdirSync(dir);
  writeFileSync(dir + "/evidence.json", JSON.stringify(record, null, 2) + "\n");
  console.log(pr, record.status, dir);
  if (record.status !== "matched") process.exitCode = 1;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) exportEvidence(...process.argv.slice(2));
