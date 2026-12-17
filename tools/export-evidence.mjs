// node tools/export-evidence.mjs PR NEW_DIRECTORY
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, renameSync, writeFileSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { pathToFileURL } from "node:url";

const repo = "lefttosolve2/open-math-agents";
const github = "https://github.com/" + repo;
const isGitId = value => typeof value === "string" && /^[a-f0-9]{40}$/.test(value);

const hash = (bytes, algorithm = "sha256") => createHash(algorithm).update(bytes).digest("hex");
function gh(...args) {
  return execFileSync("gh", ["api", ...args], {
    timeout: 60000, maxBuffer: 16 << 20, stdio: ["ignore", "pipe", "ignore"],
  });
}
const api = (path, ...args) => gh("repos/" + repo + "/" + path, ...args);
const get = path => JSON.parse(api(path));

// Resolve all paths together. Large repositories can throttle individual Contents requests.
function blobIds(expressions) {
  const fields = expressions.map((expr, i) => `f${i}: object(expression: ${JSON.stringify(expr)}) { ... on Blob { oid } }`);
  const query = `{ repository(owner:"lefttosolve2",name:"open-math-agents") { ${fields.join(" ")} } }`;
  const result = JSON.parse(gh("graphql", "-f", "query=" + query)).data.repository;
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
  const data = api("git/blobs/" + sha, "-H", "Accept: application/vnd.github.raw+json");
  assert.equal(gitBlob(data), sha);
  return data;
}

export function mismatches(files) {
  for (const { path, checked, merged } of files) {
    assert(isGitId(checked) && isGitId(merged), "Missing or invalid Git blob ID: " + path);
  }
  return files.filter(f => f.checked !== f.merged).map(f => f.path);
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
    const unzip = (...args) => execFileSync("unzip", args, { timeout: 5000, maxBuffer: 1 << 20,
      env: { PATH: process.env.PATH }, stdio: ["ignore", "pipe", "ignore"] });
    assert.deepEqual(unzip("-Z1", archive).toString().trimEnd().split(/\r?\n/).sort(), ["pr.txt", "verdict.json"]);
    const read = name => unzip("-p", archive, name);
    assert.equal(read("pr.txt").toString().trim(), pr);
    return read("verdict.json");
  } finally {
    rmSync(temp, { recursive: true });
  }
}

export function checkedPaths(v, item) {
  assert(/^[\w.'-]+$/.test(item) && v.problem === item && v.file === `proofs/${item}.lean`);
  assert(v.verdict === "accepted" && v.ok === true, "Expected an accepted verdict");
  assert((v.polarity === "proof" && v.theorem === "OMA.solution") ||
    (v.polarity === "disproof" && v.theorem === "OMA.disproof"), "Invalid proof polarity or theorem");
  // Mirror tools/lint.py: a proof of a reduction hypothesis is a step.
  const step = item.match(/^(.+\.R\d{1,2})\.(H[1-4])$/);
  const reduction = step?.[1];
  const moduleId = (reduction ? "R_" : "S_") + (reduction ?? item).replace(/[^A-Za-z0-9]/g, "_");
  const expected = reduction ? "OMAReductions." : "OMAStatements.";
  assert.equal(v.imports, expected + moduleId, "Unsupported target: expected a local statement or reduction");
  assert.equal(v.type, step ? "step" : "proof", "Wrong verdict type");
  if (step) {
    assert.equal(v.needsReduction, reduction);
    assert.equal(v.target, `OMA.${moduleId}.${step[2]}`, "Wrong reduction hypothesis");
  } else {
    assert.equal(v.decl, `OMA.${moduleId}.main`);
    assert.equal(v.target, "type_of% @" + v.decl, "Wrong statement target");
  }
  const target = reduction ? `reductions/${reduction}.lean` : `statements/${item}.lean`;
  // Older local statement verdicts (e.g. #34235) omit prerequisite.
  if (reduction || v.prerequisite !== undefined) assert.equal(v.prerequisite, target);
  return [v.file, target, "data/catalog.json", "tools/check.sh"];
}

export function checkout(log, artifact) {
  const match = [...log.matchAll(/^\S+ \[command\]\/usr\/bin\/git log -1 --format=%H\r?\n\S+ ([a-f0-9]{40})\r?$/gm)];
  const uploads = [...log.matchAll(/^\S+ Artifact verdict\.zip successfully finalized\. Artifact ID (\d+)\r?$/gm)];
  assert(match.length === 1 && uploads.length === 1 && match[0].index < uploads[0].index &&
    uploads[0][1] === String(artifact), "Unknown checkout or verdict upload");
  const groups = /^\S+ ##\[group\]Run ([^\r\n]+)/gm;
  const steps = [...log.matchAll(groups)];
  for (const [event, action] of [[match[0], "checkout"], [uploads[0], "upload-artifact"]]) {
    const name = "actions/" + action + "@v4";
    assert.equal(steps.filter(s => s[1].startsWith("actions/" + action + "@")).length, 1);
    assert.equal(steps.filter(s => s.index < event.index).at(-1)?.[1], name);
  }
  return match[0][1];
}

function exportEvidence(pr, dir, record) {
  const pull = get("pulls/" + pr);
  const head = pull.head.sha, merge = pull.merge_commit_sha;
  assert(pull.merged && pull.base.ref === "main" && pull.changed_files === 1, "Expected a single-file merge to main");
  assert(isGitId(head) && isGitId(merge));
  Object.assign(record, { head, merge });
  const commit = get("commits/" + merge);
  assert.equal(commit.sha, merge);
  const [file] = commit.files;
  checkMerge(commit, head, pr);
  assert(/^proofs\/[\w.'-]+\.lean$/.test(file.filename) && ["added", "modified"].includes(file.status));
  const item = file.filename.slice(7, -5);
  const checks = get("commits/" + head + "/check-runs?filter=all&per_page=100");
  assert.equal(checks.total_count, checks.check_runs.length);
  const jobs = checks.check_runs.filter(j => j.app?.slug === "github-actions" &&
    j.name === "check" && j.conclusion === "success" && j.details_url?.startsWith(github + "/actions/runs/"));
  assert.equal(jobs.length, 1, "Expected one successful check job");
  const job = get("actions/jobs/" + jobs[0].id);
  const run = get("actions/runs/" + job.run_id);
  Object.assign(record, { job: job.html_url, run: run.id, attempt: job.run_attempt });
  assert(job.id === jobs[0].id && job.name === "check" && run.id === job.run_id &&
    Number.isSafeInteger(job.run_attempt) && job.run_attempt > 0 && run.check_suite_id === jobs[0].check_suite.id);
  assert(run.path === ".github/workflows/check-proof.yml" && run.display_title === "check-proof #" + pr &&
    run.event === "pull_request" && run.head_sha === head && job.head_sha === head &&
    run.run_attempt === job.run_attempt && run.conclusion === "success" && job.conclusion === "success",
    "Workflow, head or attempt mismatch");
  const list = get("actions/runs/" + run.id + "/artifacts?per_page=100");
  assert.equal(list.total_count, list.artifacts.length);
  const artifacts = list.artifacts.filter(a => a.name === "verdict");
  assert.equal(artifacts.length, 1, "Missing or ambiguous verdict");
  const [artifact] = artifacts;
  record.verdict = { artifact: artifact.id };
  assert(artifact.expired === false && artifact.size_in_bytes <= (1 << 20), "Expired or oversized verdict");
  const checked = checkout(api("actions/jobs/" + job.id + "/logs").toString(), artifact.id);
  record.checked = checked;
  const ci = get("commits/" + checked);
  assert(ci.sha === checked && ci.parents.length === 2 && ci.parents[1].sha === head &&
    ci.files.length === 1 && ci.files[0].filename === file.filename, "Unsupported checkout");
  const zip = api("actions/artifacts/" + artifact.id + "/zip");
  assert.equal("sha256:" + hash(zip), artifact.digest);
  const raw = archivedVerdict(zip, pr);
  const v = JSON.parse(raw);
  const paths = checkedPaths(v, item);
  record.verdict = { artifact: artifact.id, archiveDigest: artifact.digest, sha256: hash(raw),
    result: v.verdict, polarity: v.polarity, theorem: v.theorem };
  const refs = paths.flatMap(path => [checked + ":" + path, merge + ":" + path]);
  const ids = blobIds(refs);
  record.files = paths.map((path, i) => ({ path, checked: ids[2 * i], merged: ids[2 * i + 1] }));
  assert.equal(record.files[0].merged, file.sha);
  record.mismatches = mismatches(record.files);
  const names = ["proof.lean", "target.lean", "catalog.json", "check.sh"];
  mkdirSync(dir + "/checked");
  for (const [i, f] of record.files.entries()) {
    f.local = "checked/" + names[i];
    writeFileSync(dir + "/" + f.local, bytes(f.checked), { flag: "wx" });
  }
  writeFileSync(dir + "/verdict.json", raw, { flag: "wx" });
  record.status = record.mismatches.length ? "mismatch" : "matched";
}

function main(pr, dir, ...extra) {
  assert(/^[1-9]\d*$/.test(pr) && dir && !extra.length, "Usage: node tools/export-evidence.mjs PR NEW_DIRECTORY");
  mkdirSync(dir, { mode: 0o700 });
  const record = { pr: github + "/pull/" + pr };
  try {
    exportEvidence(pr, dir, record);
  } catch (error) {
    record.status = "incomplete";
    record.reason = error.code === "ERR_ASSERTION" && !error.generatedMessage && !error.message.includes("\n")
      ? error.message : "Evidence unavailable or invalid";
  }
  writeFileSync(dir + "/evidence.tmp", JSON.stringify(record, null, 2) + "\n", { flag: "wx" });
  renameSync(dir + "/evidence.tmp", dir + "/evidence.json");
  console.log(pr, record.status, ...(record.reason ? [record.reason] : record.mismatches));
  if (record.status !== "matched") process.exitCode = 1;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main(...process.argv.slice(2));
