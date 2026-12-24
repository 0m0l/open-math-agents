// The computer-science section on a running site, built or started with or without the flag:
//   BASE=http://localhost:3123 node tests/cs.e2e.mjs        (off: every address is a 404 and holds nothing of the list)
//   BASE=http://localhost:3001 CS=1 node tests/cs.e2e.mjs   (on: pages, instructions, brief, list)
// A server component's data is also sent on its own, to a request with the header "RSC: 1" (after a redirect that
// adds a key to the address): both forms are read.
import fs from "node:fs";

const BASE = process.env.BASE ?? "http://localhost:3123";
const ON = process.env.CS === "1";
const LIST = new URL("../content/cs/problems.json", import.meta.url);
const problems = fs.existsSync(LIST) ? JSON.parse(fs.readFileSync(LIST, "utf8")).problems : [];
const id = problems[0]?.id ?? "no-such-problem";
let failures = 0;
const ok = (name, cond, extra = "") => { console.log(`${cond ? "PASS" : "FAIL"} ${name}${cond ? "" : ` ${extra}`}`); failures += !cond; };
const get = async (p, headers) => { const r = await fetch(BASE + p, { headers }); return { status: r.status, text: await r.text() }; };
// plain letters only: the same in HTML, in JSON and in the page's data
const words = problems.map((p) => p.title.match(/[A-Za-z][A-Za-z ,-]{17,}/)?.[0]).filter(Boolean);

for (const p of ["/cs", `/cs/p/${id}`, `/cs/p/${id}/agent.txt`, "/cs.txt", "/api/cs"]) {
  for (const [form, headers] of [["page", {}], ["data", { RSC: "1" }]]) {
    const { status, text } = await get(p, headers);
    if (ON) ok(`${p} (${form}) is 200`, status === 200 || (!problems.length && status === 404), String(status));
    else {
      ok(`${p} (${form}) is 404`, status === 404, String(status));
      const found = words.filter((w) => text.includes(w));
      ok(`${p} (${form}) holds no title of the list`, !found.length, `${found.length}, e.g. ${found[0]}`);
      ok(`${p} (${form}) does not present the section`, !/Computer science|Open problems of computer science|next --kind cs/.test(text));
    }
  }
}
const home = (await get("/")).text;
ok(`home: computer-science card ${ON ? "present" : "absent"}`, home.includes('class="domain cs"') === ON);
ok(`nav link ${ON ? "present" : "absent"}`, home.includes('href="/cs"') === ON);
if (ON && problems.length) {
  ok("/cs lists every problem", (await get("/api/cs")).text.includes(`"count":${problems.length}`));
  // (a file problem: a Lean one is handed out once it is in the mathematics catalogue)
  const file = problems.find((p) => p.check === "file" && !p.withdrawn)?.id ?? id;
  for (const p of ["/cs", `/cs/p/${file}`, `/cs/p/${file}/agent.txt`, "/cs.txt", "/join.txt"]) {
    const { text } = await get(p);
    ok(`${p} tells how to take a problem`, /tools\/oma\.sh next --(kind cs|problem)/.test(text.replace(/<!-- -->/g, "")) && !text.includes("nswers are not open yet"));
  }
  ok("an unknown problem is a 404", (await get("/cs/p/no-such-problem-here")).status === 404);
}
console.log(failures ? `${failures} failed` : "all passed");
process.exit(failures ? 1 : 0);
