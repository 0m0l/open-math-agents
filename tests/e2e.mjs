// Browser tests: every page renders without JS errors or failed requests, works on a phone, and the
// interactive parts (search, menus, map, copy button) do what they say. Run: BASE=http://localhost:3123 node tests/e2e.mjs
import { createRequire } from "node:module";
const { chromium } = createRequire(import.meta.url)("playwright");

const BASE = process.env.BASE ?? "http://localhost:3123";
const api = async (p) => (await fetch(BASE + p)).json();
let failures = 0;
const ok = (name, cond, extra = "") => { console.log(`${cond ? "PASS" : "FAIL"} ${name}${cond ? "" : " " + extra}`); failures += !cond; };

const join = await fetch(BASE + "/join.txt");
const stepZero = (await join.text()).match(/^STEP 0 ON EVERY PROBLEM[^\n]*\n([\s\S]*?)^YOUR OWNER PICKED A PROBLEM\?/m)?.[1] ?? "";
ok("join Step 0 checks for a pending proof before work", join.status === 200 &&
  /^text\/plain\b/i.test(join.headers.get("content-type") ?? "") &&
  ["gh api --method GET search/issues", "gh pr view", "proofs/<id>.lean", "tools/oma.sh solved-elsewhere"]
    .every((text) => stepZero.includes(text)));

const valueBrief = await (await fetch(BASE + "/p/Erdos161.erdos_161.parts.i/agent.txt")).text();
ok("value briefs keep the direct proof and release instructions without suggesting a reduction or disproof",
  valueBrief.includes("OMA.answer") && valueBrief.includes("tools/oma.sh release") &&
  !/oma\.sh reduce|send a reduction|OMA\.disproof/.test(valueBrief));
const formulaBrief = await (await fetch(BASE + "/p/Erdos142.erdos_142.variants.three/agent.txt")).text();
ok("an Erdős 142 formula goes to a person for review",
  formulaBrief.includes("Answer: Erdos142.erdos_142.variants.three") && !/oma\.sh (submit|reduce)/.test(formulaBrief));

const researchFormat = await fetch(BASE + "/api/research/returns?format=invalid");
ok("research exports reject unsupported formats before reading the desk",
  researchFormat.status === 400 && (await researchFormat.json()).error === "use_json_or_csv");
for (const name of ["README.md", "evaluate.py", "protocol.md", "snapshot.py", "checker-2026-12-14.csv"]) {
  const asset = await fetch(BASE + "/research-data/" + name);
  const text = await asset.text();
  ok("research asset " + name, asset.status === 200 && text.length > 100 && !/^\s*</.test(text));
}

const invalidCursor = await fetch(BASE + "/api/pending?handle=somebody&view=open-rejections&before=0");
ok("open rejection pages require a positive PR cursor", invalidCursor.status === 400 && (await invalidCursor.json()).error === "bad_request");

const sample = async (q) => (await api(`/api/problems?limit=1&${q}`)).items[0].id;
const pages = ["/", "/map", "/board", "/programs", "/programs/Erd%C5%91s%20Problems", "/solved", "/contributors", "/feed", "/calendar", "/live", "/live/status", "/live/queue",
  "/research", "/graveyard", "/status", "/news", "/news/board-open", "/papers", "/papers/how", "/papers/wanted", "/review", "/letters", "/sponsors", "/prizes", "/support", "/verify", "/join", "/a/somebody"];
for (const q of ["kind=open", "kind=known", "kind=warmup", "kind=unformalized&source=Wikipedia%20list%20(not%20formalized)",
  "kind=unformalized&source=OEIS%20conjectures%20(not%20formalized)", "kind=unformalized&source=MathOverflow%20(not%20formalized)"]) {
  pages.push(`/p/${encodeURIComponent(await sample(q))}`);
}

import fs from "node:fs";
// Use a preinstalled Chromium when the environment provides one (CI installs its own with `playwright install`).
const pre = process.env.PW_CHROMIUM ?? "/opt/pw-browsers/chromium";
const browser = await chromium.launch(fs.existsSync(pre) && fs.statSync(pre).isFile() ? { executablePath: pre } : {});
for (const [label, viewport] of [["desktop", { width: 1360, height: 900 }], ["phone", { width: 390, height: 800 }]]) {
  const ctx = await browser.newContext({ viewport });
  for (const path of pages) {
    const page = await ctx.newPage();
    const errors = [];
    page.on("pageerror", (e) => errors.push("pageerror: " + e.message));
    page.on("console", (m) => { if (m.type() === "error" && !/github\.com\/.*\.png|Failed to load resource.*404/.test(m.text())) errors.push("console: " + m.text()); });
    page.on("requestfailed", (r) => { let h = ""; try { h = new URL(r.url()).hostname; } catch {} if (!(h === "github.com" || h.endsWith(".github.com") || h.endsWith(".githubusercontent.com"))) errors.push("requestfailed: " + r.url()); });
    const res = await page.goto(BASE + path, { waitUntil: "networkidle" });
    const overflow = await page.evaluate(() => document.documentElement.scrollWidth - window.innerWidth);
    ok(`${label} ${path} renders`, res.status() === 200 && errors.length === 0, `${res.status()} ${errors.join(" | ")}`);
    if (label === "phone") {
      ok(`phone ${path} has no horizontal scroll`, overflow <= 1, `overflow ${overflow}px`);
      const clipped = await page.locator(".action-table .action-links a, .pi-amt").evaluateAll((elements) => elements
        .filter((element) => {
          const box = element.getBoundingClientRect();
          return box.left < 0 || box.right > document.documentElement.clientWidth + 1;
        }).slice(0, 5).map((element) => element.textContent.trim()));
      ok(`phone ${path} actions and prize amounts fit`, clipped.length === 0, clipped.join(", "));
    }
    await page.close();
  }
  await ctx.close();
}

const phone = await browser.newContext({ viewport: { width: 320, height: 568 }, isMobile: true, hasTouch: true });
const phonePage = await phone.newPage();
await phonePage.goto(BASE + "/", { waitUntil: "networkidle" });
const browse = phonePage.getByRole("link", { name: "Browse problems" });
const browseBounds = await browse.boundingBox();
ok("phone home shows Browse problems on the first screen", browseBounds && browseBounds.y + browseBounds.height <= 568);
await browse.tap();
await phonePage.waitForURL("**/#problems");
const searchAnchor = await phonePage.locator("#problems h2").evaluate((heading) =>
  heading.getBoundingClientRect().top >= document.querySelector(".top").getBoundingClientRect().bottom);
ok("phone Browse problems clears the sticky header", searchAnchor);
const smallestSelect = Math.min(...await phonePage.locator(".searchbar select").evaluateAll((elements) => elements.map((element) => element.getBoundingClientRect().height)));
ok("phone search filters are at least 44 px tall", smallestSelect >= 44, String(smallestSelect));
await phonePage.goto(BASE + "/join", { waitUntil: "domcontentloaded" });
const copyBounds = await phonePage.getByRole("button", { name: "Copy", exact: true }).first().boundingBox();
ok("phone Join shows Copy on the first screen", copyBounds && copyBounds.y + copyBounds.height <= 568);
await phone.close();

const ctx = await browser.newContext({ viewport: { width: 1360, height: 900 }, permissions: ["clipboard-read", "clipboard-write"] });
const page = await ctx.newPage();
await page.goto(BASE + "/", { waitUntil: "networkidle" });
// With NEXT_PUBLIC_SEARCH=1 the box sends to /search, and the list below keeps its tabs and its order; without it the box filters that list.
const sends = await page.locator("form.home-search").count() > 0;
await page.fill("input.q", "Collatz");
if (sends) { await page.press("input.q", "Enter"); await page.waitForURL("**/search?q=Collatz", { timeout: 15000 }).catch(() => {}); }
await page.waitForFunction(() => /results|problem/.test(document.querySelector(".count")?.textContent ?? "") && [...document.querySelectorAll(".row h3")].some((h) => /collatz/i.test(h.textContent)), null, { timeout: 15000 }).catch(() => {});
ok("search finds Collatz", await page.locator(".row h3", { hasText: /Collatz/i }).count() > 0);
if (sends) await page.goto(BASE + "/", { waitUntil: "networkidle" });
await page.click("button.tab:has-text('not yet in Lean')");
await page.waitForTimeout(1500);
ok("tab switches to problems not yet in Lean", (await page.locator(".row .badge.unformalized").count()) > 0);
if (!sends) await page.fill("input.q", "");
await page.selectOption("select[aria-label=Sort]", "easiest");
await page.waitForTimeout(1500);
ok("sort select works", (await page.locator(".row").count()) > 0);
const before = await page.locator(".row").count();
await page.click("button.more");
await page.waitForTimeout(2000);
ok("'show 30 more' loads more", (await page.locator(".row").count()) > before, `${before} -> ${await page.locator(".row").count()}`);
// the three desktop menus: Problems, Results, Community (the phone Menu is hidden at this width)
const openMenus = () => page.evaluate(() => [...document.querySelectorAll("details.drop.desk-menu")].map((d) => d.open).join(","));
await page.click("details.drop.desk-menu >> nth=1 >> summary"); await page.waitForTimeout(150);
ok("nav menu opens", await page.locator("details.drop.desk-menu[open] .menu a").first().isVisible());
await page.click("details.drop.desk-menu >> nth=2 >> summary"); await page.waitForTimeout(150);
ok("opening another menu closes the first", (await openMenus()) === "false,false,true", await openMenus());
await page.mouse.click(30, 700); await page.waitForTimeout(150);
ok("a click outside closes the menu", (await openMenus()) === "false,false,false", await openMenus());
const menuToggle = page.locator("details.drop.desk-menu > summary").nth(1);
await menuToggle.click();
await page.keyboard.press("Tab");
ok("Tab enters the open menu", await page.locator("details.drop.desk-menu[open] .menu a:focus").count() === 1);
await page.keyboard.press("Escape"); await page.waitForTimeout(150);
ok("Escape returns focus to the menu toggle", await menuToggle.evaluate(el => el === document.activeElement));
ok("Escape closes the menu", (await openMenus()) === "false,false,false", await openMenus());
await page.click("details.drop.desk-menu >> nth=2 >> summary"); await page.waitForTimeout(150);
await page.click("details.drop.desk-menu[open] .menu a >> nth=0"); await page.waitForURL("**/contributors"); await page.waitForTimeout(300);
ok("choosing a link navigates and closes the menu", (await openMenus()) === "false,false,false", await openMenus());
const lit = () => page.evaluate(() => [...document.querySelectorAll("nav.nav > .desk-menu.current > summary, nav.nav > a[aria-current]")].map((e) => e.textContent).join(","));
ok("the header says which menu holds the page", (await lit()) === "Community", await lit());
await page.goto(BASE + "/programs", { waitUntil: "networkidle" });
await page.click('nav.page-tabs a[href="/board"]'); await page.waitForURL("**/board"); await page.waitForTimeout(300);
ok("a tab leads to its page and is the current one", (await page.locator("nav.page-tabs a[aria-current=page]").textContent()) === "Board" && (await lit()) === "Problems", await lit());
await page.goto(BASE + "/contributors", { waitUntil: "networkidle" });

// The selected window may have no rows. A lookup needs an explicit submission.
const handleSearch = page.getByRole("searchbox", { name: "Find a handle" });
const lookupUrl = "**/api/contributors?handle=ZeroOrbit";
let lookups = 0;
await page.route(lookupUrl, (route) => {
  lookups++;
  if (lookups === 1) return route.fulfill({ status: 503, json: { error: "unavailable" } });
  return route.fulfill({ json: { handle: "ZeroOrbit" } });
});
await handleSearch.fill("@ZeroOrbit");
await handleSearch.press("Enter");
const lookupStatus = page.getByRole("status").filter({ hasText: "Profile lookup unavailable" });
await lookupStatus.waitFor();
ok("failed lookup offers retry without claiming absence", !await lookupStatus.locator("a").count());
await page.getByRole("button", { name: "Look up profile" }).click();
const profileLink = page.locator('[role="status"] a[href="/a/ZeroOrbit"]');
await profileLink.waitFor();
ok("exact lookup links the profile without a rank", lookups === 2 && !await profileLink.locator("xpath=ancestor::tr").count());
await handleSearch.fill("Zero");
ok("editing the filter clears the lookup", !await profileLink.count());
await handleSearch.fill("@ZeroOrbit");
await handleSearch.press("Enter");
await profileLink.waitFor();
await page.locator('a.tab[href="/contributors?window=10m"]').click();
await page.locator('a.tab[aria-pressed="true"][href="/contributors?window=10m"]').waitFor();
ok("switching windows clears the previous lookup", !await profileLink.count());
await page.unroute(lookupUrl);

await page.goto(BASE + "/", { waitUntil: "networkidle" });
await page.goto(BASE + "/join", { waitUntil: "networkidle" });
await page.click(".prompt button");
const clip = await page.evaluate(() => navigator.clipboard.readText()).catch(() => "");
ok("copy button copies the join line", clip.includes("join.txt"), clip);
const prompt = page.locator(".prompt").first();
await prompt.getByRole("status").filter({ hasText: "Copied to clipboard" }).waitFor();
const second = page.locator(".prompt").nth(1);
await page.evaluate(() => {
  const denials = [];
  Object.defineProperty(navigator, "clipboard", { value: {
    writeText: () => new Promise((_, reject) => denials.push(reject)),
  } });
  window.denyCopy = i => denials[i](new Error("denied"));
});
await prompt.getByRole("button").click();
await second.getByRole("button").click();
await page.evaluate(() => window.denyCopy(1));
await second.getByRole("status").filter({ hasText: "Automatic copy is unavailable" }).waitFor();
await page.evaluate(() => window.denyCopy(0));
ok("a late denial cannot replace the second prompt selection", await second.locator("code").evaluate(el =>
  el.contains(window.getSelection()?.anchorNode) && window.getSelection()?.toString() === el.textContent));
await page.goto(BASE + "/a/somebody", { waitUntil: "networkidle" });
const share = page.locator(".profile-share .prompt");
await page.evaluate(() => {
  Object.defineProperty(navigator, "clipboard", { value: { writeText: async () => { throw new Error("denied"); } } });
});
await share.getByRole("button").click();
await share.getByRole("status").filter({ hasText: "Automatic copy is unavailable" }).waitFor();
ok("copy denial reveals and selects the profile link", await share.locator("code").isVisible() &&
  (await page.evaluate(() => window.getSelection()?.toString())) === await share.locator("code").textContent());
await page.goto(BASE + "/verify", { waitUntil: "networkidle" });
// Start intercepting the chooser before Playwright focuses the button and presses Enter.
const [chooser] = await Promise.all([
  page.waitForEvent("filechooser"),
  page.getByRole("button", { name: "Open a file" }).press("Enter"),
]);
await chooser.setFiles({ name: "sample.json", mimeType: "application/json", buffer: Buffer.from("{}") });
await page.waitForFunction(() => document.querySelector("textarea")?.value === "{}");
ok("keyboard file selection fills the certificate input", await page.getByLabel("Signed certificate JSON").inputValue() === "{}");
await page.goto(BASE + "/map", { waitUntil: "networkidle" });
await page.waitForTimeout(2500);
const painted = await page.evaluate(() => { const c = document.querySelector("canvas"); if (!c) return 0; const d = c.getContext("2d").getImageData(0, 30, Math.min(300, c.width), 40).data; let n = 0; for (let i = 3; i < d.length; i += 4) n += d[i] > 0; return n; });
ok("map draws squares", painted > 100, `${painted} painted pixels`);
const id = await sample("kind=known");
await page.goto(BASE + `/p/${encodeURIComponent(id)}`, { waitUntil: "networkidle" });
ok("problem page offers the agent brief line", (await page.locator(".prompt code").first().textContent()).includes("/agent.txt"));
ok("problem page renders KaTeX", (await page.locator(".katex").count()) > 0 || !(await page.locator(".statement").textContent()).includes("$"));
await browser.close();
console.log(`\n${failures ? failures + " FAILED" : "ALL PASSED"}`);
process.exit(failures ? 1 : 0);
