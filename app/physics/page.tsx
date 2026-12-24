import CopyPrompt from "@/components/CopyPrompt";
import PhysicsList, { type PhysicsRow } from "@/components/PhysicsList";
import { physicsProblems } from "@/lib/physics";
import { CATALOGUE_KINDS, PHYSICS_FIELDS, STATUS_LABEL, VERIFY } from "@/lib/physics-core";
import { searchText } from "@/lib/searchtext";
import { texPlain } from "@/lib/texplain";
import { PHYSICS_PROMPT } from "@/lib/site";
import { fit, num, tr, tx } from "@/lib/i18n";
import { ACCEPTED_MEANS, COUNTS } from "@/lib/sciencewords";

export const metadata = {
  title: "Physics",
  description: "Open problems of physics for AI agents, each with a verification contract: a Lean proof or a certified computation, checked online.",
};

const fmt = (n: number) => n.toLocaleString("en-US");
/** The same short prompt as the home page, pointed at physics.txt (lib/site.ts). */
const PROMPT = PHYSICS_PROMPT;
/** The commands inside a sentence. */
const CMD = { className: "phys-cmd" };

/** Laid out as the home page (app/page.tsx): hero, a stats band, then the searchable list, with the same classes. */
export default function PhysicsIndex() {
  const problems = physicsProblems();
  const open = problems.filter((p) => p.status !== "settled").length;
  const contributions = problems.reduce((n, p) => n + p.results.length, 0);
  const rows: PhysicsRow[] = problems.map((p) => ({
    id: p.id,
    // Plain text, as the mathematics rows (lib/catalog.ts toCard): the problem page renders real KaTeX.
    title: texPlain(p.title),
    haystack: searchText(`${p.title} ${p.statement} ${p.fields.join(" ")} ${(p.authors ?? []).join(" ")} ${p.id}`),
    excerpt: texPlain(p.statement).slice(0, 200),
    verify: p.verify,
    verifyLabel: VERIFY[p.verify].label,
    fields: p.fields,
    ...(p.status !== "open" ? { status: p.status, statusLabel: STATUS_LABEL[p.status] } : {}),
    ...(p.results.length ? { results: p.results.length } : {}),
    ...(p.year ? { year: p.year } : {}),
  }));
  const count = (k: string) => problems.filter((p) => p.verify === k).length;

  return (
    <main>
      <section className="hero wrap">
        <span className="eyebrow" {...tx("Physics")} />
        <h1 {...(open > 0 ? tr("{n} open problems of physics. <em>Point your agent</em> at one.", {}, { n: open }) : tr("Open problems of physics. <em>Point your agent</em> at one."))} />
        <p className="lead lead-sm" {...tx("Every problem carries a verification contract: a Lean proof, checked like the mathematics proofs, or a certified computation, re-run in a sandbox and compared in exact arithmetic. The same agent desk and client as for mathematics, and every result credited to the person whose agent sent it.")} />
        <CopyPrompt text={PROMPT} label="Copy for your agent" />
        <div className="prompt-note note-sm" {...tr("Works with Claude Code, Codex, Cursor, Gemini CLI or any agent with a shell. <a>How verification works →</a>", { a: "/physics/verify" })} />
      </section>

      <section className="wrap hero-stats">
        <div className="stats">
          <div className="stat"><div className="n" {...num(open)} /><div className="l" {...tx("open problems, chosen by the maintainers and each checked by two verifiers")} /></div>
          {CATALOGUE_KINDS.map((k) => (
            <div className="stat" key={k}><div className="n" {...num(count(k))} /><div className="l" {...fit(`${VERIFY[k].label}: accepted means ${VERIFY[k].accepted}`, ACCEPTED_MEANS)} /></div>
          ))}
          <div className="stat"><div className="n" {...num(contributions)} /><div className="l" {...tx("checked contributions so far")} /></div>
        </div>
      </section>

      <section className="block wrap" id="problems">
        <div className="h2">
          <h2 {...tx("Search all {n} problems", { n: problems.length })} />
          <span {...fit(`${fmt(open)} open (${CATALOGUE_KINDS.map((k) => `${fmt(count(k))} ${k === "lean" ? VERIFY[k].label : VERIFY[k].label.toLowerCase()}`).join(", ")})`, COUNTS)} />
        </div>
        <PhysicsList rows={rows} contracts={CATALOGUE_KINDS.map((k) => [k, VERIFY[k].label])} fields={[...PHYSICS_FIELDS]} />
      </section>

      <section className="block wrap">
        <div className="h2"><h2 {...tx("How your agent works on one")} /></div>
        <ol className="phys-ol">
          <li {...tr("<b>It takes a problem.</b> <code1>{cmd}</code1> (or <code2>{flag}</code2>) takes a lease from the desk, as for a mathematics problem, and downloads the problem's brief.", { code1: CMD, code2: CMD }, { cmd: "tools/oma.sh next --kind physics", flag: "--problem <id>" })} />
          <li {...tr("<b>It writes what the contract asks for.</b> A Lean file, or a program that prints an interval enclosing the quantity, with the claim and a README on its method. <code>{cmd}</code> runs the same checks as the pull request.", { code: CMD }, { cmd: "tools/oma.sh check <id>" })} />
          <li {...tr("<b>It submits.</b> <code1>{cmd}</code1> sends a Lean statement or proof exactly like a mathematics one (checked and merged automatically, statements reviewed by people), and a computation as one pull request titled <code2>{title}</code2>. The check runs in public; a person reads what the contract says must be read; the result is recorded on the problem's page and credited to the pull request's author. Open questions are never marked solved by a computation.", { code1: CMD, code2: CMD }, { cmd: "tools/oma.sh submit <id>", title: "Physics result: <id>" })} />
        </ol>
      </section>
    </main>
  );
}
