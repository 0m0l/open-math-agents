import "server-only";
import { csStatusOf, raisedRecord, type CsExtras, type CsProblem, type CsRecord, type CsResult, type CsStatus } from "@/lib/cs-core";
import { getProblem } from "@/lib/catalog";
import { CS_ENABLED } from "@/lib/flags";
import { texPlain } from "@/lib/texplain";

// Bundled at build time (a Worker has no file system). The /cs pages and the desk import this module: the home page reads the
// one number it shows from content/cs/meta.json, so that it does not load the catalogue.
// With the section off the catalogue is empty, not merely hidden: a page is rendered, and its data sent to a request with
// the header "RSC: 1", even when the layout answers 404. The file may also be missing: the list is added after the code.
const FILES = CS_ENABLED ? (import.meta.glob("/content/cs/problems.json", { import: "default", eager: true }) as Record<string, { problems: CsProblem[] }>) : {};
const CATALOGUE = Object.values(FILES)[0]?.problems ?? [];
const BY_ID = new Map(CATALOGUE.map((p) => [p.id, p]));
// The records our checking programs read (tools/cs/records and tools/cs/more/records, <id>.json) and the accepted answers
// (content/cs/results.json, tools/cs_record.py): the same files, so a page never shows another record than the check
// applies. Only the problems of content/cs/checkers.json (tools/cs_check.py --index): a program or a problem switched off
// in tools/cs/on.json is read by a person, on the page as in the check.
const RECORDS = CS_ENABLED ? (import.meta.glob(["/tools/cs/records/*.json", "/tools/cs/more/records/*.json"], { import: "default", eager: true }) as Record<string, CsRecord>) : {};
const CHECKED = CS_ENABLED ? (import.meta.glob("/content/cs/checkers.json", { import: "default", eager: true }) as Record<string, { checkers?: Record<string, unknown> }>) : {};
const ON = Object.values(CHECKED)[0]?.checkers ?? {};
const RECORD = new Map(Object.values(RECORDS).filter((r) => r?.id && r.program && Object.hasOwn(ON, r.id)).map((r) => [r.id, r]));
const RESULT_FILES = CS_ENABLED ? (import.meta.glob("/content/cs/results.json", { import: "default", eager: true }) as Record<string, { results?: CsResult[] }>) : {};
// a hand-edited file must not break a page: entries of the wrong shape, or not signed off, are left out
const RESULTS = (Object.values(RESULT_FILES)[0]?.results ?? []).filter((r) => r && typeof r.problem === "string" && Array.isArray(r.by) && r.by.every((b) => typeof b === "string") &&
  Number.isInteger(r.pr) && typeof r.date === "string" && typeof r.summary === "string" && r.signed_off === true);

// Lean problems that the mathematics catalogue already has under another id (data/cs_lean.json): taken there.
const LEAN_FILES = CS_ENABLED ? (import.meta.glob("/data/cs_lean.json", { import: "default", eager: true }) as Record<string, { twins?: Record<string, { same?: string }> }>) : {};
const TWINS = Object.values(LEAN_FILES)[0]?.twins ?? {};

/** Plain text of a title or a statement (lib/texplain.ts). Most of them are plain text already: outside $…$ their
 * braces are set braces, "{0,1}^n", which texPlain would drop as TeX groups; those of 2^{n} are groups. */
export const csPlain = (s: string): string =>
  texPlain(s.replace(/\\\[([\s\S]+?)\\\]/g, "$$$$$1$$$$").split(/(\$\$[\s\S]+?\$\$|\$[^$\n]+?\$)/)
    .map((t, i) => (i % 2 || t.includes("\\") ? t : t.replace(/[\^_]\{[^{}]*\}|[{}]/g, (m) => (m.length > 1 ? m : `\\${m}`)))).join(""));

export const csProblems = (): CsProblem[] => CATALOGUE;
export const csProblem = (id: string): CsProblem | null => BY_ID.get(id) ?? null;

/** The record our program applies to a file problem, accepted answers taken in, or null: then a person reads the answer. */
export const csRecord = (id: string): CsRecord | null => {
  const r = BY_ID.get(id)?.check === "file" ? RECORD.get(id) : undefined;
  return r ? raisedRecord(r, csResults(id)) : null;
};
export const csResults = (id: string): CsResult[] => RESULTS.filter((r) => r.problem === id);
export const csStatus = (p: CsProblem): CsStatus => csStatusOf(p, csResults(p.id), RECORD.get(p.id));
/** A Lean problem is a mathematics catalogue problem, as physics' Lean contract (scripts/build_data.mjs): the desk hands
 * it out as one, first its statement ("unformalized"), then its proof. */
export const csExtras = (p: CsProblem): CsExtras => {
  const m = p.check === "lean" ? getProblem(p.id) : undefined;
  const twin = p.check === "lean" && !m && Object.hasOwn(TWINS, p.id) ? TWINS[p.id].same : undefined;
  return { record: csRecord(p.id), results: csResults(p.id), ...(twin && getProblem(twin) ? { twin } : {}), listed: !!m, onMain: !!m && m.kind !== "unformalized" };
};
