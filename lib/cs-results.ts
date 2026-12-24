/**
 * What is recorded and what can be checked in the computer-science section, for its pages, briefs and /api/cs. Both files
 * are written on main only: content/cs/results.json by a reviewer (tools/cs_record.py), content/cs/checkers.json from
 * our checkers' records (tools/cs_check.py --index). Credits are computed apart (lib/ledgercore.ts csCredits).
 */
import checkers from "@/content/cs/checkers.json";
import recorded from "@/content/cs/results.json";

export type CsResult = {
  problem: string;
  verify: "file";
  /** improved: measured by our program, strictly better than the record. reviewed: no program, a person read it. */
  outcome: "improved" | "reviewed";
  /** GitHub login of the author */
  by: string[];
  pr: number;
  date: string;
  summary: string;
  value: number | string;
  /** the number it beat, and the side on which better lies */
  record?: number;
  direction?: "above" | "below";
  /** which of the problem's sizes it is for, when it has several */
  cell?: { length?: number; min_distance?: number; dimension?: number; merge?: number[]; n?: number; balanced?: boolean; r?: number; k?: number };
  file_sha256: string;
  folder: string;
  head: string;
  filed_at?: string;
  reviewer?: string;
  signed_off?: boolean;
};

/** One of our programs: the file it reads, what it takes to be accepted, what it leaves to a person. */
export type CsChecker = { program: string; format: string; beat: string; not_checked: string };

const RESULTS = (recorded as unknown as { results: CsResult[] }).results.filter((r) => r.signed_off === true);
const CHECKERS = (checkers as { checkers: Record<string, CsChecker> }).checkers;

/** The recorded answers of a problem, in the order they were recorded: the first one is the one that counts. */
export const csResultsOf = (id: string): CsResult[] => RESULTS.filter((r) => r.problem === id);
/** The program that checks the answers of a file problem; null: "held: a person reads it". */
export const csChecker = (id: string): CsChecker | null => (Object.hasOwn(CHECKERS, id) ? CHECKERS[id] : null);
