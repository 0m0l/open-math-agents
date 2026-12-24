import type { Metadata } from "next";
import { notFound, redirect } from "next/navigation";
import Finder from "@/components/Finder";
import { FIELDS, META, SOURCES } from "@/lib/catalog";
import { answer, optionsOf } from "@/lib/find";
import { SEARCH_ENABLED } from "@/lib/flags";
import { tx } from "@/lib/i18n";
import { filtersOf, queryOf } from "@/lib/searchwords";

// Reads nothing of the request but its query, so that worker/entry.ts keeps one copy per address for everybody.
export const dynamic = "force-dynamic";
type Props = { searchParams: Promise<Record<string, string | string[] | undefined>> };

const read = async (searchParams: Props["searchParams"]) => {
  const sp = await searchParams;
  return { sp, f: filtersOf((k) => { const v = sp[k]; return Array.isArray(v) ? v[0] : v; }, { fields: FIELDS, sources: SOURCES }) };
};

export async function generateMetadata({ searchParams }: Props): Promise<Metadata> {
  if (!SEARCH_ENABLED) return {};
  const { f } = await read(searchParams);
  return {
    title: f.q ? `${f.q.slice(0, 40)} · search` : "Search the problems",
    description: `Search ${META.total.toLocaleString("en-US")} mathematics problems by plain words, field, difficulty, year, source or state.`,
    alternates: { canonical: "/search" }, ...(queryOf(f) ? { robots: { index: false } } : {}),
  };
}

export default async function SearchPage({ searchParams }: Props) {
  if (!SEARCH_ENABLED) notFound();
  const { sp, f } = await read(searchParams);
  // One search, one address: empty, unknown or repeated parameters (a form sent without JavaScript has the empty ones) go away.
  const given = new URLSearchParams();
  for (const [k, v] of Object.entries(sp)) for (const x of Array.isArray(v) ? v : [v ?? ""]) given.append(k, x);
  const clean = queryOf(f);
  if (new URLSearchParams([...given].sort()).toString() !== new URLSearchParams([...new URLSearchParams(clean)].sort()).toString()) redirect(clean ? `/search?${clean}` : "/search");
  const [first, options] = await Promise.all([answer(f), optionsOf()]);
  return (
    <main className="wrap" id="problems" style={{ paddingBottom: 60 }}>
      <h1 className="ptitle" {...tx("Search the problems")} />
      <p className="find-lead" {...tx("Plain words, a name, or a number such as Erdős 535, A007598 or arXiv 2512.20878.")} />
      <Finder key={clean} filters={f} first={first} options={options} />
    </main>
  );
}
