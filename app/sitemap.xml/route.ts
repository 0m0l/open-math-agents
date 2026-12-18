import { SITE } from "@/lib/site";
import { childSitemaps } from "@/lib/sitemaps";
import { sitemapIndexXml } from "@/lib/seocore";

// The sitemap index: one child sitemap for the pages, then one per 10,000 problems (lib/sitemaps.ts). It replaces
// app/sitemap.ts, whose single file stopped at 50,000 URLs (the protocol's limit) while the catalogue is larger.
export const revalidate = 3600;
export function GET() {
  const xml = sitemapIndexXml(childSitemaps().map((name) => ({ url: `${SITE}/sitemaps/${name}.xml` })));
  return new Response(xml, { headers: { "Content-Type": "application/xml; charset=utf-8", "Cache-Control": "public, max-age=0, s-maxage=3600" } });
}
