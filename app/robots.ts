import type { MetadataRoute } from "next";
import { SEARCH_ENABLED } from "@/lib/flags";
import { SITE } from "@/lib/site";
export default function robots(): MetadataRoute.Robots {
  // /a/*?: the filtered and paged views of a profile (worker/entry.ts sends crawlers to the profile itself).
  // /search?: every combination of words and filters (app/search); /search itself is for search engines.
  return { rules: [{ userAgent: "*", allow: "/", disallow: ["/api/desk/", "/api/verdict", "/a/*?"].concat(SEARCH_ENABLED ? "/search?" : []) }], sitemap: `${SITE}/sitemap.xml` };
}
