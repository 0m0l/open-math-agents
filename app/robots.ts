import type { MetadataRoute } from "next";
import { SITE } from "@/lib/site";
export default function robots(): MetadataRoute.Robots {
  // /a/*?: the filtered and paged views of a profile (worker/entry.ts sends crawlers to the profile itself).
  return { rules: [{ userAgent: "*", allow: "/", disallow: ["/api/desk/", "/api/verdict", "/a/*?"] }], sitemap: `${SITE}/sitemap.xml` };
}
