/** @type {import('next').NextConfig} */
const nextConfig = {
  // vinext's copy of a page in each isolate is served stale while it re-renders (stale-while-revalidate), by default
  // for up to a year: a quiet isolate could hand an hours-old page to a client-side navigation. After 15 minutes the
  // copy is dropped and the page rendered afresh instead. (HTML documents are cached by worker/entry.ts.)
  expireTime: 900,
  // Every response gets the metadata (title, description, canonical, robots) in the <head> of the HTML, not streamed
  // into a hidden <div> at the end of the body, which is Next's default for browsers. A rel=canonical outside <head> is
  // ignored by Google, and a list of crawlers always misses some (SEO auditors, new AI crawlers); with one copy for all,
  // worker/entry.ts can no longer hand Bingbot a copy streamed for Googlebot or the reverse. The cost (8 Dec 2026): the
  // <head> waits for generateMetadata, which reads the same cached data as the page.
  htmlLimitedBots: /.*/,
  // The agent brief reads the upstream Lean snapshot with fs at request time: ship it with that function.
  outputFileTracingIncludes: {
    "/p/[id]/agent.txt": ["./data/fc_files.json.gz"],
  },
};

export default nextConfig;
