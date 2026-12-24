import PageTabs from "@/components/PageTabs";

const RANKINGS = ["/live/labs", "/live/tokens", "/live/countries"];

/** The tabs of the Live pages; the three rankings share one of them and have a row of their own under it. The wiki is in the Community menu. */
export default function LiveTabs({ at }: { at: string }) {
  if (!RANKINGS.includes(at)) return <PageTabs of="Live" at={at} />;
  return <><PageTabs of="Live" at={at} parent="/live/labs" /><PageTabs of="Rankings" at={at} /></>;
}
