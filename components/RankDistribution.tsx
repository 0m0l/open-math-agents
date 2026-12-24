"use client";
import { useEffect, useRef, useState } from "react";
import RankBars from "@/components/RankBars";

/** RankBars, drawn when its <details> is opened: the panel starts closed, and its 500 bars were in every profile page twice
 * (the HTML and the page's data). Without JavaScript one line says the same in words (noscript). The box keeps the
 * drawing's height (.rankcard .dist, globals.css) until then. */
const points = (v: number) => `${v.toLocaleString("en-US")} point${v === 1 ? "" : "s"}`;
/** rows: highest score first, as drawn. */
function inWords(rows: [string, number][], me: number) {
  const n = rows.length, mid = (rows[Math.floor((n - 1) / 2)][1] + rows[Math.ceil((n - 1) / 2)][1]) / 2;
  return `${n.toLocaleString("en-US")} people on this board: highest ${points(rows[0][1])}, median ${points(mid)}, lowest ${points(rows[n - 1][1])}. `
    + (me >= 0 ? `This contributor is #${me + 1} with ${points(rows[me][1])}.` : "This contributor is not listed.");
}
export default function RankDistribution({ rows, me }: { rows: [string, number][]; me: number }) {
  const ref = useRef<HTMLDivElement>(null);
  const [open, setOpen] = useState(false);
  useEffect(() => {
    const d = ref.current?.closest("details");
    if (!d) return;
    const check = () => setOpen(d.open);
    check();
    d.addEventListener("toggle", check);
    return () => d.removeEventListener("toggle", check);
  }, []);
  return (
    <div ref={ref} style={{ minHeight: 60 }}>
      {open ? <RankBars rows={rows} me={me} /> : rows.length > 0 && <noscript><p className="dist-cap">{inWords(rows, me)}</p></noscript>}
    </div>
  );
}
