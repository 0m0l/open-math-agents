"use client";
import { useEffect, useRef, useState } from "react";
import { ta, tx } from "@/lib/i18n";
import { cssColor, onThemeChange } from "@/lib/theme";

type Row = [string, string, number, number, number];

/** Every problem as a tiny grey square; the ones this person touched in black (white in dark mode), the ones they solved in green. */
export default function Footprint({ touched, solved }: { touched: string[]; solved: string[] }) {
  const ref = useRef<HTMLCanvasElement>(null);
  const wrap = useRef<HTMLDivElement>(null);
  const [open, setOpen] = useState(false);
  const [rows, setRows] = useState<Row[] | null>(null);
  useEffect(() => {
    if (!open || rows) return;
    const controller = new AbortController();
    fetch("/map-data.json", { signal: controller.signal })
      .then(r => r.json()).then(d => setRows(Array.isArray(d.rows) ? d.rows : []))
      .catch(() => { if (!controller.signal.aborted) setRows([]); });
    return () => controller.abort();
  }, [open, rows]);
  useEffect(() => {
    const c = ref.current, w = wrap.current;
    if (!open || !c || !w || !rows?.length) return;
    const T = new Set(touched), S = new Set(solved);
    const draw = () => {
      const cell = 3, width = Math.max(cell, w.clientWidth - 24);
      const per = Math.floor(width / cell), height = Math.ceil(rows.length / per) * cell;
      const dpr = window.devicePixelRatio || 1;
      c.width = width * dpr; c.height = height * dpr; c.style.width = width + "px"; c.style.height = height + "px";
      const ctx = c.getContext("2d")!;
      ctx.scale(dpr, dpr);
      const ink = cssColor("--text"), ok = cssColor("--map-solved");
      ctx.fillStyle = cssColor("--map-dot");
      rows.forEach((r, i) => ctx.fillRect((i % per) * cell, Math.floor(i / per) * cell, cell - 1, cell - 1));
      rows.forEach((r, i) => {
        if (!T.has(r[0]) && !S.has(r[0])) return;
        const x = (i % per) * cell, y = Math.floor(i / per) * cell;
        ctx.fillStyle = S.has(r[0]) ? ok : ink;
        ctx.beginPath(); ctx.arc(x + 1, y + 1, 4, 0, Math.PI * 2); ctx.fill();
      });
    };
    draw();
    const ro = new ResizeObserver(draw);
    ro.observe(w);
    const stop = onThemeChange(draw);
    return () => { ro.disconnect(); stop(); };
  }, [open, rows, touched, solved]);
  return (
    <details onToggle={e => setOpen(e.currentTarget.open)}>
      <summary {...tx("Show map and legend")} />
      <p className="sub"><span className="light-only" {...tx("Grey marks catalogue problems, black marks recent activity and green marks verified proofs.")} /><span className="dark-only" {...tx("Grey marks catalogue problems, white marks recent activity and green marks verified proofs.")} /></p>
      <div ref={wrap} className="footprint">
        {rows?.length === 0 && <p {...tx("Map data unavailable.")} />}
        {!rows && <p style={{ color: "var(--faint)", margin: 0 }} {...tx("Loading the map…")} />}
        <canvas ref={ref} style={{ display: "block", maxWidth: "100%" }} {...ta("aria-label", "Every problem on the site; this person's are marked")} />
      </div>
    </details>
  );
}
