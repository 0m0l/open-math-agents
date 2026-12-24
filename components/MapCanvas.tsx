"use client";

import { useEffect, useMemo, useRef, useState, type MouseEvent } from "react";
import Link from "@/components/Link";
import Title from "@/components/Title";
import { plainTitle } from "@/lib/texplain";
import { cssColor, onThemeChange } from "@/lib/theme";
import { N, ta, tas, texts, tx } from "@/lib/i18n";

type LayoutRow = [string, string, number, number, number];
type Row = [...LayoutRow, number, boolean];
type PlotPoint = { x: number; y: number; row: Row };
type Layout = { sources: string[]; rows: LayoutRow[] };
type Overlay = { live: Record<string, number>; solved: string[] };

const KINDS = ["open", "known", "warmup", "unformalized"] as const;
const FILTERS = [
  ["all", N("Everything")],
  ["open", N("Open")],
  ["unformalized", N("Not yet in Lean")],
  ["known", N("Known, needs proof")],
  ["warmup", N("Warm-up")],
] as const;
// Names of app/globals.css, which has a light and a dark value for each: a canvas needs the value (cssColor).
const COLORS = { open: "--map-open", known: "--map-known", warmup: "--map-warmup", unformalized: "--map-unformalized", solved: "--map-solved", live: "--live" };
const LEGEND = [
  [N("Open problem"), COLORS.open], [N("Open, not yet in Lean"), COLORS.unformalized],
  [N("Known, no formal proof"), COLORS.known], [N("Warm-up"), COLORS.warmup],
  [N("Agent at work"), COLORS.live], [N("Checked in Lean"), COLORS.solved],
] as const;
const LIST_PAGE = 25;
const MAP_PAGE = 500;

function status(row: Row) {
  const kind = KINDS[row[3]];
  if (row[6]) return kind === "known" ? N("Formalized in Lean") : kind === "warmup" ? N("Warm-up done") : N("Proof checked in Lean");
  return FILTERS.find(([key]) => key === kind)![1];
}

function description(row: Row, front?: string) {
  return tx(front === undefined ? row[5] ? "{word} · {live} live · Difficulty {level}/100" : "{word} · Difficulty {level}/100"
    : row[5] ? "{front} · {word} · {live} live · Difficulty {level}/100" : "{front} · {word} · Difficulty {level}/100", { word: status(row), level: row[4], ...(row[5] ? { live: String(row[5]) } : {}), ...(front === undefined ? {} : { front }) });
}

function Chart({ rows, sources, compact }: { rows: Row[]; sources: string[]; compact: boolean }) {
  const ref = useRef<HTMLCanvasElement>(null);
  const wrap = useRef<HTMLDivElement>(null);
  const layout = useRef<PlotPoint[]>([]);
  const [hover, setHover] = useState<PlotPoint | null>(null);
  const [selected, setSelected] = useState<Row | null>(null);
  const cell = compact ? 13 : 9;
  const gap = 2;

  useEffect(() => {
    const canvas = ref.current, container = wrap.current;
    if (!canvas || !container) return;
    const groups = new Map<number, Row[]>();
    for (const row of rows) {
      const group = groups.get(row[2]) ?? [];
      if (!groups.has(row[2])) groups.set(row[2], group);
      group.push(row);
    }
    const orderedGroups = [...groups].sort((a, b) => b[1].length - a[1].length);
    const draw = () => {
      const width = container.clientWidth;
      const pitch = cell + gap;
      const labelHeight = 22;
      const perRow = Math.max(1, Math.floor(width / pitch));
      const groupHeight = (count: number) => labelHeight + Math.ceil(count / perRow) * pitch + 10;
      const height = orderedGroups.reduce((sum, [, group]) => sum + groupHeight(group.length), 0);
      const dpr = window.devicePixelRatio || 1;
      canvas.width = width * dpr;
      canvas.height = height * dpr;
      canvas.style.width = width + "px";
      canvas.style.height = height + "px";
      const context = canvas.getContext("2d");
      if (!context) return;
      context.scale(dpr, dpr);
      context.font = "600 12px Inter, system-ui, sans-serif";
      const ink = cssColor("--muted"), fill = new Map(Object.values(COLORS).map((name) => [name, cssColor(name)]));
      const points: PlotPoint[] = [];
      let y = 0;
      for (const [source, group] of orderedGroups) {
        context.fillStyle = ink;
        context.fillText(sources[source], 0, y + 14, width);
        group.forEach((row, i) => {
          const x = (i % perRow) * pitch, top = y + labelHeight + Math.floor(i / perRow) * pitch;
          context.fillStyle = fill.get(row[6] ? COLORS.solved : row[5] ? COLORS.live : COLORS[KINDS[row[3]]])!;
          context.globalAlpha = row[6] || row[5] ? 1 : 0.35 + 0.65 * (row[4] / 100);
          context.fillRect(x, top, cell, cell);
          points.push({ x, y: top, row });
        });
        context.globalAlpha = 1;
        y += groupHeight(group.length);
      }
      layout.current = points;
    };
    draw();
    const observer = new ResizeObserver(draw);
    observer.observe(container);
    const stop = onThemeChange(draw);
    return () => { observer.disconnect(); stop(); };
  }, [rows, sources, cell]);

  const at = (event: MouseEvent<HTMLCanvasElement>) => {
    const rect = event.currentTarget.getBoundingClientRect();
    const x = event.clientX - rect.left, y = event.clientY - rect.top;
    const hit = compact ? cell + gap : cell;
    return layout.current.find((point) => x >= point.x && x < point.x + hit && y >= point.y && y < point.y + hit);
  };

  const harder = texts(["squares are harder"]);
  return (
    <>
      <div className="map-legend">
        {LEGEND.map(([label, color]) => <span key={label} {...texts([label]).mark}><i style={{ background: `var(${color})` }} />{label}</span>)}
        <span {...harder.mark}><span className="light-only" {...tx("Darker⟨squares⟩")} /><span className="dark-only" {...tx("Brighter⟨squares⟩")} />{` ${harder.text[0]}`}</span>
      </div>
      <div ref={wrap} className="map-chart">
        <canvas className="mapcv" ref={ref} {...ta("aria-label", "Problem squares by front. Switch to List to browse with a keyboard.")}
          onMouseMove={(event) => { if (!compact) setHover(at(event) ?? null); }}
          onMouseLeave={() => setHover(null)}
          onClick={(event) => {
            const point = at(event);
            if (!point) return;
            if (compact || window.matchMedia("(pointer: coarse)").matches) setSelected(point.row);
            else window.location.href = `/p/${encodeURIComponent(point.row[0])}`;
          }} style={{ cursor: hover ? "pointer" : undefined }} />
        {hover && (
          <div className="map-hover" style={{ left: Math.max(0, Math.min(hover.x + 14, (wrap.current?.clientWidth ?? 600) - 260)), top: hover.y + 14 }}>
            <b>{plainTitle(hover.row[1])}</b>
            <div {...description(hover.row)} />
          </div>
        )}
        {selected && (
          <div className="map-selection">
            <div role="status"><b>{plainTitle(selected[1])}</b><div {...description(selected)} /></div>
            <Link className="btn primary" href={`/p/${encodeURIComponent(selected[0])}`} {...tx("Open problem⟨go to its page⟩")} />
            <button type="button" className="btn" onClick={() => setSelected(null)} {...tx("Close")} />
          </div>
        )}
      </div>
    </>
  );
}

export default function MapCanvas() {
  const [data, setData] = useState<{ sources: string[]; rows: Row[] } | null>(null);
  const [failed, setFailed] = useState(false);
  const [compact, setCompact] = useState<boolean | null>(null);
  const [view, setView] = useState<"list" | "map" | null>(null);
  const [filter, setFilter] = useState<(typeof FILTERS)[number][0]>("all");
  const [source, setSource] = useState("");
  const [query, setQuery] = useState("");
  const [mapPage, setMapPage] = useState(0);
  const [listLimit, setListLimit] = useState(LIST_PAGE);

  useEffect(() => {
    const media = window.matchMedia("(max-width: 640px), (pointer: coarse)");
    const update = () => setCompact(media.matches);
    update();
    media.addEventListener("change", update);
    return () => media.removeEventListener("change", update);
  }, []);

  useEffect(() => {
    const ctl = new AbortController();
    const read = (path: string) => fetch(path, { signal: ctl.signal }).then((response) => {
      if (!response.ok) throw new Error("Could not load map data");
      return response.json();
    });
    Promise.all([read("/map-data.json") as Promise<Layout>, (read("/api/map") as Promise<Overlay>).catch(() => ({ live: {} as Overlay["live"], solved: [] }))])
      .then(([layout, overlay]) => {
        const solved = new Set(overlay.solved);
        setData({
          sources: layout.sources,
          rows: layout.rows.map<Row>((row) => [...row, overlay.live[row[0]] ?? 0, solved.has(row[0])]).sort((a, b) => b[4] - a[4]),
        });
      })
      .catch(() => { if (!ctl.signal.aborted) setFailed(true); });
    return () => ctl.abort();
  }, []);

  const activeView = view ?? (compact === null ? null : compact ? "list" : "map");
  const filtered = useMemo(() => data?.rows.filter((row) => (
    (source === "" || row[2] === Number(source)) && (filter === "all" || KINDS[row[3]] === filter)
  )) ?? [], [data, source, filter]);
  const matches = useMemo(() => {
    const text = query.trim().toLowerCase();
    return text ? filtered.filter(([id, title]) => title.toLowerCase().includes(text) || id.toLowerCase().includes(text)) : filtered;
  }, [filtered, query]);
  const chartRows = useMemo(() => compact ? filtered.slice(mapPage * MAP_PAGE, (mapPage + 1) * MAP_PAGE) : filtered, [compact, filtered, mapPage]);

  function resetPages() {
    setMapPage(0);
    setListLimit(LIST_PAGE);
  }

  return (
    <div className="problem-map">
      <div className="tabs" role="group" {...ta("aria-label", "Map view")}>
        <button className="tab" type="button" onClick={() => setView("list")} aria-pressed={activeView === "list"} {...tx("List")} />
        <button className="tab" type="button" onClick={() => setView("map")} aria-pressed={activeView === "map"} {...tx("Map")} />
      </div>
      <div className="map-controls">
        {activeView === "list" && <input type="search" className="input" {...tas({ "aria-label": N("Search the map"), placeholder: N("Search by title or problem ID") })} value={query} onChange={(e) => {
          setQuery(e.target.value);
          setListLimit(LIST_PAGE);
        }} />}
        <select className="select" {...ta("aria-label", "Front")} value={source} onChange={(e) => {
          setSource(e.target.value);
          resetPages();
        }}>
          <option value="" {...tx("All fronts")} />
          {data?.sources.map((name, index) => <option key={name} value={index}>{name}</option>)}
        </select>
      </div>
      <div className="tabs" role="group" {...ta("aria-label", "Problem type")}>
        {FILTERS.map(([key, label]) => (
          <button key={key} className="tab" type="button" aria-pressed={filter === key} onClick={() => {
            setFilter(key);
            resetPages();
          }} {...tx(label)} />
        ))}
      </div>
      {!data && <p className="callout" role="status" {...tx(failed ? "The map could not load. Try refreshing the page." : "Loading the map…")} />}
      {data && activeView === "list" && (
        <>
          <p className="count" role="status" {...tx("{n} problems", { n: matches.length })} />
          {matches.length === 0 && <p className="callout" {...tx("No problems match. Try another title, ID, or filter.")} />}
          <ul className="map-results">
            {matches.slice(0, listLimit).map((row) => (
              <li key={row[0]}>
                <Link href={`/p/${encodeURIComponent(row[0])}`}>
                  <strong><Title id={row[0]} title={plainTitle(row[1])} /></strong>
                  <span {...description(row, data.sources[row[2]])} />
                </Link>
              </li>
            ))}
          </ul>
          {matches.length > listLimit && (
            <button className="btn" type="button" onClick={() => setListLimit(listLimit + LIST_PAGE)} {...tx("Show {n} more problems", { n: Math.min(LIST_PAGE, matches.length - listLimit) })} />
          )}
        </>
      )}
      {data && activeView === "map" && (
        <>
          {compact && filtered.length > MAP_PAGE && (
            <div className="list-pagination" role="group" {...ta("aria-label", "Map pages")}>
              <button className="btn" type="button" disabled={mapPage === 0} onClick={() => setMapPage(mapPage - 1)} {...tx("Previous")} />
              <span {...tx("{from}–{to} of {n}", { from: String(mapPage * MAP_PAGE + 1), to: String(Math.min((mapPage + 1) * MAP_PAGE, filtered.length)), n: filtered.length })} />
              <button className="btn" type="button" disabled={(mapPage + 1) * MAP_PAGE >= filtered.length} onClick={() => setMapPage(mapPage + 1)} {...tx("Next")} />
            </div>
          )}
          {compact && <p className="sub" {...tx("Choose a front to narrow the map. Tap a square to preview a problem.")} />}
          {chartRows.length ? <Chart key={`${source}:${filter}:${mapPage}:${compact}`} rows={chartRows} sources={data.sources} compact={Boolean(compact)} />
            : <p className="callout" {...tx("No problems match this front and type.")} />}
        </>
      )}
    </div>
  );
}
