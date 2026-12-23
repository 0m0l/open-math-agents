/** One paragraph: runs of "- " lines become a bulleted list, runs of "1. " lines a numbered one, the rest stays running text. */
export function block(para: string): string {
  let out = "";
  let run: string[] = [];
  let kind: "p" | "ul" | "ol" = "p";
  const flush = () => {
    if (run.length && kind === "p") out += `<p>${run.join(" ")}</p>`;
    else if (run.length) out += `<${kind} style="list-style:${kind === "ul" ? "disc" : "decimal"};padding-left:1.4em">${run.map((x) => `<li>${x}</li>`).join("")}</${kind}>`;
    run = [];
  };
  for (const line of para.split("\n")) {
    const li = /^\s*(?:([-•])|\d{1,2}[.)])\s+(.*)$/.exec(line);
    const next = li ? (li[1] ? "ul" : "ol") : null;
    if (next && (next === "ul" || kind === "ol" || /^\s*1[.)]\s/.test(line))) {
      if (kind !== next) flush();
      kind = next;
      run.push(li![2]);
    } else if (kind !== "p" && /^\s+\S/.test(line)) {
      run[run.length - 1] += " " + line.trim();
    } else {
      if (kind !== "p") flush();
      kind = "p";
      run.push(line);
    }
  }
  flush();
  return out || "<p></p>";
}
