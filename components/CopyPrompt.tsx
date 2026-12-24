"use client";
import { useEffect, useRef, useState } from "react";
import { N, tx } from "@/lib/i18n";
import { preloadMono } from "@/lib/monofont";

// All prompts share one browser selection. Only the latest attempt may change it.
let latestCopy = 0;

// The button itself confirms a copy ("✓ Copied" for 2 s, same width, no layout shift); screen readers hear the
// status line. Only the fallback (no clipboard access) shows a visible line under the prompt.
export default function CopyPrompt({ text, label = N("Copy") }: { text: string; label?: string }) {
  preloadMono();
  const code = useRef<HTMLElement>(null);
  const timer = useRef<ReturnType<typeof setTimeout> | null>(null);
  const [state, setState] = useState<"idle" | "copied" | "manual">("idle");
  useEffect(() => () => { if (timer.current) clearTimeout(timer.current); }, []);
  const copied = state === "copied";
  return (
    <div className="prompt">
      <code ref={code}>{text}</code>
      <button
        type="button"
        className={copied ? "is-copied" : undefined}
        onClick={async () => {
          const id = ++latestCopy;
          if (timer.current) clearTimeout(timer.current);
          setState("idle");
          try {
            await navigator.clipboard.writeText(text);
            if (latestCopy !== id) return;
            setState("copied");
            timer.current = setTimeout(() => setState((s) => (s === "copied" ? "idle" : s)), 2000);
          } catch {
            if (latestCopy !== id) return;
            if (code.current) {
              // Profiles normally show only the Copy link button.
              code.current.style.display = "block";
              window.getSelection()?.selectAllChildren(code.current);
            }
            setState("manual");
          }
        }}
      >
        <span className="copy-label" aria-hidden={copied} {...tx(label)} />
        <span className="copy-done" aria-hidden={!copied}>
          <svg viewBox="0 0 16 16" width="14" height="14" aria-hidden="true" focusable="false">
            <path d="M3 8.5l3.2 3.2L13 5" fill="none" stroke="currentColor" strokeWidth="2.2" strokeLinecap="round" strokeLinejoin="round" />
          </svg>
          <span {...tx("Copied")} />
        </span>
      </button>
      <span className={state === "manual" ? "copy-feedback" : "copy-feedback sr-only"} role="status"
        {...(state === "copied" ? tx("Copied to clipboard.") : state === "manual" ? tx("Automatic copy is unavailable. Use your device’s Copy command on the prompt text.") : { children: "" })} />
    </div>
  );
}
