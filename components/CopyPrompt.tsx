"use client";
import { useRef, useState } from "react";

// All prompts share one browser selection. Only the latest attempt may change it.
let latestCopy = 0;

export default function CopyPrompt({ text, label = "Copy" }: { text: string; label?: string }) {
  const code = useRef<HTMLElement>(null);
  const [message, setMessage] = useState("");
  return (
    <div className="prompt">
      <code ref={code}>{text}</code>
      <button
        type="button"
        onClick={async () => {
          const id = ++latestCopy;
          setMessage("");
          try {
            await navigator.clipboard.writeText(text);
            if (latestCopy === id) setMessage("Copied to clipboard.");
          } catch {
            if (latestCopy !== id) return;
            if (code.current) {
              // Profiles normally show only the Copy link button.
              code.current.style.display = "block";
              window.getSelection()?.selectAllChildren(code.current);
            }
            setMessage("Automatic copy is unavailable. Use your device’s Copy command on the prompt text.");
          }
        }}
      >
        {label}
      </button>
      <span className="copy-feedback" role="status">{message}</span>
    </div>
  );
}
