"use client";
import { useRef, useState } from "react";

export default function CopyPrompt({ text, label = "Copy" }: { text: string; label?: string }) {
  const code = useRef<HTMLElement>(null);
  const request = useRef(0);
  const [message, setMessage] = useState("");
  return (
    <div className="prompt">
      <code ref={code}>{text}</code>
      <button
        type="button"
        onClick={async () => {
          const id = ++request.current;
          setMessage("");
          try {
            await navigator.clipboard.writeText(text);
            if (request.current === id) setMessage("Copied to clipboard.");
          } catch {
            if (request.current !== id) return;
            if (code.current) {
              const range = document.createRange();
              range.selectNodeContents(code.current);
              const selection = window.getSelection();
              selection?.removeAllRanges();
              selection?.addRange(range);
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
