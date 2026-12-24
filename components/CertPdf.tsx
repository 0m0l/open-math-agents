"use client";
import { useCallback, useEffect, useRef, useState } from "react";
import { tx } from "@/lib/i18n";
import type { CertSheet } from "@/lib/certsheet-core";

/** The PDF of a certificate, made in the browser from what the page already holds: no request to the site but static
 * files (the writer and its fonts), and only on the click, or on arrival from a "Certificate (PDF)" link (#pdf). */
export default function CertPdf({ sheet }: { sheet: CertSheet }) {
  const [state, setState] = useState<"idle" | "busy" | "done" | "error">("idle");
  const busy = useRef(false);
  const make = useCallback(async () => {
    if (busy.current) return;
    busy.current = true;
    setState("busy");
    try {
      const { makeCertificate } = await import("@/lib/certmake");
      const url = URL.createObjectURL(await makeCertificate(sheet, document.querySelector(".cert-title")));
      const a = document.createElement("a");
      a.href = url;
      a.download = `left-to-solve-${sheet.id.replace(/[^A-Za-z0-9._-]/g, "_").slice(0, 80)}-${sheet.handle}.pdf`;
      a.click();
      setTimeout(() => URL.revokeObjectURL(url), 60_000);
      setState("done");
    } catch (e) {
      console.error(e);
      setState("error");
    }
    busy.current = false;
  }, [sheet]);
  useEffect(() => {
    if (location.hash !== "#pdf") return;
    history.replaceState(history.state, "", location.pathname + location.search); // (a reload does not download again)
    void make();
  }, [make]);
  return (
    <>
      <button type="button" className="btn primary" onClick={make} disabled={state === "busy"} {...tx(state === "busy" ? "Making the PDF…" : "Download the PDF")} />
      <span className="cert-pdf-note" role="status">
        {state === "done" ? <span {...tx("The PDF is in your downloads.")} /> : state === "error" ? <span {...tx("The PDF could not be made. Reload the page and try again, or print this page.")} /> : ""}
      </span>
    </>
  );
}
