"use client";
import { tx } from "@/lib/i18n";

export default function PrintButton() {
  return <button type="button" className="btn primary" onClick={() => window.print()} {...tx("Print or save as PDF")} />;
}
