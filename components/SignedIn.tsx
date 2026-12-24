"use client";
import { useEffect } from "react";
import { hintCookie } from "@/lib/loginhint";

/** On the pages that know who is there (/account, /account/work, /login): tells this browser whether it is logged in, for the header of every other
 * page (components/Nav.tsx). It says yes or nothing: no name, no id, and no page of the site believes it. */
export default function SignedIn({ on }: { on: boolean }) {
  useEffect(() => {
    document.cookie = hintCookie(on);
    document.documentElement.toggleAttribute("data-in", on);
  }, [on]);
  return null;
}
