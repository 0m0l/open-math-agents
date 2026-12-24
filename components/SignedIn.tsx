"use client";
import { useEffect } from "react";
import { bringLang } from "@/components/LangSync";
import { goBack } from "@/lib/backto";
import { hintCookie } from "@/lib/loginhint";

/** On the pages that know who is there (/account, /account/work, /login): tells this browser whether it is logged in, for the header of every other
 * page (components/Nav.tsx). It says yes or nothing: no name, no id, and no page of the site believes it. */
export default function SignedIn({ on }: { on: boolean }) {
  useEffect(() => {
    document.cookie = hintCookie(on);
    document.documentElement.toggleAttribute("data-in", on);
    if (on) goBack(bringLang); // (to the page where "Follow" asked for a login)
  }, [on]);
  // At the first arrival after logging in the header has no hint yet: said here too, before the page is drawn, or it would show "Log in" until the scripts run.
  return on ? <script dangerouslySetInnerHTML={{ __html: 'document.documentElement.setAttribute("data-in","")' }} /> : null;
}
