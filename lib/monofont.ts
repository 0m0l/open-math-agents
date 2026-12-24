import { preload } from "react-dom";
import monoLatin from "@/app/fonts/jetbrains-mono-latin.woff2?url";

/** For the pages that open on code (the command to copy, a Lean statement): asks for the code font at once, not after the styles and the
 * layout. The other pages have none on their first screen, and load it only if they show some (31 KB). */
export const preloadMono = () => preload(monoLatin, { as: "font", type: "font/woff2", crossOrigin: "" });
