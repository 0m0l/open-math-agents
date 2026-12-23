import { notFound } from "next/navigation";
import { CS_ENABLED } from "@/lib/flags";
import { PHYSICS_SECTION_CSS } from "@/lib/physics-style";
import { CS_SECTION_CSS } from "@/lib/cs-style";

/** The computer-science section exists only when NEXT_PUBLIC_CS=1 at build time; otherwise every /cs page is a 404. */
export default function CsLayout({ children }: { children: React.ReactNode }) {
  if (!CS_ENABLED) notFound();
  return <><style dangerouslySetInnerHTML={{ __html: PHYSICS_SECTION_CSS + CS_SECTION_CSS }} />{children}</>;
}
