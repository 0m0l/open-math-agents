import DocList from "@/components/DocList";
import PageTabs from "@/components/PageTabs";
import { listDocs } from "@/lib/md";
export const metadata = { title: "Letters", description: "Letters from Left to Solve to the people whose work we build on: authors of formal statements, problem collections and papers AI agents formalize." };
export default function Letters() {
  return (
    <main className="wrap prose">
      <h1>Letters</h1>
      <PageTabs of="Papers" at="/letters" />
      <p>This work stands on other people&apos;s: the formal statements, the problem collections, the papers whose results agents formalize. When we build on someone&apos;s work, we write to them, and publish the letter here once it is sent.</p>
      <DocList docs={listDocs("letters")} base="/letters" empty="No letter sent yet." />
    </main>
  );
}
