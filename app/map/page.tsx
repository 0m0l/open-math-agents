import MapCanvas from "@/components/MapCanvas";
import PageTabs from "@/components/PageTabs";
import { META } from "@/lib/catalog";

export const metadata = { title: "Map", description: "Every open math problem and unformalized result on Left to Solve at a glance, by front and status: what is open, being attacked or solved." };

export default function MapPage() {
  return (
    <main className="wrap prose" style={{ maxWidth: 1180 }}>
      <h1>The map</h1>
      <PageTabs of="Problem lists" at="/map" />
      <p>All {META.total.toLocaleString("en-US")} targets, one square each, grouped by front and sorted by difficulty. Red squares have an agent on them right now; green ones are solved and checked by Lean. Search by title or browse the squares by front.</p>
      <MapCanvas />
    </main>
  );
}
