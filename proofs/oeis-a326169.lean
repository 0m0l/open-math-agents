import OMAStatements.S_oeis_a326169
import Mathlib.Data.Fin.VecNotation


namespace A326169

open OMA.S_oeis_a326169

theorem mem_step_of_mem {s : Colony} {a : Ant} (ha : a ∈ s.ants) :
    advance s.black a ∈ (step s).ants := by
  have he : advanceFrom (Std.TreeSet.ofList s.black).contains a = advance s.black a := by
    simp [advance, advanceFrom, Std.TreeSet.contains_ofList]
  rw [← he]
  unfold step
  exact List.mem_append_left _ (List.mem_map_of_mem ha)

theorem flip_at_occupied {s : Colony} {a : Ant} (ha : a ∈ s.ants) :
    (step s).black.contains a.cell = !s.black.contains a.cell := by
  have ho : ∃ b ∈ s.ants, b.cell = a.cell := ⟨a, ha, rfl⟩
  change (flipOccupied s.black s.ants).contains a.cell = !s.black.contains a.cell
  by_cases hc : a.cell ∈ s.black <;>
    simp [flipOccupied, Std.TreeSet.mem_toList, Std.TreeSet.contains_ofList, ho, hc]

theorem mating_monotone {a b : List Ant} (h : ∀ x ∈ a, x ∈ b)
    (hm : hasMating ⟨a, [], []⟩ = true) :
    hasMating ⟨b, [], []⟩ = true := by
  simp only [hasMating, List.any_eq_true, Bool.and_eq_true] at hm ⊢
  obtain ⟨x, hx, hs, y, hy, ht, he⟩ := hm
  exact ⟨x, h x hx, hs, y, h y hy, ht, he⟩

/-- The tracked ants are present, and every cell they occupy has its predicted color. -/
def Tracks (ants : List Ant) (black : List Cell) (s : Colony) : Prop :=
  (∀ a ∈ ants, a ∈ s.ants) ∧
    ∀ a ∈ ants, s.black.contains a.cell = black.contains a.cell

/-- Occupancy in every phase means that outside ants cannot affect the
movement or colors of the tracked ants. -/
theorem tracks_step {ants next : List Ant} {black nextBlack : List Cell} {s : Colony}
    (h : Tracks ants black s)
    (hm : ants.map (advance black) = next)
    (ho : ∀ a ∈ next, ∃ b ∈ ants, b.cell = a.cell)
    (hc : ∀ a ∈ next, nextBlack.contains a.cell = !black.contains a.cell) :
    Tracks next nextBlack (step s) := by
  constructor
  · intro a ha
    rw [← hm] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have he : advance s.black b = advance black b := by
      simp only [advance, advanceFrom, h.2 b hb]
    exact he ▸ mem_step_of_mem (h.1 b hb)
  · intro a ha
    obtain ⟨b, hb, he⟩ := ho a ha
    rw [← he, flip_at_occupied (h.1 b hb), h.2 b hb, he, hc a ha]

/-- A finite cycle of tracked ants guarantees mating forever after it is entered. -/
theorem mating_after_cycle {period : ℕ} [NeZero period]
    (phase : Fin period → List Ant) (colors : Fin period → List Cell)
    (hm : ∀ i, (phase i).map (advance (colors i)) = phase (i + 1))
    (ho : ∀ i, ∀ a ∈ phase (i + 1), ∃ b ∈ phase i, b.cell = a.cell)
    (hc : ∀ i, ∀ a ∈ phase (i + 1), (colors (i + 1)).contains a.cell = !(colors i).contains a.cell)
    (hp : ∀ i, hasMating ⟨phase i, [], []⟩ = true)
    {start : ℕ} (hstart : Tracks (phase 0) (colors 0) (colony start)) :
    ∀ t, start ≤ t → matesAt t := by
  have invariant (t : ℕ) : ∃ i, Tracks (phase i) (colors i) (colony (start + t)) := by
    induction t with
    | zero => exact ⟨0, by simpa only [Nat.add_zero] using hstart⟩
    | succ t ih =>
      obtain ⟨i, hi⟩ := ih
      exact ⟨i + 1, tracks_step hi (hm i) (ho i) (hc i)⟩
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = start + k := ⟨t - start, by omega⟩
  obtain ⟨i, hi⟩ := invariant k
  exact mating_monotone hi.1 (hp i)


end A326169


namespace A326169

open OMA.S_oeis_a326169

private def phase : Fin 8 → List Ant := ![
  [⟨(-7, 2), 3, true⟩, ⟨(-7, 3), 3, false⟩, ⟨(-6, 2), 1, false⟩, ⟨(-6, 3), 1, true⟩,
   ⟨(-5, 4), 3, true⟩, ⟨(-5, 5), 3, false⟩, ⟨(-4, 4), 1, false⟩, ⟨(-4, 5), 1, true⟩,
   ⟨(-3, 0), 2, false⟩, ⟨(-3, 1), 0, true⟩, ⟨(-2, 0), 2, true⟩, ⟨(-2, 1), 0, false⟩,
   ⟨(-2, 1), 2, true⟩, ⟨(-2, 2), 0, true⟩, ⟨(-1, 0), 2, true⟩, ⟨(-1, 1), 0, false⟩,
   ⟨(-1, 1), 2, true⟩, ⟨(-1, 2), 0, false⟩, ⟨(-1, 8), 2, true⟩, ⟨(-1, 9), 0, true⟩,
   ⟨(0, 0), 2, false⟩, ⟨(0, 1), 0, false⟩, ⟨(0, 8), 2, true⟩, ⟨(0, 9), 0, true⟩,
   ⟨(0, 11), 2, false⟩, ⟨(0, 12), 0, false⟩, ⟨(1, 11), 2, true⟩, ⟨(1, 12), 0, true⟩,
   ⟨(2, 4), 3, false⟩, ⟨(2, 5), 2, false⟩, ⟨(2, 5), 3, false⟩, ⟨(2, 6), 0, true⟩,
   ⟨(3, 4), 1, false⟩, ⟨(3, 5), 1, true⟩, ⟨(3, 5), 2, true⟩, ⟨(3, 6), 0, false⟩,
   ⟨(6, 3), 3, true⟩, ⟨(6, 4), 3, false⟩, ⟨(7, 3), 1, false⟩, ⟨(7, 4), 1, true⟩],
  [⟨(-7, 3), 0, true⟩, ⟨(-7, 2), 2, false⟩, ⟨(-6, 3), 0, false⟩, ⟨(-6, 2), 2, true⟩,
   ⟨(-5, 5), 0, true⟩, ⟨(-5, 4), 2, false⟩, ⟨(-4, 5), 0, false⟩, ⟨(-4, 4), 2, true⟩,
   ⟨(-2, 0), 1, false⟩, ⟨(-2, 1), 1, true⟩, ⟨(-3, 0), 3, true⟩, ⟨(-1, 1), 1, false⟩,
   ⟨(-3, 1), 3, true⟩, ⟨(-1, 2), 1, true⟩, ⟨(0, 0), 1, true⟩, ⟨(0, 1), 1, false⟩,
   ⟨(-2, 1), 3, true⟩, ⟨(-2, 2), 3, false⟩, ⟨(0, 8), 1, true⟩, ⟨(0, 9), 1, true⟩,
   ⟨(-1, 0), 3, false⟩, ⟨(-1, 1), 3, false⟩, ⟨(-1, 8), 3, true⟩, ⟨(-1, 9), 3, true⟩,
   ⟨(1, 11), 1, false⟩, ⟨(1, 12), 1, false⟩, ⟨(0, 11), 3, true⟩, ⟨(0, 12), 3, true⟩,
   ⟨(2, 5), 0, false⟩, ⟨(3, 5), 1, false⟩, ⟨(2, 4), 2, false⟩, ⟨(3, 6), 1, true⟩,
   ⟨(3, 5), 0, false⟩, ⟨(3, 4), 2, true⟩, ⟨(2, 5), 3, true⟩, ⟨(2, 6), 3, false⟩,
   ⟨(6, 4), 0, true⟩, ⟨(6, 3), 2, false⟩, ⟨(7, 4), 0, false⟩, ⟨(7, 3), 2, true⟩],
  [⟨(-6, 3), 1, true⟩, ⟨(-6, 2), 1, false⟩, ⟨(-7, 3), 3, false⟩, ⟨(-7, 2), 3, true⟩,
   ⟨(-4, 5), 1, true⟩, ⟨(-4, 4), 1, false⟩, ⟨(-5, 5), 3, false⟩, ⟨(-5, 4), 3, true⟩,
   ⟨(-2, 1), 0, false⟩, ⟨(-2, 2), 0, true⟩, ⟨(-3, 1), 0, true⟩, ⟨(-1, 2), 0, false⟩,
   ⟨(-3, 0), 2, true⟩, ⟨(-1, 1), 2, true⟩, ⟨(0, 1), 0, true⟩, ⟨(0, 0), 2, false⟩,
   ⟨(-2, 0), 2, true⟩, ⟨(-2, 1), 2, false⟩, ⟨(0, 9), 0, true⟩, ⟨(0, 8), 2, true⟩,
   ⟨(-1, 1), 0, false⟩, ⟨(-1, 0), 2, false⟩, ⟨(-1, 9), 0, true⟩, ⟨(-1, 8), 2, true⟩,
   ⟨(1, 12), 0, false⟩, ⟨(1, 11), 2, false⟩, ⟨(0, 12), 0, true⟩, ⟨(0, 11), 2, true⟩,
   ⟨(3, 5), 1, false⟩, ⟨(3, 6), 0, false⟩, ⟨(3, 4), 1, false⟩, ⟨(3, 5), 2, true⟩,
   ⟨(2, 5), 3, false⟩, ⟨(2, 4), 3, true⟩, ⟨(2, 6), 0, true⟩, ⟨(2, 5), 2, false⟩,
   ⟨(7, 4), 1, true⟩, ⟨(7, 3), 1, false⟩, ⟨(6, 4), 3, false⟩, ⟨(6, 3), 3, true⟩],
  [⟨(-6, 2), 2, true⟩, ⟨(-6, 3), 0, false⟩, ⟨(-7, 2), 2, false⟩, ⟨(-7, 3), 0, true⟩,
   ⟨(-4, 4), 2, true⟩, ⟨(-4, 5), 0, false⟩, ⟨(-5, 4), 2, false⟩, ⟨(-5, 5), 0, true⟩,
   ⟨(-1, 1), 1, false⟩, ⟨(-1, 2), 1, true⟩, ⟨(-2, 1), 1, true⟩, ⟨(-2, 2), 3, false⟩,
   ⟨(-2, 0), 1, true⟩, ⟨(-2, 1), 3, true⟩, ⟨(-1, 1), 3, true⟩, ⟨(-1, 0), 3, false⟩,
   ⟨(-3, 0), 3, true⟩, ⟨(-3, 1), 3, false⟩, ⟨(-1, 9), 3, true⟩, ⟨(-1, 8), 3, true⟩,
   ⟨(0, 1), 1, false⟩, ⟨(0, 0), 1, false⟩, ⟨(0, 9), 1, true⟩, ⟨(0, 8), 1, true⟩,
   ⟨(0, 12), 3, false⟩, ⟨(0, 11), 3, false⟩, ⟨(1, 12), 1, true⟩, ⟨(1, 11), 1, true⟩,
   ⟨(3, 4), 2, false⟩, ⟨(2, 6), 3, false⟩, ⟨(3, 5), 0, false⟩, ⟨(2, 5), 3, true⟩,
   ⟨(2, 4), 2, false⟩, ⟨(2, 5), 0, true⟩, ⟨(3, 6), 1, true⟩, ⟨(3, 5), 1, false⟩,
   ⟨(7, 3), 2, true⟩, ⟨(7, 4), 0, false⟩, ⟨(6, 3), 2, false⟩, ⟨(6, 4), 0, true⟩],
  [⟨(-7, 2), 3, true⟩, ⟨(-7, 3), 3, false⟩, ⟨(-6, 2), 1, false⟩, ⟨(-6, 3), 1, true⟩,
   ⟨(-5, 4), 3, true⟩, ⟨(-5, 5), 3, false⟩, ⟨(-4, 4), 1, false⟩, ⟨(-4, 5), 1, true⟩,
   ⟨(-1, 2), 0, false⟩, ⟨(-1, 1), 2, true⟩, ⟨(-2, 2), 0, true⟩, ⟨(-2, 1), 2, false⟩,
   ⟨(-2, 1), 0, true⟩, ⟨(-2, 0), 2, true⟩, ⟨(-1, 0), 2, true⟩, ⟨(-1, 1), 0, false⟩,
   ⟨(-3, 1), 0, true⟩, ⟨(-3, 0), 2, false⟩, ⟨(-1, 8), 2, true⟩, ⟨(-1, 9), 0, true⟩,
   ⟨(0, 0), 2, false⟩, ⟨(0, 1), 0, false⟩, ⟨(0, 8), 2, true⟩, ⟨(0, 9), 0, true⟩,
   ⟨(0, 11), 2, false⟩, ⟨(0, 12), 0, false⟩, ⟨(1, 11), 2, true⟩, ⟨(1, 12), 0, true⟩,
   ⟨(2, 4), 3, false⟩, ⟨(2, 5), 2, false⟩, ⟨(2, 5), 3, false⟩, ⟨(2, 6), 0, true⟩,
   ⟨(3, 4), 1, false⟩, ⟨(3, 5), 1, true⟩, ⟨(3, 5), 2, true⟩, ⟨(3, 6), 0, false⟩,
   ⟨(6, 3), 3, true⟩, ⟨(6, 4), 3, false⟩, ⟨(7, 3), 1, false⟩, ⟨(7, 4), 1, true⟩],
  [⟨(-7, 3), 0, true⟩, ⟨(-7, 2), 2, false⟩, ⟨(-6, 3), 0, false⟩, ⟨(-6, 2), 2, true⟩,
   ⟨(-5, 5), 0, true⟩, ⟨(-5, 4), 2, false⟩, ⟨(-4, 5), 0, false⟩, ⟨(-4, 4), 2, true⟩,
   ⟨(-2, 2), 3, false⟩, ⟨(-2, 1), 3, true⟩, ⟨(-1, 2), 1, true⟩, ⟨(-3, 1), 3, false⟩,
   ⟨(-1, 1), 1, true⟩, ⟨(-3, 0), 3, true⟩, ⟨(0, 0), 1, true⟩, ⟨(0, 1), 1, false⟩,
   ⟨(-2, 1), 1, true⟩, ⟨(-2, 0), 1, false⟩, ⟨(0, 8), 1, true⟩, ⟨(0, 9), 1, true⟩,
   ⟨(-1, 0), 3, false⟩, ⟨(-1, 1), 3, false⟩, ⟨(-1, 8), 3, true⟩, ⟨(-1, 9), 3, true⟩,
   ⟨(1, 11), 1, false⟩, ⟨(1, 12), 1, false⟩, ⟨(0, 11), 3, true⟩, ⟨(0, 12), 3, true⟩,
   ⟨(2, 5), 0, false⟩, ⟨(3, 5), 1, false⟩, ⟨(2, 4), 2, false⟩, ⟨(3, 6), 1, true⟩,
   ⟨(3, 5), 0, false⟩, ⟨(3, 4), 2, true⟩, ⟨(2, 5), 3, true⟩, ⟨(2, 6), 3, false⟩,
   ⟨(6, 4), 0, true⟩, ⟨(6, 3), 2, false⟩, ⟨(7, 4), 0, false⟩, ⟨(7, 3), 2, true⟩],
  [⟨(-6, 3), 1, true⟩, ⟨(-6, 2), 1, false⟩, ⟨(-7, 3), 3, false⟩, ⟨(-7, 2), 3, true⟩,
   ⟨(-4, 5), 1, true⟩, ⟨(-4, 4), 1, false⟩, ⟨(-5, 5), 3, false⟩, ⟨(-5, 4), 3, true⟩,
   ⟨(-2, 1), 2, false⟩, ⟨(-2, 0), 2, true⟩, ⟨(-1, 1), 2, true⟩, ⟨(-3, 0), 2, false⟩,
   ⟨(-1, 2), 0, true⟩, ⟨(-3, 1), 0, true⟩, ⟨(0, 1), 0, true⟩, ⟨(0, 0), 2, false⟩,
   ⟨(-2, 2), 0, true⟩, ⟨(-2, 1), 0, false⟩, ⟨(0, 9), 0, true⟩, ⟨(0, 8), 2, true⟩,
   ⟨(-1, 1), 0, false⟩, ⟨(-1, 0), 2, false⟩, ⟨(-1, 9), 0, true⟩, ⟨(-1, 8), 2, true⟩,
   ⟨(1, 12), 0, false⟩, ⟨(1, 11), 2, false⟩, ⟨(0, 12), 0, true⟩, ⟨(0, 11), 2, true⟩,
   ⟨(3, 5), 1, false⟩, ⟨(3, 6), 0, false⟩, ⟨(3, 4), 1, false⟩, ⟨(3, 5), 2, true⟩,
   ⟨(2, 5), 3, false⟩, ⟨(2, 4), 3, true⟩, ⟨(2, 6), 0, true⟩, ⟨(2, 5), 2, false⟩,
   ⟨(7, 4), 1, true⟩, ⟨(7, 3), 1, false⟩, ⟨(6, 4), 3, false⟩, ⟨(6, 3), 3, true⟩],
  [⟨(-6, 2), 2, true⟩, ⟨(-6, 3), 0, false⟩, ⟨(-7, 2), 2, false⟩, ⟨(-7, 3), 0, true⟩,
   ⟨(-4, 4), 2, true⟩, ⟨(-4, 5), 0, false⟩, ⟨(-5, 4), 2, false⟩, ⟨(-5, 5), 0, true⟩,
   ⟨(-3, 1), 3, false⟩, ⟨(-3, 0), 3, true⟩, ⟨(-2, 1), 3, true⟩, ⟨(-2, 0), 1, false⟩,
   ⟨(-2, 2), 3, true⟩, ⟨(-2, 1), 1, true⟩, ⟨(-1, 1), 3, true⟩, ⟨(-1, 0), 3, false⟩,
   ⟨(-1, 2), 1, true⟩, ⟨(-1, 1), 1, false⟩, ⟨(-1, 9), 3, true⟩, ⟨(-1, 8), 3, true⟩,
   ⟨(0, 1), 1, false⟩, ⟨(0, 0), 1, false⟩, ⟨(0, 9), 1, true⟩, ⟨(0, 8), 1, true⟩,
   ⟨(0, 12), 3, false⟩, ⟨(0, 11), 3, false⟩, ⟨(1, 12), 1, true⟩, ⟨(1, 11), 1, true⟩,
   ⟨(3, 4), 2, false⟩, ⟨(2, 6), 3, false⟩, ⟨(3, 5), 0, false⟩, ⟨(2, 5), 3, true⟩,
   ⟨(2, 4), 2, false⟩, ⟨(2, 5), 0, true⟩, ⟨(3, 6), 1, true⟩, ⟨(3, 5), 1, false⟩,
   ⟨(7, 3), 2, true⟩, ⟨(7, 4), 0, false⟩, ⟨(6, 3), 2, false⟩, ⟨(6, 4), 0, true⟩]]

private def colors (i : Fin 8) : List Cell :=
  if i.val % 2 = 0 then [(-7, 3), (-6, 2), (-5, 5), (-4, 4), (-3, 0), (-1, 0), (-1, 2), (-1, 8), (0, 1), (0, 9), (0, 11), (1, 12), (2, 5), (3, 4), (3, 6), (6, 4), (7, 3)]
  else [(-7, 2), (-6, 3), (-5, 4), (-4, 5), (-3, 1), (-2, 0), (-2, 1), (-2, 2), (-1, 1), (-1, 9), (0, 0), (0, 8), (0, 12), (1, 11), (2, 4), (2, 6), (3, 5), (6, 3), (7, 4)]

private theorem motion_cert : ∀ i : Fin 8, (phase i).map (advance (colors i)) = phase (i + 1) := by
  decide +kernel

private theorem occupancy_cert : ∀ i : Fin 8,
    (phase (i + 1)).all (fun a => (phase i).any (fun b => b.cell == a.cell) &&
      ((colors (i + 1)).contains a.cell == !(colors i).contains a.cell)) = true := by
  decide +kernel

private theorem mating_cert : ∀ i : Fin 8, hasMating ⟨phase i, [], []⟩ = true := by
  decide +kernel

def startsCycle (s : Colony) : Bool :=
  (phase 0).all fun a =>
    (s.ants.any fun b => decide (b = a)) && (s.black.contains a.cell == (colors 0).contains a.cell)

theorem cycle_start_iff (s : Colony) :
    startsCycle s = true ↔ Tracks (phase 0) (colors 0) s := by
  simp only [startsCycle, Tracks, List.all_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h
    exact ⟨fun a ha => by obtain ⟨b, hb, rfl⟩ := (h a ha).1; exact hb,
      fun a ha => (h a ha).2⟩
  · intro h a ha
    exact ⟨⟨a, h.1 a ha, rfl⟩, h.2 a ha⟩

/-- It suffices to check the tracked ants and their colors at iteration 224. -/
theorem mating_from_224 (h : startsCycle (colony 224) = true) :
    ∀ t, 224 ≤ t → matesAt t := by
  apply mating_after_cycle phase colors motion_cert ?_ ?_ mating_cert ((cycle_start_iff _).mp h)
  · intro i a ha
    have hc := (List.all_eq_true.mp (occupancy_cert i)) a ha
    simp only [Bool.and_eq_true] at hc
    simpa [List.any_eq_true] using hc.1
  · intro i a ha
    have hc := (List.all_eq_true.mp (occupancy_cert i)) a ha
    simp only [Bool.and_eq_true] at hc
    exact beq_iff_eq.mp hc.2


end A326169


namespace A326169

open OMA.S_oeis_a326169

private instance (t : ℕ) : Decidable (matesAt t) :=
  inferInstanceAs (Decidable (hasMating (colony t) = true))

def prefixCount : ℕ → Colony → ℕ
  | 0, _ => 0
  | k + 1, s => (if hasMating s then 1 else 0) + prefixCount k (step s)

theorem prefixCount_spec (k start : ℕ) :
    Nat.count matesAt (start + k) =
      Nat.count matesAt start + prefixCount k (colony start) := by
  induction k generalizing start with
  | zero => simp [prefixCount]
  | succ k ih =>
    rw [show start + (k + 1) = (start + 1) + k by omega, ih,
      Nat.count_succ, prefixCount]
    simp only [Nat.add_assoc, colony]; rfl

def allMating : ℕ → Colony → Bool
  | 0, _ => true
  | k + 1, s => hasMating s && allMating k (step s)

theorem allMating_sound (k start : ℕ) (h : allMating k (colony start) = true) :
    ∀ t < k, matesAt (start + t) := by
  induction k generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [allMating, Bool.and_eq_true] at h
    intro t ht
    cases t with
    | zero => simpa only [Nat.add_zero, matesAt] using h.1
    | succ t =>
      rw [show start + (t + 1) = start + 1 + t by omega]
      exact ih (start + 1) h.2 t (by omega)

/-- Twenty-seven events before iteration 156, followed by uninterrupted
mating, give the conjectured offset-one sequence. -/
theorem nth_of_prefix_and_tail
    (hcount : prefixCount 156 initial = 27) (htail : ∀ t, 156 ≤ t → matesAt t) :
    ∀ n, 28 ≤ n → Nat.nth matesAt (n - 1) = n + 128 := by
  have base : Nat.count matesAt 156 = 27 := by
    simpa [colony, hcount] using prefixCount_spec 156 0
  have counts (k : ℕ) : Nat.count matesAt (156 + k) = 27 + k := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      rw [← Nat.add_assoc, Nat.count_succ, if_pos (htail _ (by omega)), ih, Nat.add_assoc]
  intro n hn
  have he : Nat.count matesAt (n + 128) = n - 1 := by
    rw [show n + 128 = 156 + (n - 28) by omega, counts]
    omega
  rw [← he]
  exact Nat.nth_count (htail _ (by omega))

/-- Three concrete checks suffice for the full offset-one claim. -/
theorem finish
    (hcount : prefixCount 156 initial = 27)
    (hgap : allMating 68 (colony 156) = true)
    (hentry : startsCycle (colony 224) = true) :
    ∀ n, 28 ≤ n → Nat.nth matesAt (n - 1) = n + 128 := by
  apply nth_of_prefix_and_tail hcount
  intro t ht
  by_cases h : 224 ≤ t
  · exact mating_from_224 hentry t h
  · have he : t = 156 + (t - 156) := by omega
    rw [he]
    exact allMating_sound 68 156 hgap _ (by omega)


end A326169


namespace A326169

open OMA.S_oeis_a326169

def advanceBy : ℕ → Colony → Colony
  | 0, s => s
  | k+1, s => advanceBy k (step s)

private def unpackCell (n : ℕ) : Cell :=
  ((n % 128 : ℕ) - (64 : ℤ), (n / 128 % 128 : ℕ) - (64 : ℤ))

def unpackColony (ants black eggs : Array ℕ) : Colony :=
  ⟨ants.toList.map (fun n => ⟨unpackCell (n / 8), ⟨n / 2 % 4, Nat.mod_lt _ (by decide)⟩, n % 2 == 1⟩),
   black.toList.map unpackCell,
   eggs.toList.map (fun n => (unpackCell n, n / 16384))⟩

private def state0 : Colony := initial

private def state16 : Colony := unpackColony
  #[66049, 66068, 65028]
  #[8385, 8131, 8130, 8258, 8388, 8260, 8259, 8129, 8128]
  #[]

private def state32 : Colony := unpackColony
  #[66049, 68128, 65028]
  #[8385, 8131, 8130, 8260, 8517, 8389, 8643, 8644, 8516, 8129, 8128]
  #[]

private def state48 : Colony := unpackColony
  #[66049, 68116, 65028]
  #[8385, 8131, 8130, 8260, 8517, 8389, 8644, 8770, 8771, 8513, 8641, 8129, 8128]
  #[]

private def state64 : Colony := unpackColony
  #[68117, 68100, 67088, 66055, 69126]
  #[8260, 8517, 8389, 8644, 8770, 8771, 8256, 8386, 8387, 8384, 8512, 8768, 8769, 8130, 8129, 8258, 8642]
  #[]

private def state80 : Colony := unpackColony
  #[70161, 68112, 69124, 64019, 71174, 68147, 67078]
  #[8260, 8389, 8387, 8384, 8127, 8255, 8259, 8131, 8766, 8515, 8894, 8640, 8002, 8514, 9023, 8899, 9024, 8641, 8900, 8772,
    8256, 8129, 8769, 8643, 8645, 8642]
  #[]

private def state96 : Colony := unpackColony
  #[64037, 68096, 71188, 70179, 71170, 66083, 65042]
  #[8127, 8255, 8899, 8900, 8772, 8645, 8518, 8390, 8261, 8386, 8639, 8898, 8515, 8388, 8638, 8128, 8260, 8256, 8765, 8257,
    8133, 8893, 8005, 8896, 8130, 8514, 8004, 9022, 8002, 8003, 9023, 8001, 8385, 9025, 8131, 8384, 8129, 9026, 8259, 8771,
    8132]
  #[]

private def state112 : Colony := unpackColony
  #[66065, 68084, 73248, 70131, 73218, 63991, 63014, 65020]
  #[8645, 8518, 8390, 8261, 9154, 8898, 9026, 8897, 7875, 8515, 7874, 8641, 8388, 8644, 8896, 9280, 8642, 8643, 8260, 8895,
    7873, 9281, 8514, 8771, 7872, 9153, 8000, 8385, 8132, 8894, 8511, 9024, 8899, 9023, 8256, 8129, 9027, 8005, 7999, 9151,
    7877]
  #[]

private def state128 : Colony := unpackColony
  #[68081, 70128, 75280, 68083, 69110, 66055, 65078, 67068, 66072, 71154, 66040, 69095, 68098, 70124, 70137, 69097, 69113]
  #[8645, 8518, 8390, 8261, 9154, 7875, 8515, 7874, 8388, 8644, 9280, 8643, 8260, 8895, 7873, 9281, 8771, 7872, 9153, 8000,
    8899, 9023, 8129, 7999, 9151, 7877, 7998, 9152, 7876, 8259, 9157, 9029, 8125, 8253, 8006, 9021, 8897, 9284, 9022, 8507,
    8894, 8768, 8635, 8133, 8640, 8514, 8764, 8510, 8256, 8258, 8386, 9155, 8262, 8892, 8765, 8128, 8263, 8893, 8382, 8127,
    8257, 9282, 8135]
  #[]

private def state144 : Colony := unpackColony
  #[68065, 66036, 75280, 70115, 69122, 64035, 67138, 62972, 66060, 69106, 68072, 73219, 63990, 72168, 70141, 65037, 71181, 68071, 65031, 67052,
    73215, 70121, 69097]
  #[8645, 8518, 7875, 8515, 7874, 8388, 8644, 9280, 8643, 8260, 7873, 8771, 7872, 9153, 8899, 7877, 7876, 9157, 9029, 8006,
    9284, 8135, 9411, 8891, 8641, 8892, 9020, 8640, 9026, 9021, 8898, 8378, 8511, 8506, 7871, 8512, 8001, 8392, 8507, 7870,
    8000, 8002, 8264, 9537, 8387, 9538, 8252, 8510, 9150, 9410, 8251, 8764, 8254, 8766, 9278, 9023, 8379, 8635, 8636, 8765,
    8894, 8127, 8767, 9279, 8896, 8131, 8763, 8381, 8509, 8893, 8382, 7999, 8129, 9025, 8391]
  #[24893]

def state156 : Colony := unpackColony
  #[66001, 68096, 73220, 72179, 67090, 66115, 67126, 60924, 64008, 67074, 68072, 69091, 70146, 72184, 68109, 63005, 75273, 70099, 69123, 69080,
    77311, 72169, 67069, 71152, 62968, 71118, 68079, 71128, 69128, 71181, 70155, 69103, 70125, 71150, 68094]
  #[8645, 8518, 8515, 7874, 8388, 8644, 8643, 8260, 8771, 9153, 8899, 9157, 9029, 9284, 9411, 8378, 8506, 8001, 8387, 9538,
    8131, 8130, 8521, 8005, 8393, 9019, 8254, 8642, 8253, 8382, 9279, 9665, 8258, 8134, 8125, 8128, 8256, 8257, 7748, 7741,
    8509, 8255, 7747, 8647, 8251, 8891, 7996, 7869, 9151, 8897, 7875, 8648, 8634, 7995, 7870, 8000, 9409, 8520, 8633, 8762,
    8380, 8508, 8764, 8892, 7744, 8896, 9536, 8761, 8122, 8507, 8763, 8893, 9021, 8510, 8638, 7743, 8639, 8767, 8384, 8641,
    8391]
  #[24893, 24895, 24896]

theorem colony_add (start length : ℕ) :
    colony (start + length) = advanceBy length (colony start) := by
  induction length generalizing start with
  | zero => rfl
  | succ length ih =>
    rw [show start + (length + 1) = start + 1 + length by omega, ih]
    rfl

theorem prefixCount_add (k l : ℕ) (s : Colony) :
    prefixCount (k + l) s = prefixCount k s + prefixCount l (advanceBy k s) := by
  induction k generalizing s with
  | zero => simp [advanceBy, prefixCount]
  | succ k ih =>
    rw [show k + 1 + l = (k + l) + 1 by omega]
    simp only [prefixCount, advanceBy, ih, Nat.add_assoc]

private theorem colony_zero : colony 0 = initial := rfl

private theorem reach0 : colony 0 = state0 := rfl

private theorem total0 : prefixCount 0 initial = 0 := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition0 : advanceBy 16 state0 = state16 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count0 : prefixCount 16 state0 = 1 := by decide +kernel

private theorem reach16 : colony 16 = state16 := by
  rw [show 16 = 0 + 16 by decide, colony_add, reach0, transition0]

private theorem total16 : prefixCount 16 initial = 1 := by
  rw [show 16 = 0 + 16 by decide, prefixCount_add, total0, ← colony_zero, ← colony_add, Nat.zero_add,
    reach0, count0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition16 : advanceBy 16 state16 = state32 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count16 : prefixCount 16 state16 = 0 := by decide +kernel

private theorem reach32 : colony 32 = state32 := by
  rw [show 32 = 16 + 16 by decide, colony_add, reach16, transition16]

private theorem total32 : prefixCount 32 initial = 1 := by
  rw [show 32 = 16 + 16 by decide, prefixCount_add, total16, ← colony_zero, ← colony_add, Nat.zero_add,
    reach16, count16]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition32 : advanceBy 16 state32 = state48 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count32 : prefixCount 16 state32 = 0 := by decide +kernel

private theorem reach48 : colony 48 = state48 := by
  rw [show 48 = 32 + 16 by decide, colony_add, reach32, transition32]

private theorem total48 : prefixCount 48 initial = 1 := by
  rw [show 48 = 32 + 16 by decide, prefixCount_add, total32, ← colony_zero, ← colony_add, Nat.zero_add,
    reach32, count32]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition48 : advanceBy 16 state48 = state64 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count48 : prefixCount 16 state48 = 2 := by decide +kernel

private theorem reach64 : colony 64 = state64 := by
  rw [show 64 = 48 + 16 by decide, colony_add, reach48, transition48]

private theorem total64 : prefixCount 64 initial = 3 := by
  rw [show 64 = 48 + 16 by decide, prefixCount_add, total48, ← colony_zero, ← colony_add, Nat.zero_add,
    reach48, count48]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition64 : advanceBy 16 state64 = state80 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count64 : prefixCount 16 state64 = 2 := by decide +kernel

private theorem reach80 : colony 80 = state80 := by
  rw [show 80 = 64 + 16 by decide, colony_add, reach64, transition64]

private theorem total80 : prefixCount 80 initial = 5 := by
  rw [show 80 = 64 + 16 by decide, prefixCount_add, total64, ← colony_zero, ← colony_add, Nat.zero_add,
    reach64, count64]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition80 : advanceBy 16 state80 = state96 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count80 : prefixCount 16 state80 = 0 := by decide +kernel

private theorem reach96 : colony 96 = state96 := by
  rw [show 96 = 80 + 16 by decide, colony_add, reach80, transition80]

private theorem total96 : prefixCount 96 initial = 5 := by
  rw [show 96 = 80 + 16 by decide, prefixCount_add, total80, ← colony_zero, ← colony_add, Nat.zero_add,
    reach80, count80]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition96 : advanceBy 16 state96 = state112 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count96 : prefixCount 16 state96 = 1 := by decide +kernel

private theorem reach112 : colony 112 = state112 := by
  rw [show 112 = 96 + 16 by decide, colony_add, reach96, transition96]

private theorem total112 : prefixCount 112 initial = 6 := by
  rw [show 112 = 96 + 16 by decide, prefixCount_add, total96, ← colony_zero, ← colony_add, Nat.zero_add,
    reach96, count96]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition112 : advanceBy 16 state112 = state128 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count112 : prefixCount 16 state112 = 9 := by decide +kernel

private theorem reach128 : colony 128 = state128 := by
  rw [show 128 = 112 + 16 by decide, colony_add, reach112, transition112]

private theorem total128 : prefixCount 128 initial = 15 := by
  rw [show 128 = 112 + 16 by decide, prefixCount_add, total112, ← colony_zero, ← colony_add, Nat.zero_add,
    reach112, count112]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition128 : advanceBy 16 state128 = state144 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count128 : prefixCount 16 state128 = 5 := by decide +kernel

private theorem reach144 : colony 144 = state144 := by
  rw [show 144 = 128 + 16 by decide, colony_add, reach128, transition128]

private theorem total144 : prefixCount 144 initial = 20 := by
  rw [show 144 = 128 + 16 by decide, prefixCount_add, total128, ← colony_zero, ← colony_add, Nat.zero_add,
    reach128, count128]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem transition144 : advanceBy 12 state144 = state156 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem count144 : prefixCount 12 state144 = 7 := by decide +kernel

private theorem reach156 : colony 156 = state156 := by
  rw [show 156 = 144 + 12 by decide, colony_add, reach144, transition144]

private theorem total156 : prefixCount 156 initial = 27 := by
  rw [show 156 = 144 + 12 by decide, prefixCount_add, total144, ← colony_zero, ← colony_add, Nat.zero_add,
    reach144, count144]

theorem earlyCount : prefixCount 156 initial = 27 := total156

theorem checkpoint156 : colony 156 = state156 := reach156

end A326169


namespace A326169

open OMA.S_oeis_a326169

local instance : LawfulBEq Ant where
  rfl {a} := by
    cases a
    simp [BEq.beq, instBEqAnt.beq]
  eq_of_beq {a b} h := by
    cases a
    cases b
    simpa [BEq.beq, instBEqAnt.beq, Bool.and_eq_true, Ant.mk.injEq, Prod.ext_iff] using h

private def sameColony (a b : Colony) : Bool :=
  (a.ants == b.ants) && (a.black == b.black) && (a.eggs == b.eggs)

private theorem eqOfSameColony {a b : Colony} (h : sameColony a b = true) : a = b := by
  cases a
  cases b
  simpa [sameColony, Bool.and_eq_true, beq_iff_eq, Colony.mk.injEq, and_assoc] using h

private theorem allMating_add (k l : ℕ) (s : Colony) :
    allMating (k + l) s = (allMating k s && allMating l (advanceBy k s)) := by
  induction k generalizing s with
  | zero => simp [advanceBy, allMating]
  | succ k ih =>
    rw [show k + 1 + l = (k + l) + 1 by omega]
    simp only [allMating, advanceBy, ih, Bool.and_assoc]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state159 : Colony := unpackColony
  #[67043, 69126, 72194, 72185, 65052, 66105, 69160, 61946, 62986, 69112, 67050, 69097, 70152, 71178, 67071, 61995, 76287, 70109, 67085, 70122,
    77317, 73195, 66043, 70146, 61962, 71124, 66021, 72154, 68094, 70159, 70145, 71137, 69087, 69108, 68084, 69105, 67060, 71118, 68075, 70131,
    70112, 68096]
  #[8645, 8515, 7874, 8388, 8644, 8643, 8260, 8771, 9153, 8899, 9157, 9029, 9284, 9411, 8378, 8506, 8387, 9538, 8131, 8130,
    8521, 8005, 8393, 9019, 8642, 8253, 9279, 9665, 8134, 8125, 8128, 8256, 8257, 7741, 8255, 7747, 8647, 7996, 7869, 8648,
    8634, 7995, 7870, 8520, 8633, 8892, 8761, 8122, 8507, 8763, 7743, 8391, 8889, 8250, 8635, 8637, 9022, 7615, 7871, 8383,
    9663, 8768, 9152, 8769, 8386, 8390, 8264, 9017, 9020, 8381, 7614, 9791, 9024, 9408, 8898, 7876, 8136, 9018, 8379, 8891,
    8508, 8636, 8764, 9148, 8765, 7742, 8766, 8511, 8384, 8512, 8640, 9792, 8513, 8770, 8259, 8517, 8135]
  #[24896, 24764, 24894, 25022, 25152, 25153]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state162 : Colony := unpackColony
  #[67049, 67068, 74232, 71179, 64030, 67147, 68126, 61940, 60948, 68106, 67044, 68075, 71166, 69124, 67057, 61985, 78321, 69087, 66059, 72176,
    76291, 71141, 66053, 72200, 61952, 72134, 67031, 74208, 66036, 68101, 71171, 70115, 69089, 70130, 67058, 70135, 68082, 69076, 68065, 70141,
    71138, 69122, 66012, 69096, 68076, 67062, 70150, 67033]
  #[8515, 7874, 8388, 8643, 8260, 8771, 9153, 8899, 9157, 9029, 9284, 9411, 8378, 8506, 8387, 9538, 8130, 8521, 8005, 8393,
    8642, 9279, 9665, 8134, 8125, 8128, 8257, 7741, 7747, 8647, 7996, 7869, 8648, 8634, 7995, 8520, 8633, 8122, 8391, 8250,
    9022, 7615, 8386, 8390, 7614, 9791, 9408, 8898, 7876, 8136, 9018, 7742, 9792, 8513, 8770, 8259, 8517, 8135, 8890, 9149,
    9023, 9664, 7873, 8385, 7749, 8263, 8889, 8251, 9147, 8764, 8893, 9021, 8255, 9024, 7617, 8641, 8132, 7621, 8762, 8891,
    8380, 8636, 8509, 8765, 8254, 9662, 8639, 8895, 9151, 7616, 8384, 7746, 7620, 8004, 8516, 8392]
  #[24892, 25276, 24765, 24893, 24766, 25150, 24896, 25152, 25280]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state165 : Colony := unpackColony
  #[68091, 66042, 75258, 71169, 66080, 67141, 68128, 60930, 59910, 68100, 68070, 70113, 69124, 68098, 68087, 63027, 79363, 71137, 66053, 71154,
    74253, 70115, 65015, 71194, 60934, 72140, 64989, 73202, 67074, 69123, 71177, 72153, 68055, 70120, 67048, 70141, 66044, 70102, 67047, 69115,
    69084, 67084, 64990, 68078, 69102, 67052, 72184, 66027, 69080, 69091, 71147, 67067, 70139, 66051, 68107, 71179, 67056, 68056, 70105, 69105,
    71160, 70144]
  #[7874, 8643, 8260, 8771, 9153, 8899, 9157, 9029, 9284, 9411, 8506, 9538, 8130, 8005, 8642, 9665, 8134, 8125, 8128, 7741,
    7747, 8647, 7996, 7869, 8648, 7995, 8633, 8122, 8391, 8386, 8390, 7614, 7876, 8136, 9018, 9792, 8770, 8259, 8517, 8135,
    8890, 9023, 9664, 7873, 8263, 8889, 9147, 9024, 7621, 8762, 8765, 9662, 9151, 7616, 7746, 7620, 8004, 8516, 8392, 9016,
    8379, 9276, 9790, 7744, 8256, 9536, 8897, 9025, 7618, 8003, 7748, 9144, 8380, 9277, 8894, 9278, 7743, 7745, 9026, 8131,
    9145, 8251, 8507, 8635, 8891, 8124, 8636, 8892, 8253, 8381, 8637, 8382, 8510, 8766, 9406, 8127, 8255, 8383, 8639, 8895,
    9919, 8512, 8768, 8896, 7489, 7617, 8513, 9409, 7877]
  #[25152, 24507, 24765, 24893, 24894, 24895, 25024]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state168 : Colony := unpackColony
  #[66037, 66052, 73204, 72195, 65058, 66119, 69142, 60924, 61960, 67090, 70120, 69107, 70146, 68092, 66029, 63017, 77325, 70115, 65031, 71164,
    75275, 70105, 65021, 71204, 60936, 71102, 63951, 73192, 67064, 69113, 72191, 71135, 68041, 69098, 68062, 69115, 65034, 68044, 67033, 71153,
    68074, 66058, 67024, 70128, 69104, 66042, 73198, 68081, 70106, 69085, 71137, 67061, 68085, 66045, 70161, 71173, 68082, 69070, 71147, 68087,
    72174, 69122, 69133, 66000, 67069, 69131, 69089, 67049, 70136, 67072]
  #[7874, 8771, 9153, 9157, 9029, 9284, 9411, 9538, 8130, 8005, 9665, 8134, 8125, 7741, 7747, 8647, 7996, 7869, 8648, 7995,
    8391, 8386, 8390, 7614, 7876, 8136, 9018, 8770, 8517, 8135, 8890, 9664, 7873, 8263, 8889, 9147, 7621, 9662, 9151, 7746,
    7620, 8004, 8379, 9276, 9790, 9536, 7618, 8003, 7748, 9144, 9277, 7745, 9026, 9145, 8124, 9406, 8127, 9919, 9409, 7877,
    9017, 9019, 8893, 8126, 9407, 9920, 9281, 7878, 8378, 8506, 8252, 8380, 9020, 8765, 8894, 8895, 9279, 7616, 8512, 8768,
    8896, 9280, 8257, 8513, 8641, 8515, 9027, 7750, 8393, 8888, 8377, 7994, 8122, 8250, 8762, 8251, 8635, 8764, 8892, 8509,
    9021, 8766, 8255, 8511, 8767, 9023, 8384, 8640, 9408, 8129, 8769, 9793, 9028, 7749, 8265]
  #[24765, 24889, 25147, 25148, 24893, 25021, 24766, 41278, 41406, 41023, 41151, 24895, 25023, 25407]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state171 : Colony := unpackColony
  #[65011, 67074, 72178, 70141, 65064, 68169, 71192, 59886, 62986, 69144, 71134, 69113, 72200, 69118, 65003, 61995, 76315, 72169, 65021, 70154,
    77329, 69087, 66059, 72214, 61966, 71108, 66001, 74234, 66046, 68095, 72177, 71125, 69083, 69088, 68068, 69105, 65044, 69066, 68059, 72167,
    70112, 66068, 66002, 71142, 70146, 68080, 73188, 67063, 70096, 70111, 70103, 66023, 69107, 67071, 69127, 70151, 66044, 71120, 71157, 70121,
    70116, 69132, 70159, 67026, 66043, 69125, 70119, 68091, 71162, 66050, 67012, 69076, 73217, 67059, 68070, 69115, 69123, 71166, 68073, 69096,
    71145]
  #[7874, 9153, 9157, 9029, 9284, 9411, 8130, 8134, 7741, 7747, 8647, 7996, 7869, 8648, 7995, 8391, 8390, 8136, 8517, 8135,
    8890, 9664, 7873, 8263, 8889, 9147, 7621, 9662, 9151, 7620, 9790, 9536, 8003, 9144, 9026, 9145, 9406, 9919, 9017, 8126,
    9407, 9920, 9281, 7878, 8380, 9020, 9279, 7616, 9280, 8513, 7750, 8888, 7994, 8251, 9408, 9793, 9028, 7749, 8265, 8887,
    7993, 8633, 8507, 7615, 7617, 8132, 8900, 8264, 9015, 8121, 8761, 8378, 8635, 8766, 9023, 7744, 8257, 8385, 9537, 8514,
    9666, 8899, 8392, 8632, 9016, 8377, 8506, 8634, 8763, 8508, 8636, 8253, 8381, 8637, 7486, 8382, 8510, 8638, 8894, 9022,
    9278, 8383, 8639, 8767, 7872, 8256, 8512, 8641, 8769, 8258, 8386]
  #[25021, 25277, 24634, 25018, 25146, 25274, 25020, 57916, 25405, 41150, 41278, 25022, 25278, 25406, 73791, 57535, 24895, 25023, 24640, 41536,
    41537]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state174 : Colony := unpackColony
  #[65021, 67064, 74232, 71167, 66106, 67151, 72206, 59892, 62996, 68126, 73184, 70139, 71194, 67076, 62949, 64049, 74277, 71163, 66031, 72208,
    78343, 69073, 68097, 70156, 64016, 72134, 67043, 74228, 66052, 68101, 71143, 72151, 69093, 70102, 69094, 70131, 64034, 71104, 70113, 70125,
    71154, 65058, 63948, 71148, 70152, 67058, 72162, 65005, 69090, 68053, 70109, 68057, 71145, 67073, 69117, 72201, 67054, 70086, 72195, 71151,
    71138, 68122, 70145, 69064, 64005, 70135, 72153, 66037, 71152, 66044, 68034, 68066, 74247, 67069, 68072, 69125, 69129, 71156, 67067, 70122,
    70127, 72160, 67016, 70105, 71112, 69084, 68089, 69141, 70150, 71118, 67051, 68078, 69102, 69110, 68081, 71128, 72168, 72177, 71177]
  #[9157, 9029, 9284, 7741, 7747, 8647, 7869, 8648, 7995, 8391, 8390, 8136, 8517, 8135, 9664, 8263, 7621, 9662, 7620, 9790,
    9536, 9144, 9145, 9919, 9920, 7616, 9280, 7750, 7994, 9408, 9028, 8265, 8887, 7993, 7615, 7617, 8132, 8900, 8264, 9015,
    7744, 9537, 8392, 8632, 9016, 8377, 7486, 9278, 7872, 8386, 8376, 8252, 9148, 7485, 8125, 9152, 7745, 9025, 8643, 9539,
    8133, 8521, 8375, 8122, 7613, 7997, 8126, 9150, 7873, 8001, 9665, 8642, 8259, 8644, 7877, 8522, 8503, 8760, 8249, 8505,
    8761, 8506, 8379, 8891, 8380, 8764, 8892, 8765, 8893, 9021, 7614, 8766, 8255, 8511, 9023, 8128, 8384, 8512, 8640, 8768,
    8002, 8770, 8516, 9412, 8262, 8394]
  #[57787, 25147, 25403, 41404, 57916, 25276, 24765, 25021, 25149, 41661, 24638, 41150, 25150, 25278, 90175, 106687, 24895, 25151, 24640, 41152,
    57920, 25409]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state177 : Colony := unpackColony
  #[63983, 66046, 73214, 71157, 66100, 69185, 72208, 58870, 61970, 68116, 74210, 70145, 71184, 66054, 63959, 63031, 73267, 71169, 66021, 71202,
    78333, 70115, 69123, 71166, 62982, 70092, 69081, 75266, 67074, 67091, 71129, 74201, 68055, 70108, 71144, 70125, 64024, 72134, 69079, 69103,
    69100, 65068, 64974, 72174, 71182, 67064, 72152, 66043, 67052, 69091, 69071, 69099, 72171, 66051, 68079, 71179, 69088, 70088, 72185, 69093,
    73176, 66068, 69111, 70106, 65015, 68093, 73195, 64999, 72194, 67070, 65996, 66012, 72205, 66031, 69114, 70151, 68111, 72166, 67057, 70132,
    68085, 71154, 65982, 69087, 70094, 68046, 67055, 70167, 70136, 73168, 65013, 70112, 71152, 69116, 67063, 72142, 71146, 73219, 70159, 71124,
    70104, 73233, 67059, 69107, 68086, 69155, 68064, 71137, 66032, 72177]
  #[9029, 7741, 7747, 8647, 7869, 8648, 8136, 8517, 8135, 9664, 7621, 9662, 7620, 9790, 9536, 9144, 9145, 7616, 7750, 9408,
    9028, 8265, 8887, 7615, 7617, 8900, 8264, 9015, 7744, 9537, 8392, 7872, 8252, 7485, 9539, 8133, 8375, 7613, 7997, 9150,
    9665, 8259, 8644, 7877, 8522, 8503, 8249, 8505, 8761, 7614, 8128, 8516, 9412, 8262, 8394, 8504, 7868, 8000, 9792, 7874,
    8515, 8004, 8006, 8393, 8890, 9146, 7867, 7487, 7999, 9280, 8513, 9025, 8387, 9027, 7876, 8260, 9285, 8007, 8248, 8377,
    8889, 8506, 8634, 8762, 8507, 8635, 8763, 8891, 9019, 9275, 8508, 8636, 9020, 9148, 8125, 8381, 8509, 8637, 7998, 8254,
    8382, 8510, 8638, 8894, 7359, 8383, 8639, 8767, 8895, 9023, 9151, 9407, 8256, 9152, 7873, 8257, 9153, 8514, 8770, 7875,
    8643, 8261, 7879, 8520]
  #[25276, 74171, 25147, 57788, 90684, 25404, 24765, 41405, 41533, 58045, 25405, 41150, 41278, 25022, 41534, 58046, 139327, 123071, 25023, 25151,
    41024, 41152, 57920, 25280, 25281, 25154]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state180 : Colony := unpackColony
  #[61941, 66052, 73200, 70147, 65090, 68151, 73238, 60920, 59916, 69142, 72172, 71187, 70166, 64012, 63965, 65065, 71213, 72199, 67047, 73240,
    77307, 68061, 69113, 71152, 60940, 71118, 70107, 77304, 67064, 67097, 72143, 75227, 68041, 71146, 70126, 69099, 65066, 74168, 69065, 69089,
    68090, 64046, 67024, 74208, 71188, 68078, 73178, 63989, 66042, 69085, 69077, 71137, 72177, 66045, 68065, 71185, 70102, 71114, 71163, 68083,
    74206, 65030, 67053, 70116, 65021, 69103, 71157, 65005, 70156, 67072, 64986, 67022, 73231, 68081, 69124, 70141, 68097, 70124, 68071, 69106,
    69111, 73192, 68016, 67045, 70096, 68048, 67057, 70153, 69114, 72146, 63975, 71154, 70118, 70154, 67049, 74176, 69108, 75257, 72193, 70114,
    69082, 72215, 67069, 71145, 66028, 69165, 67030, 72179, 64998, 71171, 69093, 71149, 68101, 69116, 69149, 68067, 72182, 66033, 70128, 71176,
    70168, 72216]
  #[7741, 7747, 8136, 8517, 9664, 7621, 7620, 7616, 7750, 8265, 8887, 7615, 8264, 9015, 9537, 8392, 7485, 9539, 7613, 9150,
    9665, 7877, 8522, 8503, 7614, 8516, 9412, 8394, 8504, 7868, 8000, 9792, 7874, 8393, 7867, 7999, 8387, 7876, 8260, 9285,
    8007, 8248, 8889, 7998, 7359, 9407, 7873, 9153, 7875, 8261, 7879, 8520, 8247, 9016, 8121, 7994, 8251, 9147, 8124, 7358,
    9791, 9024, 7746, 8386, 8898, 8003, 7878, 9158, 8760, 8249, 8761, 8506, 9274, 8891, 8252, 9020, 7486, 8127, 8512, 8385,
    7618, 8642, 8899, 8772, 8134, 9030, 8263, 8374, 9143, 8888, 9144, 8377, 8505, 8762, 9146, 9402, 8123, 8379, 8507, 8380,
    8508, 8764, 8892, 9148, 7997, 8125, 8253, 8765, 8893, 9021, 9149, 7870, 8766, 9022, 8255, 8511, 9279, 9535, 8384, 8640,
    8768, 8896, 7745, 8129, 8641, 8897, 9026, 8771, 9027, 8132, 8005, 8773, 8006, 8519]
  #[41534, 25281, 90555, 25147, 57788, 107068, 25276, 24637, 41149, 41405, 74301, 90813, 41789, 41150, 41278, 57790, 74430, 58174, 172095, 139455,
    25023, 41535, 26047, 41024, 57536, 41536, 41664, 25153, 25282, 24517]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state183 : Colony := unpackColony
  #[60915, 67074, 74214, 72201, 65084, 68157, 73244, 59898, 60938, 67084, 71150, 71197, 70172, 62974, 62927, 66107, 72235, 72185, 67049, 72222,
    75269, 67051, 68095, 72182, 59914, 69076, 68069, 78334, 66046, 66063, 74193, 75233, 67007, 73200, 68084, 67061, 65056, 75210, 70107, 70119,
    70128, 64048, 68054, 73202, 72226, 70112, 73172, 65027, 68080, 68059, 68051, 70103, 73191, 67071, 69091, 72199, 68060, 71108, 71169, 66045,
    74196, 65020, 68063, 69094, 66059, 71153, 72167, 63983, 71166, 66050, 67024, 64980, 71173, 67063, 70162, 71163, 69123, 69102, 68057, 69112,
    69117, 72170, 69058, 68083, 69062, 69074, 68087, 71183, 69104, 72136, 63981, 69100, 68076, 70160, 68091, 73170, 68070, 76283, 73219, 72168,
    67028, 70157, 66031, 72159, 67066, 70175, 69080, 72189, 65000, 73225, 68067, 72175, 67091, 68078, 70171, 70105, 70140, 65015, 71142, 72190,
    69146, 73230, 71120, 71145, 65013, 78320, 69124, 64036, 70110, 69083, 74211, 71134, 67059, 72206, 70121, 73193, 70145, 71185]
  #[7747, 8517, 7621, 7620, 7750, 8265, 8887, 9015, 9537, 8392, 7485, 9539, 9665, 8522, 8516, 9412, 8394, 7868, 7874, 8393,
    7867, 7876, 8260, 9285, 8007, 8248, 7359, 7873, 7875, 8261, 7879, 8520, 8247, 8121, 7358, 9791, 7746, 8003, 9158, 8760,
    7618, 9030, 8374, 9143, 8888, 9144, 7870, 9279, 7745, 8129, 8773, 8006, 8519, 8502, 9271, 8378, 9018, 7995, 7742, 7489,
    7617, 8001, 8643, 9155, 8645, 8901, 8518, 9273, 8890, 8124, 8126, 9150, 9406, 8640, 8514, 9282, 8644, 8900, 9156, 8005,
    8646, 8631, 8376, 9400, 8633, 8889, 7866, 8250, 8634, 8762, 8379, 8635, 8763, 9275, 8636, 8125, 8381, 8509, 8637, 7998,
    8254, 8382, 8510, 8638, 8894, 9534, 9662, 8127, 8383, 8639, 8767, 8895, 9151, 7616, 7872, 8256, 8512, 9536, 8769, 8258,
    8770, 8899, 9027, 9283, 8004, 9028, 8262, 8647]
  #[90685, 41536, 25282, 41274, 25146, 25658, 57659, 123323, 25147, 24892, 106940, 90684, 25276, 25404, 25660, 24765, 24893, 57789, 107197, 74557,
    41150, 106814, 57790, 74302, 107198, 74558, 204863, 188607, 41279, 41407, 41535, 41663, 25407, 73792, 57536, 25024, 58048, 25408, 25281, 25409,
    25537, 25154, 25155, 25411, 25412]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state186 : Colony := unpackColony
  #[58861, 67064, 76248, 71183, 66094, 69195, 74282, 57860, 62976, 66058, 73184, 72223, 71194, 65024, 62933, 64069, 70197, 73227, 68075, 72208,
    76279, 69105, 70145, 72188, 61968, 68054, 67031, 76276, 66052, 68097, 75235, 74215, 69057, 72166, 69110, 66039, 64038, 73172, 72145, 72153,
    69122, 63014, 70104, 75256, 74264, 71154, 74194, 62973, 69094, 68065, 65997, 68045, 75225, 67073, 69085, 74233, 67034, 72134, 72211, 65007,
    73170, 66046, 70113, 69096, 64021, 70119, 72157, 63989, 71152, 66044, 68050, 63954, 72195, 65021, 72200, 73201, 69117, 69088, 69087, 70138,
    68107, 72176, 67004, 70137, 71096, 71128, 66029, 73217, 70130, 73166, 65003, 68090, 67066, 71186, 66037, 71132, 70120, 74229, 71181, 73198,
    68066, 69135, 68081, 72165, 67060, 70181, 70094, 71163, 63978, 72219, 68057, 74209, 65053, 66020, 70161, 71131, 71178, 65017, 73176, 72180,
    69140, 75280, 70086, 70127, 64003, 77314, 68102, 65062, 68052, 69093, 72173, 73168, 67069, 74240, 71151, 72175, 69139, 70167, 75208, 70140,
    73249, 73257, 68059, 71147, 74219, 69102, 70155, 70150, 73235, 71190, 69073, 70097, 67041, 67049, 73208, 71168, 70168]
  #[7747, 8517, 7621, 7620, 7750, 8265, 8887, 9015, 9537, 8392, 9539, 9665, 8522, 8516, 9412, 8394, 7868, 7874, 8393, 7867,
    7876, 8260, 9285, 8007, 8248, 7873, 7875, 8261, 7879, 8247, 7358, 7746, 8003, 9158, 9030, 8374, 9143, 9144, 7870, 8773,
    8502, 9271, 7995, 7742, 8001, 8645, 8518, 8514, 8644, 8646, 8631, 8376, 9400, 7866, 8250, 9534, 7616, 7872, 9536, 9283,
    8647, 8375, 8632, 7865, 9401, 8122, 7997, 8253, 7614, 9790, 7487, 7871, 9408, 8257, 8386, 8132, 8263, 8125, 9405, 7486,
    9278, 8127, 9407, 9791, 7617, 9281, 9154, 8643, 9027, 8134, 8759, 8505, 8761, 9273, 7994, 8506, 8890, 9018, 9274, 8379,
    8507, 8891, 9019, 9275, 9403, 8124, 8508, 8764, 8892, 9020, 9148, 9276, 8765, 8893, 9021, 9149, 9277, 8126, 8766, 9022,
    8255, 8511, 9023, 9151, 7360, 7744, 8384, 8768, 8896, 9024, 9152, 8513, 8897, 9025, 9153, 8130, 8642, 8898, 8259, 8771,
    9155, 8900, 9284, 7877, 8005, 8902, 8136, 8648]
  #[25146, 24765, 25280, 24890, 24763, 57659, 139707, 41531, 25275, 25787, 74044, 123324, 90684, 41788, 41277, 57789, 123453, 123581, 74557, 25533,
    57534, 139582, 74174, 90686, 123582, 90942, 25534, 25918, 221247, 221375, 41279, 57791, 57919, 41663, 25407, 90176, 73920, 24896, 25024, 57920,
    25408, 25536, 41665, 25409, 25026, 41538, 41666, 25410]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state189 : Colony := unpackColony
  #[59883, 66046, 75242, 69141, 64036, 69185, 74292, 58882, 64002, 68112, 72162, 72225, 71184, 64006, 63959, 63043, 69171, 75265, 66037, 71190,
    76265, 70147, 69111, 71178, 62982, 68056, 69081, 75254, 67074, 67091, 75225, 74201, 68023, 72168, 69116, 68073, 66088, 72146, 73171, 73167,
    69128, 60956, 69086, 76270, 75278, 69100, 76248, 61963, 71144, 69091, 64959, 67023, 76251, 66051, 68059, 75263, 69088, 72124, 70157, 64993,
    71116, 66032, 69079, 70126, 62995, 68077, 71135, 64999, 72182, 67070, 68044, 65992, 72205, 66059, 73214, 72195, 68079, 70118, 71121, 68100,
    70145, 73190, 68042, 69119, 72122, 70094, 67067, 74243, 70124, 75200, 65013, 70128, 67056, 71180, 67059, 72158, 71146, 75267, 70159, 71140,
    70104, 69125, 67063, 71155, 66034, 71203, 70080, 71169, 63988, 74257, 69083, 73175, 64027, 67030, 69143, 73185, 71188, 63995, 72170, 71158,
    70166, 74262, 70092, 68085, 61949, 77320, 70136, 65064, 67042, 68067, 71151, 74210, 66031, 75282, 69093, 72161, 71177, 70173, 74174, 71162,
    74291, 74299, 70097, 73201, 74213, 71152, 70161, 68108, 73245, 71192, 70115, 71127, 68083, 68091, 72186, 70134, 69146, 71112, 72201, 68065,
    70117, 76257, 67053, 67044, 72181, 69096, 77305, 72209, 68125, 72142, 75214, 73182, 72166, 75246, 68086, 68107, 72190, 74259, 74254, 68049,
    75233, 73217, 62985, 74264]
  #[8517, 7621, 7620, 7750, 8265, 9015, 8392, 9539, 9665, 8522, 8516, 9412, 8394, 7868, 7874, 8393, 8260, 7875, 8247, 7358,
    8003, 9030, 8374, 7870, 8502, 9271, 7742, 8518, 8514, 8644, 8646, 8250, 7616, 8647, 7865, 7614, 9790, 7487, 8263, 7486,
    9791, 7617, 8134, 8759, 8124, 7360, 8259, 9284, 7877, 8902, 8136, 8648, 8760, 9016, 8249, 9531, 8252, 7357, 7232, 8000,
    9664, 8131, 8772, 9156, 8774, 8008, 8649, 8886, 8888, 8251, 7356, 9276, 9532, 7997, 7231, 8127, 9151, 7872, 7745, 8129,
    9027, 9411, 7748, 9413, 8521, 9014, 8503, 8120, 8504, 8632, 9272, 8121, 8761, 8889, 9145, 8378, 8634, 8762, 9530, 8635,
    8763, 9147, 9275, 7484, 7996, 8636, 8892, 8381, 8509, 8637, 9405, 8126, 8254, 8382, 8510, 8638, 8894, 9150, 7359, 7999,
    8383, 8639, 8767, 8895, 9279, 9407, 8256, 8512, 8640, 9280, 8001, 8641, 8769, 9153, 9281, 9409, 8770, 9026, 9154, 8643,
    8899, 9283, 9285, 9286, 9414, 8520]
  #[25018, 25146, 90427, 172475, 41531, 25659, 25915, 57660, 156092, 107068, 25276, 74556, 25532, 25660, 41149, 41277, 74173, 139837, 156349, 90941,
    25917, 41022, 73918, 139582, 106942, 90686, 156350, 123710, 25534, 221247, 254143, 24895, 106943, 74303, 41663, 41791, 25791, 106560, 73920, 41408,
    57920, 24897, 41665, 25409, 25026, 90690, 41666, 25410, 25666, 25155, 25283, 25670]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state192 : Colony := unpackColony
  #[59889, 66052, 77280, 70151, 65058, 68151, 75330, 58892, 64012, 67090, 72152, 71207, 70166, 63992, 66009, 63033, 71209, 74259, 67063, 73240,
    75259, 68093, 67053, 71168, 60924, 69086, 70095, 75260, 67064, 65037, 76267, 75227, 65981, 73198, 68106, 67039, 65070, 70108, 71133, 71125,
    70154, 61978, 67044, 76276, 73220, 68090, 75214, 61957, 70126, 69085, 66993, 69057, 76261, 66045, 68049, 75265, 70102, 73162, 69135, 66007,
    72154, 64998, 67037, 70116, 65049, 67067, 73169, 62957, 74232, 67072, 67006, 67018, 71167, 64021, 71172, 70157, 68065, 70124, 72163, 69126,
    69139, 75240, 66004, 69121, 72132, 68036, 67061, 74237, 69098, 76230, 66051, 69122, 68070, 70142, 67069, 72164, 69108, 75257, 68101, 72178,
    71130, 68103, 67049, 73193, 68088, 69165, 69046, 72211, 62950, 73251, 69093, 75225, 66065, 67032, 69149, 72167, 70162, 66033, 72176, 71160,
    68124, 74252, 69082, 69111, 60923, 76286, 69114, 66094, 65004, 68073, 73185, 74204, 68081, 75288, 68083, 73191, 72207, 71195, 74160, 73200,
    74285, 74289, 71123, 74215, 73203, 70118, 71187, 69118, 72219, 70170, 68061, 73161, 70137, 66037, 70132, 72184, 69140, 70078, 71183, 67059,
    71139, 77271, 66043, 68066, 71143, 70122, 78347, 71175, 69147, 74192, 75220, 71140, 72156, 73188, 66028, 68097, 74240, 74265, 72212, 69079,
    74227, 74247, 61967, 73230, 75233, 73176, 70145, 74245, 69116, 73277, 67030, 76246, 75243, 69094, 76275, 76270, 72195, 77323, 73235, 74267,
    71190, 72144, 71144, 72168, 74217, 71153, 61968]
  #[8517, 7621, 7620, 7750, 8265, 8392, 9539, 8522, 8516, 9412, 8394, 7868, 8393, 8260, 7875, 9030, 7870, 8518, 8644, 7616,
    7865, 9790, 7487, 8263, 7486, 9791, 7617, 8259, 9284, 7877, 8902, 8136, 7232, 9156, 8008, 8649, 8886, 7356, 7231, 9411,
    7748, 8521, 9014, 8503, 8120, 9272, 8121, 7484, 7359, 8001, 9285, 8520, 8119, 9400, 7994, 7485, 7998, 9663, 8386, 7619,
    8515, 8004, 8900, 9028, 8133, 8261, 7880, 9143, 8248, 8633, 8761, 9145, 8122, 9274, 9405, 9661, 7488, 7744, 8128, 7618,
    7874, 8002, 8258, 8514, 9029, 9286, 9159, 7752, 8246, 9142, 8375, 8631, 8376, 8504, 8760, 9144, 8889, 9017, 8378, 8890,
    9018, 9402, 9530, 8507, 8891, 9019, 8380, 8508, 8764, 9020, 9148, 9404, 9532, 9660, 7869, 7997, 8125, 8253, 8765, 8893,
    9021, 9533, 8126, 8766, 9022, 9662, 7871, 8255, 8511, 9023, 9279, 9535, 8384, 8768, 8896, 9024, 9408, 9536, 9664, 9792,
    7489, 8129, 8513, 8897, 9025, 9153, 7746, 8130, 8642, 8898, 9154, 9282, 8131, 8643, 8771, 8773, 8901, 8134, 9158, 7751,
    8519, 9287, 9415]
  #[156349, 90941, 25661, 139966, 25529, 24634, 24762, 25018, 25146, 25786, 24635, 24763, 123195, 188859, 57915, 41659, 41787, 90428, 188860, 139836,
    41660, 90940, 41916, 42044, 25916, 24637, 73917, 57661, 57789, 139837, 25533, 25789, 25917, 41022, 90302, 155966, 139710, 90686, 140094, 41918,
    25918, 23999, 254015, 303295, 41279, 106943, 90687, 58047, 25407, 25663, 25791, 122944, 90304, 24896, 90560, 41536, 41664, 42048, 24897, 25025,
    57921, 58049, 25409, 41410, 90690, 74434, 58178, 41539]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state195 : Colony := unpackColony
  #[58855, 67074, 78306, 68109, 65064, 68137, 73276, 59902, 63002, 67084, 73166, 69149, 70172, 62974, 65003, 64063, 72223, 74269, 69097, 72234,
    75249, 69131, 68063, 70134, 61946, 71120, 68053, 76282, 66046, 66075, 78305, 73189, 64943, 75232, 70144, 69089, 65056, 69070, 72159, 70103,
    70160, 61984, 68082, 77298, 74230, 70128, 75220, 62983, 68084, 68059, 65975, 70099, 75251, 67071, 67031, 74243, 72152, 75216, 69125, 66013,
    72148, 67048, 68047, 69094, 64027, 67057, 74211, 63983, 73198, 66050, 67008, 64964, 71173, 63011, 70150, 71167, 69091, 69102, 72173, 69132,
    71177, 76254, 67014, 70163, 73142, 67026, 66035, 75263, 67060, 76236, 64013, 69128, 68056, 72176, 66031, 71154, 68070, 74239, 69123, 74216,
    73184, 70137, 68091, 74235, 67054, 68127, 71096, 70157, 62936, 73245, 68067, 74207, 67091, 66026, 70175, 72169, 70152, 65015, 73202, 70154,
    69162, 73214, 67028, 69117, 60929, 76288, 69104, 64036, 66042, 69115, 72163, 75214, 67063, 76314, 66045, 71133, 70149, 71185, 73154, 72194,
    73275, 75315, 73177, 76265, 71149, 68076, 71181, 69108, 72225, 70164, 67051, 72139, 69119, 67059, 71170, 73210, 68118, 70084, 69141, 67065,
    71129, 77277, 68081, 70104, 73193, 70132, 76309, 71161, 71201, 75206, 76258, 72150, 71134, 74226, 67066, 67079, 75282, 75295, 73234, 71113,
    74233, 74253, 64017, 73216, 74199, 72170, 69111, 75267, 68078, 72255, 64988, 74188, 75253, 71144, 74221, 74212, 72189, 75269, 75289, 74273,
    71192, 71122, 70122, 73182, 75247, 72183, 60946, 70124, 74193, 67024, 66004, 75224, 77289, 75244, 59892, 72142, 73187, 75235, 69099, 72174,
    68086, 68107, 61971, 72219, 75278, 68096, 72208, 69072, 73169, 67032, 69080, 78296, 66017, 67041, 70113, 71136, 76272, 59905, 72201, 62993]
  #[8517, 7621, 7750, 8265, 8392, 9539, 8522, 8394, 8393, 8260, 9030, 7616, 7865, 9790, 8263, 9791, 8259, 7877, 8902, 8136,
    7232, 8649, 8886, 7356, 7231, 7748, 8521, 9014, 8503, 8120, 9272, 8121, 7484, 7359, 8520, 8119, 9400, 7994, 9663, 8122,
    7618, 9029, 7752, 9142, 8631, 8376, 8760, 7997, 9662, 7871, 9664, 9792, 7489, 8773, 8134, 7751, 8519, 9415, 8374, 8630,
    9270, 8632, 9528, 9658, 7999, 7361, 9793, 7747, 9027, 8645, 7879, 9416, 8758, 8375, 8887, 9015, 9271, 9656, 8249, 8505,
    9145, 9273, 9529, 8890, 9786, 9659, 7740, 7360, 8000, 8257, 9537, 9282, 8003, 8643, 8133, 9285, 8390, 9286, 9160, 9288,
    8118, 8247, 8888, 8761, 9657, 8250, 8634, 8762, 9530, 7739, 8251, 8379, 8635, 8763, 9147, 9275, 9403, 9531, 9787, 8636,
    8892, 9276, 9660, 7357, 8381, 8509, 8637, 9149, 9277, 9661, 7742, 8254, 8382, 8510, 8638, 8894, 9150, 9278, 9534, 8127,
    8383, 8639, 8767, 8895, 9407, 7872, 8256, 8512, 8640, 9024, 9152, 9280, 7745, 8129, 8385, 8641, 8769, 9153, 9409, 8258,
    8770, 9026, 9538, 9666, 8515, 8899, 9411, 8004, 8516, 8644, 8389, 9413, 9032]
  #[25410, 25018, 188859, 139836, 41660, 25401, 24634, 41146, 24890, 41530, 25786, 155963, 57915, 74427, 74555, 25531, 25659, 106812, 188860, 140092,
    74684, 58428, 42172, 26172, 57405, 106685, 74045, 74173, 139837, 189117, 123709, 58301, 42045, 42173, 58685, 73790, 123070, 205118, 172478, 107070,
    123582, 156478, 58302, 25662, 25790, 303167, 352447, 41279, 106943, 123455, 74431, 41791, 42047, 42175, 122944, 106688, 106944, 90688, 58048, 25408,
    58432, 25792, 24897, 74177, 107073, 74433, 25793, 41410, 123458, 90818, 74307, 25283, 25412, 25543]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state198 : Colony := unpackColony
  #[58841, 67064, 76268, 69119, 64030, 67103, 74298, 59908, 63008, 68110, 71124, 70187, 71194, 62976, 64993, 66113, 72209, 73231, 70123, 74288,
    74231, 71185, 70113, 72184, 61936, 70086, 69075, 76272, 66052, 66085, 77287, 74199, 66993, 76274, 69138, 70103, 64050, 71104, 72165, 70089,
    71186, 60950, 70136, 77292, 72172, 69122, 74182, 62969, 69110, 68049, 68009, 70109, 73197, 67073, 67021, 74237, 73194, 74210, 68103, 67051,
    71110, 66014, 68033, 69096, 64037, 68071, 74205, 61925, 71156, 66044, 65986, 65990, 72195, 63001, 70140, 71153, 69085, 69088, 71147, 70158,
    72207, 76240, 64956, 72201, 73144, 64972, 68089, 75265, 66038, 77262, 62975, 70154, 69086, 73218, 68081, 73192, 70120, 74245, 69117, 75242,
    72166, 69115, 66037, 74241, 67056, 68113, 70074, 69135, 61930, 72219, 68073, 74193, 65053, 66032, 72225, 73199, 69130, 65021, 73212, 72192,
    71200, 73204, 68038, 68107, 61955, 77330, 70130, 63026, 64004, 69125, 72153, 75220, 67049, 76324, 67055, 72155, 71159, 70167, 71100, 74248,
    73281, 73277, 72143, 75247, 72171, 67066, 70143, 68086, 71219, 71190, 69105, 72145, 69121, 67069, 71176, 73216, 68108, 71122, 70151, 68079,
    70111, 78315, 69095, 71118, 72159, 69106, 75287, 72187, 70183, 73164, 74220, 72140, 73168, 76264, 67060, 67085, 73244, 75297, 73224, 70107,
    73227, 75275, 62999, 72182, 76233, 72176, 67053, 75257, 68064, 72245, 63962, 75226, 74227, 70126, 73211, 73202, 71163, 76279, 74255, 75303,
    70170, 73160, 68068, 71140, 75237, 72189, 60940, 69098, 73187, 66018, 64994, 74190, 76267, 74218, 60914, 72148, 71149, 73181, 71137, 74224,
    66028, 68097, 61961, 74257, 73236, 67074, 71174, 68050, 72151, 66010, 70094, 77274, 67047, 66023, 71155, 70114, 75238, 60947, 71183, 64023,
    69072, 69093, 79320, 71181, 67076, 74261, 73240, 68067, 67014, 69070, 67030, 69078, 77291, 60918, 73283, 68056, 68041, 66001, 71128, 75248,
    73265]
  #[7621, 7750, 8265, 8392, 8522, 8394, 8393, 8260, 9030, 7865, 8263, 9791, 8902, 7232, 8649, 7231, 8521, 8503, 7484, 7359,
    8520, 8119, 9663, 7752, 8631, 9664, 9792, 8134, 7751, 8519, 9415, 8630, 9270, 8632, 9528, 7999, 7361, 9793, 7879, 9416,
    9271, 9656, 7360, 8257, 8390, 9160, 9288, 8118, 8888, 9657, 7739, 7357, 7742, 8129, 9666, 8389, 8117, 9144, 7867, 7486,
    7487, 7488, 9536, 8001, 7874, 8002, 7876, 9414, 8007, 8245, 8248, 9016, 9529, 7228, 7485, 7869, 7997, 9534, 8385, 9409,
    7618, 8131, 8387, 9539, 9667, 8133, 9029, 9157, 8135, 8373, 8376, 8760, 8633, 8761, 8889, 9017, 9273, 9401, 8378, 8506,
    9018, 9146, 9274, 9402, 9530, 7227, 8507, 8891, 9019, 9787, 7996, 8252, 8380, 8508, 8764, 9020, 9148, 9404, 9660, 9788,
    7613, 8253, 8765, 8893, 9021, 9405, 9533, 9661, 7614, 8766, 9022, 9406, 7743, 8255, 8511, 9023, 9151, 9279, 7616, 7872,
    8128, 8384, 8768, 8896, 9408, 7617, 8513, 8897, 9025, 9665, 8386, 8642, 8898, 9154, 9282, 9410, 7619, 7747, 7875, 8259,
    8771, 9027, 9283, 9411, 8004, 8132, 8388, 8772, 9668, 8773, 9286, 9159, 9287]
  #[106811, 58043, 25790, 24888, 25145, 25273, 41785, 41146, 41274, 41402, 57914, 25274, 58170, 41914, 42170, 188859, 57915, 74555, 25531, 42043,
    24508, 24636, 41148, 139580, 238012, 172604, 58044, 189244, 91068, 74812, 74940, 73789, 139453, 106813, 90557, 172605, 189117, 156477, 91069, 42045,
    74941, 91453, 42429, 90174, 155838, 254270, 188862, 123454, 172734, 189246, 91070, 58430, 25918, 319551, 401599, 74047, 106943, 156223, 90815, 74559,
    58303, 74815, 58559, 122944, 139456, 24896, 156096, 123456, 74432, 25408, 58432, 25792, 24897, 90561, 139841, 107201, 25409, 25537, 25665, 24002,
    41410, 156226, 139970, 41794, 42050, 74307, 25283, 25156]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state199 : Colony := unpackColony
  #[58851, 67074, 76274, 70137, 65048, 66077, 75320, 59914, 63006, 67084, 71118, 71209, 70172, 62974, 65003, 66123, 72219, 74249, 71145, 74286,
    75249, 71183, 70111, 72182, 61934, 69060, 68053, 76270, 66046, 66091, 76261, 73173, 67003, 77296, 70160, 71121, 63028, 71102, 72171, 70087,
    72208, 59924, 70146, 77298, 72178, 68100, 75200, 62979, 70128, 68047, 68019, 70103, 73191, 67071, 67015, 74243, 72172, 73188, 69121, 66029,
    70084, 67032, 68043, 69106, 64043, 67045, 74199, 61919, 71150, 66050, 67008, 64964, 71173, 62999, 70134, 71163, 69079, 69098, 72169, 71176,
    71181, 76238, 64962, 72199, 73154, 64966, 68087, 75263, 67056, 76236, 63993, 69132, 70104, 72196, 68091, 73202, 70118, 74239, 69111, 76264,
    71140, 68093, 66031, 74251, 67066, 68123, 69052, 70153, 60908, 73241, 68083, 74191, 65059, 66042, 72235, 74217, 68108, 65015, 73218, 72202,
    71210, 73198, 69056, 69129, 60933, 78352, 71152, 62004, 63998, 69119, 72151, 75226, 67059, 76318, 68073, 73177, 72177, 71185, 71094, 74258,
    73279, 73283, 71117, 74221, 73193, 66044, 71161, 69104, 72241, 70164, 69115, 72143, 69131, 67063, 71174, 73226, 68114, 70100, 69125, 69097,
    71129, 77293, 70113, 70092, 71133, 68084, 74261, 73209, 69157, 73158, 74214, 72146, 73166, 76262, 67054, 67091, 73238, 75307, 73234, 69085,
    72205, 76297, 61973, 71156, 76231, 72174, 67047, 75267, 68062, 72251, 62940, 74204, 73205, 69100, 74233, 72180, 70141, 75253, 75273, 76321,
    71192, 73170, 68074, 71134, 75243, 72195, 60946, 68076, 74209, 67040, 63972, 73164, 77289, 73196, 61936, 72154, 71155, 73175, 71147, 74234,
    66034, 68107, 61971, 74255, 73242, 68096, 70148, 69072, 71125, 64988, 69068, 76252, 66021, 64997, 70133, 71136, 74212, 61969, 70157, 62997,
    69082, 69087, 79330, 71187, 67082, 74267, 73250, 69089, 65988, 68044, 66004, 70096, 78313, 59892, 74305, 68054, 68051, 66011, 71126, 75246,
    73275, 68032, 67025, 75217, 68065, 72161, 75233, 70121, 74224, 72185, 69137, 70177]
  #[7621, 7750, 8265, 8392, 8522, 8394, 8393, 7865, 8263, 9791, 7232, 8649, 7231, 8521, 8503, 7484, 7359, 8520, 9663, 7752,
    8631, 9664, 9792, 8134, 7751, 8519, 9415, 8630, 9270, 8632, 9528, 7999, 7361, 9793, 7879, 9416, 9271, 9656, 7360, 8257,
    8390, 9288, 8118, 7739, 7357, 8129, 8389, 8117, 9144, 7867, 7486, 7487, 9536, 8001, 9414, 8007, 8245, 9016, 7228, 7485,
    7869, 7997, 9539, 9667, 8133, 9029, 9157, 8135, 8373, 9401, 7227, 9787, 7996, 9788, 7613, 7743, 7616, 8128, 9665, 8386,
    7619, 7747, 8259, 9283, 9411, 8132, 8388, 9668, 8501, 8374, 8759, 8887, 9143, 8504, 9272, 8121, 8377, 8505, 9145, 8250,
    8634, 8762, 8890, 7355, 7995, 8251, 8635, 8763, 9147, 9275, 9403, 9659, 9915, 7740, 8124, 8636, 8892, 9276, 7741, 8381,
    8509, 8637, 9149, 9277, 9789, 8254, 8382, 8510, 8638, 8894, 9150, 9278, 7871, 8127, 8383, 8639, 8767, 8895, 9407, 7744,
    8000, 8256, 8512, 8640, 9024, 9152, 9280, 7745, 8641, 8769, 9153, 9281, 8514, 8770, 9026, 8003, 8899, 9155, 8900, 9028,
    9412, 9540, 7878, 8006, 9158, 8264]
  #[24762, 25786, 123196, 172860, 58556, 156221, 42046, 58175, 25026, 24760, 25144, 24889, 25145, 41657, 41785, 57658, 57786, 74298, 41658, 74554,
    58298, 106811, 205243, 74299, 74427, 74555, 25531, 42043, 24508, 24636, 57532, 238012, 188988, 58044, 107452, 91196, 25916, 73789, 139453, 123197,
    106941, 205501, 189245, 107453, 42045, 91325, 91453, 42429, 90174, 172222, 270654, 205246, 139838, 189118, 205630, 107454, 25790, 25918, 24383, 319551,
    417983, 74047, 106943, 156223, 90815, 58303, 91199, 58559, 122944, 139456, 24896, 156096, 123456, 90816, 41792, 58432, 25792, 41281, 106945, 139841,
    123585, 41793, 25537, 25665, 24002, 156226, 139970, 41794, 58434, 74307, 25283, 25539, 25285]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state200 : Colony := unpackColony
  #[57829, 66052, 75252, 70135, 65058, 66083, 75318, 58892, 64024, 67078, 72136, 71219, 70166, 61948, 63981, 67145, 71197, 74247, 71155, 75304,
    75259, 72201, 69085, 73200, 60908, 69066, 68047, 77288, 67064, 65069, 76255, 73167, 65981, 77306, 70158, 71119, 63034, 70076, 71149, 71105,
    72206, 59918, 69124, 76276, 71156, 68106, 75210, 61957, 70138, 67021, 66997, 69077, 74209, 66045, 68033, 75265, 72166, 73182, 69119, 66023,
    70078, 67042, 69065, 70128, 63021, 67039, 75217, 60893, 72168, 67072, 67018, 64958, 71167, 64017, 71152, 72185, 68053, 70120, 72179, 71186,
    71175, 77256, 63940, 71173, 74176, 65984, 67061, 74237, 67054, 76230, 63991, 69138, 70102, 72202, 67069, 74224, 71136, 75257, 68085, 76274,
    71146, 68087, 67049, 75273, 68088, 67101, 69058, 70151, 60914, 73239, 69105, 75209, 66081, 65020, 73257, 74215, 68102, 66033, 74240, 71180,
    70188, 72172, 69054, 69127, 60939, 78362, 71150, 62010, 62972, 68093, 73169, 76248, 68081, 75292, 68071, 73175, 72187, 71195, 72112, 73236,
    74297, 72261, 71111, 74227, 73191, 66038, 71159, 69102, 72251, 70170, 70137, 73161, 70153, 66037, 72192, 74248, 69136, 70106, 69131, 69095,
    71139, 77287, 70123, 70086, 71127, 68090, 74255, 73219, 69151, 72132, 73188, 71124, 72140, 77280, 66028, 68113, 74256, 74285, 72212, 69091,
    72199, 76307, 61967, 71162, 75205, 73192, 68065, 74245, 69080, 71229, 62946, 74210, 73211, 69106, 74243, 72174, 70147, 75247, 75283, 76319,
    71190, 72148, 69096, 72152, 74221, 73217, 59924, 68082, 74207, 67050, 63978, 73170, 77299, 73202, 61946, 71132, 72177, 74193, 70125, 73212,
    67056, 67085, 60949, 73229, 74264, 68094, 70142, 69070, 71131, 64982, 69062, 76246, 66015, 65003, 70127, 71134, 74218, 61979, 70163, 62991,
    70104, 68061, 78308, 70165, 66060, 75289, 72228, 69087, 65982, 68050, 66010, 70094, 78311, 59898, 74303, 69072, 67029, 67033, 70100, 76264,
    72253, 68030, 67035, 75227, 68075, 72171, 75243, 70131, 74222, 72195, 69147, 70187, 75232, 67008, 64993, 70112, 76256, 63993, 73241, 71208]
  #[7621, 8392, 8522, 8394, 8393, 7865, 8263, 9791, 7232, 8649, 7231, 8521, 8503, 7484, 7359, 8520, 9663, 7752, 9664, 9792,
    8134, 7751, 8519, 8630, 9270, 7361, 9793, 7879, 9416, 9271, 9656, 7360, 8257, 8390, 8118, 7357, 8129, 8389, 8117, 7487,
    9536, 8001, 9414, 8007, 8245, 9016, 7228, 7485, 7869, 7997, 9667, 8133, 9157, 8135, 8373, 9401, 7227, 9787, 9788, 7743,
    8128, 9665, 7619, 7747, 9411, 8388, 9668, 8501, 8374, 8759, 9143, 9272, 8121, 8377, 7355, 7995, 9659, 9915, 7740, 8127,
    7744, 8000, 7745, 8003, 8900, 9028, 9412, 8006, 9158, 8264, 8502, 8886, 8375, 8120, 8248, 8376, 8760, 9400, 8633, 8761,
    8889, 9017, 9273, 9529, 8378, 8506, 9018, 9146, 9274, 9402, 8123, 8379, 8507, 8891, 9019, 9531, 7356, 8252, 8380, 8508,
    8764, 9020, 9148, 9404, 9532, 9916, 8125, 8253, 8765, 8893, 9021, 9405, 9533, 9661, 7742, 8126, 8766, 9022, 9406, 9534,
    9662, 8255, 8511, 9023, 9151, 9279, 7872, 8384, 8768, 8896, 9408, 7489, 8385, 8513, 8897, 9025, 9409, 9537, 7490, 7618,
    7746, 7874, 8642, 8898, 9154, 9282, 9794, 7875, 8131, 8515, 8771, 9027, 8644, 8772, 9156, 8005, 8261, 8901, 9285, 9413,
    9030, 9031, 9159, 9160]
  #[42172, 172604, 24631, 25144, 24761, 24889, 25017, 25145, 41657, 41785, 25785, 24762, 74042, 74170, 74298, 58042, 74554, 74682, 25786, 24635,
    106811, 221627, 74299, 90811, 74555, 25531, 42043, 25915, 24636, 57532, 123196, 238012, 74428, 172860, 123836, 107580, 26044, 26172, 24381, 73789,
    155837, 123197, 106941, 172605, 221885, 205629, 107453, 58429, 91325, 91453, 42429, 106558, 188606, 287038, 221630, 156222, 221886, 205630, 107454, 58430,
    25790, 25918, 319551, 434367, 90431, 106943, 172607, 107199, 58175, 74687, 91199, 58559, 122944, 139456, 24896, 172480, 123456, 90816, 58176, 74816,
    25792, 41281, 106945, 156225, 123585, 58177, 25537, 42049, 24002, 25026, 172610, 139970, 41794, 25538, 58434, 74307, 25283, 25795, 25157]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state201 : Colony := unpackColony
  #[57835, 66046, 75258, 69109, 64036, 65061, 74292, 58898, 64022, 66052, 72134, 70197, 71184, 61954, 63987, 67143, 71191, 75265, 70133, 75302,
    74237, 72199, 69079, 73210, 60902, 70088, 69065, 77286, 67074, 65075, 75229, 74185, 65975, 78328, 71176, 70093, 64056, 70082, 71155, 71115,
    71180, 58892, 69118, 76282, 71150, 69128, 76232, 61963, 69116, 67027, 67003, 69071, 74219, 66051, 68043, 75263, 71140, 74200, 70137, 64997,
    69052, 68064, 69063, 70126, 63015, 66013, 75215, 60887, 72166, 67070, 68040, 65976, 72185, 64027, 71162, 72183, 68059, 70118, 73201, 72208,
    70149, 77266, 63934, 71179, 74174, 65982, 67055, 74243, 68072, 77248, 65009, 70160, 71120, 73224, 67063, 74234, 71146, 75267, 68079, 77296,
    72168, 69105, 67059, 75271, 68086, 67095, 68036, 69125, 59892, 72213, 69115, 75207, 66091, 65026, 73255, 75233, 69120, 66043, 74250, 71186,
    70182, 72178, 70072, 70145, 59917, 77340, 70124, 63032, 62966, 68099, 73167, 76246, 68091, 75298, 67045, 72149, 73209, 70173, 72122, 73242,
    74307, 72255, 72129, 73205, 72165, 67056, 72177, 70120, 73273, 71192, 70147, 73171, 70163, 66031, 72202, 74258, 69134, 69084, 68109, 70113,
    70117, 78305, 71145, 69060, 72145, 69112, 75273, 72197, 70169, 72138, 73194, 71118, 72146, 77290, 66034, 68123, 74254, 74291, 72206, 68069,
    73217, 75285, 60941, 70140, 75211, 73202, 68063, 74239, 69090, 71223, 61924, 73188, 74233, 68084, 73221, 71148, 71169, 74221, 74261, 77337,
    70164, 72154, 69106, 72150, 74215, 73227, 59930, 67060, 75225, 66028, 65000, 74192, 78321, 72180, 62968, 71138, 72175, 74191, 70131, 73218,
    67066, 67091, 60955, 73223, 74274, 67068, 71160, 68044, 72153, 66000, 70080, 77264, 67033, 66025, 69101, 70108, 73196, 63001, 69141, 64009,
    70114, 68067, 78314, 70159, 66066, 75287, 72234, 70105, 67000, 69072, 64988, 69068, 77285, 60920, 75321, 69082, 67035, 67031, 70094, 76262,
    72259, 67004, 68057, 74205, 67053, 73193, 76265, 71153, 75240, 71173, 68125, 69165, 75230, 67006, 65003, 70110, 76254, 64003, 73251, 71206,
    67017, 68049, 70096, 75217, 71129, 73176, 66017, 63977, 74224, 75249, 76273, 60945, 73233, 75289, 70184]
  #[7621, 8392, 8522, 8394, 7865, 8263, 9791, 7232, 8649, 7231, 8521, 7484, 7359, 8520, 7752, 9664, 9792, 8134, 8519, 8630,
    9270, 9793, 9416, 9271, 9656, 7360, 8390, 8118, 7357, 8129, 8389, 8117, 9536, 8001, 8007, 8245, 7485, 7869, 9667, 8135,
    8373, 7227, 9787, 8128, 9665, 7619, 8388, 9668, 8501, 9143, 8121, 7355, 7995, 9659, 9915, 7740, 8000, 8900, 9412, 8006,
    9158, 8264, 8502, 8886, 8375, 8120, 9273, 9529, 8123, 7356, 9916, 7742, 8126, 7872, 9537, 7746, 7874, 9794, 7875, 8131,
    8515, 9027, 8644, 8772, 9156, 8005, 8261, 9030, 9159, 9160, 9014, 8119, 8247, 8631, 7992, 8504, 8632, 8888, 9528, 8505,
    9145, 9657, 8122, 8634, 8762, 8890, 9530, 7611, 8251, 8635, 8763, 9147, 9275, 9403, 7868, 8124, 8636, 8892, 9276, 9660,
    7613, 8381, 8509, 8637, 9149, 9277, 7614, 7998, 8254, 8382, 8510, 8638, 8894, 9150, 9278, 7871, 7999, 8383, 8639, 8767,
    8895, 9407, 8256, 8512, 8640, 9024, 9152, 9280, 7617, 7873, 8641, 8769, 9153, 9281, 8002, 8514, 8770, 9026, 9410, 9538,
    8387, 8643, 8899, 9155, 9283, 9539, 9795, 8132, 8260, 7877, 8773, 8902, 8903, 9287, 9032]
  #[57658, 57914, 74427, 42046, 24631, 24759, 25016, 25144, 25400, 41273, 41401, 41529, 58041, 41785, 25785, 24762, 90554, 58042, 107322, 74682,
    24635, 106811, 221627, 90683, 90939, 58427, 25787, 25915, 57532, 139580, 238012, 205372, 74428, 189244, 123836, 107580, 42172, 42428, 26172, 24509,
    90173, 155837, 139581, 106941, 172605, 238269, 222013, 123837, 58429, 91325, 91453, 42429, 106558, 221374, 287038, 238014, 156222, 221886, 238398, 123838,
    335935, 434367, 90431, 123327, 188991, 107199, 58175, 91071, 107583, 74943, 139328, 139456, 24896, 188864, 123456, 90816, 58176, 25536, 74816, 25792,
    41281, 106945, 156225, 139969, 58177, 41921, 42049, 25026, 188994, 156354, 58178, 74818, 74307, 25283, 26051, 25670]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state202 : Colony := unpackColony
  #[56813, 67064, 76280, 69115, 64030, 65067, 74286, 57876, 62996, 66058, 73152, 70191, 71194, 60932, 65009, 66117, 72209, 75275, 70127, 74276,
    74231, 71173, 68053, 72188, 61920, 70098, 69075, 76260, 66052, 66097, 75235, 74183, 66993, 78326, 71186, 70087, 64054, 69060, 72177, 70093,
    71174, 58886, 68092, 75260, 72168, 69126, 76230, 60941, 69122, 66005, 68025, 70089, 75241, 67073, 69065, 74237, 71146, 74198, 70135, 65003,
    69058, 68074, 68037, 71144, 64033, 66019, 76233, 61905, 73184, 66044, 68038, 65974, 72195, 63005, 72184, 73201, 67037, 71136, 73199, 72206,
    70143, 76244, 64952, 70157, 73148, 64956, 66029, 75265, 68070, 77246, 65007, 70158, 71118, 73222, 66037, 73212, 70124, 74245, 67053, 77306,
    72178, 69103, 68081, 76289, 67060, 68113, 68042, 69131, 59886, 72219, 70137, 76225, 67113, 66048, 72229, 75243, 69118, 65021, 75272, 70164,
    69156, 71156, 70082, 70155, 59911, 77346, 70118, 63042, 63984, 69121, 72141, 75220, 67069, 76320, 67039, 72143, 73219, 70167, 71100, 74264,
    73285, 73273, 72139, 73211, 72159, 67054, 72187, 70130, 73271, 71190, 69125, 72149, 71185, 67049, 71180, 73236, 68108, 69090, 68103, 70123,
    70111, 78315, 71155, 69066, 72155, 69110, 75283, 72203, 70179, 71116, 74216, 72136, 71124, 76268, 67056, 69145, 73228, 73269, 73224, 68063,
    73215, 75291, 60947, 70146, 74189, 74224, 69081, 75257, 70112, 70197, 61930, 73182, 74243, 68090, 73227, 71142, 71179, 74227, 74255, 77335,
    70170, 71132, 70128, 73168, 73189, 74249, 58908, 67066, 75223, 66022, 65010, 74202, 78331, 72174, 62966, 72160, 73193, 73165, 69109, 74240,
    68088, 66069, 61977, 72197, 73252, 67074, 71158, 68050, 72163, 66010, 70090, 77274, 67043, 66035, 69107, 70114, 73202, 62999, 69135, 64007,
    69092, 67045, 77292, 69133, 65044, 74261, 71212, 70103, 66998, 69070, 64994, 69062, 77291, 60930, 75331, 70104, 66013, 68049, 71112, 77280,
    73281, 67010, 68067, 74211, 67059, 73191, 76275, 71151, 75250, 71167, 68131, 69159, 74204, 65980, 63981, 69084, 77272, 65025, 74273, 70180,
    67027, 68059, 70094, 75227, 71139, 73174, 66027, 63987, 74222, 75259, 76283, 60955, 73243, 75299, 70182, 67001, 72128, 75208, 76248, 78304,
    69136, 77337, 74288]
  #[7621, 8522, 8394, 7865, 8263, 7232, 8649, 7231, 8521, 7484, 7359, 8520, 7752, 9664, 9792, 8519, 8630, 9270, 9793, 9416,
    7360, 8390, 8118, 7357, 8129, 8389, 8117, 9536, 8245, 7485, 7869, 8135, 8373, 7227, 9787, 9665, 8388, 9668, 8501, 9143,
    8121, 7355, 7995, 9659, 9915, 8006, 9158, 8264, 8502, 8886, 8120, 7356, 9916, 7742, 7872, 9537, 7746, 7874, 9794, 8131,
    9027, 8644, 8005, 9030, 9160, 9014, 8119, 7992, 8888, 9528, 9657, 8122, 7611, 7868, 7613, 7614, 7999, 7873, 8514, 9538,
    8387, 8643, 9283, 9539, 9795, 8260, 7877, 8903, 9287, 8246, 7991, 8759, 9015, 8760, 9016, 9400, 8377, 8633, 8761, 8889,
    9017, 9401, 7610, 8250, 8378, 8506, 9018, 9146, 9274, 9402, 9658, 8379, 8507, 8891, 9019, 9531, 7612, 8252, 8380, 8508,
    8764, 9020, 9148, 9404, 9532, 9788, 7229, 7997, 8125, 8253, 8765, 8893, 9021, 9405, 9533, 9661, 9789, 7486, 7870, 8766,
    9022, 9406, 9534, 9662, 9790, 7615, 8255, 8511, 9023, 9151, 9279, 9535, 7744, 8384, 8768, 8896, 9408, 7361, 7489, 7745,
    8513, 8897, 9025, 9409, 7362, 7618, 8258, 8386, 8642, 8898, 9154, 9282, 7491, 8003, 8771, 9411, 7876, 8004, 9284, 8645,
    9029, 8774, 9286, 7879, 9031, 9415, 9288]
  #[24758, 24631, 24888, 25016, 41528, 25912, 41273, 57785, 74297, 58041, 58169, 24762, 74042, 90554, 74298, 58042, 107322, 74682, 25786, 41019,
    106811, 238011, 107067, 74427, 90939, 58427, 25787, 24636, 57532, 155964, 238012, 205372, 90812, 205628, 140220, 107580, 42172, 42428, 24509, 90173,
    172221, 139581, 106941, 188989, 254653, 222013, 123837, 58429, 91325, 91453, 58813, 24382, 24510, 106558, 237758, 287038, 254398, 172606, 238270, 254782,
    140222, 58430, 335935, 450751, 90431, 139711, 188991, 107199, 74559, 107455, 107583, 91327, 25919, 139328, 155840, 24896, 221632, 123456, 107200, 58176,
    41920, 91200, 25792, 41281, 106945, 172609, 156353, 74561, 58305, 42049, 25793, 24258, 205378, 172738, 58178, 74818, 74307, 25283, 25028, 25156,
    25668]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state203 : Colony := unpackColony
  #[56807, 67074, 76278, 68093, 63004, 64045, 75304, 57870, 63002, 65036, 73162, 71209, 70172, 60926, 65019, 66123, 72219, 76297, 69101, 74282,
    75249, 71179, 68059, 72194, 61930, 69076, 68053, 76266, 66046, 66107, 76257, 75201, 67003, 77300, 72208, 69061, 63028, 69054, 72175, 70099,
    70148, 57860, 68098, 75254, 72166, 70144, 75204, 60935, 68100, 66011, 68035, 70087, 75239, 67071, 69063, 74243, 72168, 73172, 69109, 66025,
    68036, 67052, 68031, 71142, 64031, 67041, 76243, 61915, 73182, 66050, 69056, 64948, 71173, 62999, 72182, 73211, 67043, 71146, 74217, 71180,
    71161, 76238, 64950, 70151, 73154, 64962, 66035, 75263, 67044, 78264, 63981, 71176, 70092, 74240, 66031, 73218, 70130, 74239, 67047, 76284,
    73200, 70121, 68091, 76287, 67054, 68111, 67020, 68109, 58860, 73241, 70147, 76223, 67111, 66058, 72223, 76265, 70136, 65015, 75270, 70158,
    69162, 71150, 71104, 69133, 60929, 78368, 69092, 62020, 63994, 69131, 72147, 75226, 67063, 76330, 66013, 71117, 72197, 71185, 71094, 74262,
    73291, 73283, 73161, 74233, 71133, 68072, 73209, 71152, 72245, 70164, 69119, 72155, 71183, 67059, 71186, 73242, 68114, 68068, 69121, 71145,
    71129, 79337, 70133, 70088, 73177, 70128, 74261, 73225, 69157, 71122, 74226, 72134, 71118, 76274, 67066, 69143, 73222, 73275, 73234, 67037,
    72189, 76313, 61969, 71168, 74183, 74234, 69091, 75267, 70110, 70203, 60908, 74200, 73221, 69112, 72205, 72160, 72201, 73205, 75273, 78353,
    71192, 71138, 70126, 73166, 73195, 74259, 58902, 66044, 74197, 64996, 63988, 73180, 77309, 71148, 61940, 72158, 73203, 73159, 69103, 74250,
    68086, 66075, 61987, 72191, 73246, 68096, 72176, 69072, 73185, 64988, 71112, 78296, 68065, 65013, 68085, 71136, 72180, 61973, 70153, 65025,
    69086, 67051, 77298, 69127, 65038, 74267, 71206, 71121, 68016, 68044, 63972, 70080, 78313, 59908, 76353, 70114, 66007, 68047, 71110, 77290,
    73279, 65988, 69089, 73189, 66037, 72165, 77297, 70125, 76272, 72185, 67109, 68133, 74198, 65974, 63987, 69078, 77270, 65035, 74271, 70174,
    68049, 69081, 69068, 74205, 70117, 72148, 67049, 62965, 75240, 74237, 77305, 59933, 72221, 74277, 71200, 67011, 72126, 75206, 76246, 78302,
    69134, 77347, 74286, 66992, 65976, 76225, 72137, 67025, 75217, 66017, 74208, 77280, 65001, 70176]
  #[7621, 8522, 8394, 7865, 8263, 7232, 8649, 7231, 8521, 7484, 7359, 8520, 7752, 9664, 9792, 8519, 8630, 9270, 9793, 8390,
    8118, 7357, 8129, 8117, 8245, 7869, 8135, 8373, 7227, 9787, 9665, 8388, 8501, 8121, 7355, 7995, 9915, 8502, 8886, 8120,
    7356, 9916, 7742, 7872, 9537, 7746, 9794, 8131, 8005, 9030, 9014, 7992, 8888, 9657, 8122, 7611, 7868, 7613, 7614, 7999,
    7873, 9538, 8387, 9539, 9795, 8260, 7877, 8903, 9287, 7991, 8759, 9015, 9400, 8377, 7610, 9658, 7612, 7229, 7486, 9662,
    7615, 7744, 7361, 7489, 7745, 7362, 8386, 7491, 7876, 8645, 9029, 7879, 9031, 9415, 9288, 8374, 8247, 8375, 8503, 8887,
    9655, 8376, 8504, 8632, 9144, 9272, 8505, 9145, 9273, 9529, 7738, 8634, 8762, 8890, 9530, 8251, 8635, 8763, 9147, 9275,
    9403, 7740, 8124, 8636, 8892, 9276, 9660, 7101, 7741, 8381, 8509, 8637, 9149, 9277, 7998, 8126, 8254, 8382, 8510, 8638,
    8894, 9150, 9278, 8127, 8383, 8639, 8767, 8895, 9407, 9663, 9791, 7488, 7616, 8000, 8128, 8256, 8512, 8640, 9024, 9152,
    9280, 7617, 8257, 8641, 8769, 9153, 9281, 7234, 8130, 8770, 9026, 9410, 9666, 7363, 7619, 7747, 7875, 8899, 9155, 9667,
    8516, 8772, 9028, 9156, 9412, 9540, 8133, 8773, 8901, 9285, 8262, 9159, 7880]
  #[41785, 91196, 26044, 41272, 41400, 57912, 25528, 25784, 57657, 57785, 74297, 74425, 25529, 74042, 90554, 74298, 74426, 123706, 74682, 25658,
    25914, 41019, 106811, 254395, 107067, 74427, 107323, 25531, 74811, 25787, 73916, 172348, 254396, 221756, 90812, 222012, 140220, 42172, 90173, 204989,
    139581, 106941, 205373, 271037, 238397, 123837, 58429, 91325, 107837, 58813, 40766, 24510, 106558, 237758, 303422, 254398, 188990, 238270, 254782, 156606,
    58430, 25790, 26046, 335935, 467135, 90431, 156095, 188991, 107199, 74559, 107455, 123967, 91327, 42303, 139328, 155840, 24896, 221632, 156224, 123584,
    74560, 58304, 107584, 42176, 24513, 41281, 123329, 188993, 189121, 74561, 58305, 42049, 25793, 24258, 205378, 189122, 58178, 91202, 74307, 25283,
    25539, 25028, 25668]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state204 : Colony := unpackColony
  #[57825, 66052, 77296, 68087, 63010, 64051, 75314, 58888, 64024, 65042, 74184, 71207, 70166, 59900, 66041, 65101, 71197, 76295, 69107, 75304,
    75259, 70157, 67037, 73216, 62952, 69082, 68047, 75244, 67064, 67129, 76267, 75199, 68025, 77306, 72206, 69067, 63022, 70072, 73193, 71121,
    70142, 57866, 69120, 76272, 73184, 70154, 75210, 59909, 68106, 67033, 69057, 71105, 76257, 66045, 68037, 75265, 72178, 73166, 69115, 66035,
    68042, 67058, 67005, 70116, 65049, 67051, 77265, 60893, 72156, 67072, 69054, 64954, 71167, 64017, 73200, 72189, 66021, 70124, 74215, 71174,
    71159, 75212, 63924, 71169, 74176, 65984, 67057, 74237, 67038, 78274, 63975, 71186, 70086, 74238, 67049, 74240, 69108, 75257, 68065, 76278,
    73198, 70131, 67069, 77305, 66028, 69129, 67026, 68103, 58866, 73239, 69125, 77241, 66085, 67080, 73241, 76275, 70134, 63989, 76288, 69132,
    70184, 72168, 71102, 69139, 60927, 78378, 69098, 62026, 65016, 70153, 71125, 76248, 66037, 75308, 66019, 71111, 72203, 71195, 70068, 75280,
    72269, 72261, 73159, 74243, 71127, 68070, 73219, 71150, 72251, 70170, 68093, 71133, 72201, 68081, 70164, 74264, 67092, 68062, 69119, 71155,
    71139, 79347, 70127, 70098, 73175, 70138, 74255, 73223, 69151, 72144, 75248, 73152, 72136, 75252, 68088, 70161, 72196, 74297, 72212, 67031,
    72183, 76311, 61967, 71178, 73157, 73212, 70113, 74245, 69084, 69181, 60914, 74198, 73227, 69110, 72199, 72170, 72211, 73211, 75283, 78351,
    71190, 72160, 71144, 72140, 74217, 73237, 57876, 66038, 74191, 65002, 63994, 73186, 77315, 71142, 61946, 73176, 74225, 72133, 68077, 75272,
    67060, 65053, 60965, 73209, 72220, 68094, 72186, 69070, 73195, 64982, 71122, 78294, 68075, 65019, 68091, 71134, 72174, 61979, 70151, 65023,
    68060, 68073, 78320, 68101, 64012, 73245, 72224, 71119, 68014, 68050, 63966, 70090, 78323, 59914, 76363, 69092, 67025, 67021, 70084, 76268,
    72253, 65982, 69087, 73183, 66043, 72159, 77295, 70119, 76282, 72195, 67115, 68139, 75216, 66992, 65009, 68052, 76244, 66057, 75289, 71192,
    68059, 69079, 69062, 74211, 70111, 72142, 67047, 62959, 75250, 74231, 77303, 59939, 72215, 74271, 71210, 68033, 71100, 74180, 75220, 77276,
    68108, 76325, 73260, 66990, 65974, 76235, 72147, 67035, 75227, 66027, 74206, 77278, 65011, 70174, 77281, 75201, 66009, 75232, 65033, 62992,
    74256, 69152, 74272]
  #[7621, 8522, 8394, 7865, 8649, 7231, 8521, 7484, 7359, 8520, 9664, 9792, 8519, 8630, 9270, 9793, 8390, 8117, 8245, 7869,
    8135, 8373, 7227, 9665, 8501, 8121, 7355, 7995, 9915, 7356, 9916, 7872, 8131, 9014, 7992, 9657, 8122, 7611, 7868, 7614,
    7873, 9538, 8387, 9795, 8260, 7877, 8903, 9287, 7991, 8759, 7610, 7612, 7229, 7486, 7744, 7361, 7489, 7745, 8386, 7876,
    9029, 7879, 9031, 9415, 9288, 8887, 9655, 9273, 7738, 7740, 7101, 9791, 8000, 7617, 7234, 8130, 9410, 9666, 7363, 7619,
    7747, 9667, 9028, 9156, 9412, 9540, 8133, 8773, 8262, 7880, 8246, 8631, 9527, 9783, 8248, 8760, 9016, 9528, 8633, 8761,
    8889, 9017, 8250, 8378, 8506, 9018, 9146, 9274, 9402, 7739, 8123, 8379, 8507, 8891, 9019, 7100, 7996, 8252, 8380, 8508,
    8764, 9020, 9148, 9404, 9532, 7997, 8125, 8253, 8765, 8893, 9021, 9405, 9533, 9661, 9789, 9917, 7870, 8766, 9022, 9406,
    9534, 8255, 8511, 9023, 9151, 9279, 9535, 8384, 8768, 8896, 9408, 7233, 8513, 8897, 9025, 9409, 7874, 8514, 8642, 8898,
    9154, 9282, 8003, 8259, 8771, 9027, 9283, 7748, 8644, 8900, 9284, 9668, 9796, 9413, 9541, 7878, 8775, 9160, 9544, 8265,
    9161]
  #[24635, 25788, 74818, 41272, 57784, 57912, 41912, 74041, 74169, 74297, 74425, 41785, 25529, 25657, 24762, 74042, 90554, 74298, 90810, 140090,
    74682, 25658, 25914, 24763, 123195, 270779, 107067, 90811, 123707, 41915, 74811, 25787, 73916, 188732, 254396, 238140, 107196, 222012, 140220, 91196,
    24253, 106557, 204989, 139581, 106941, 221757, 271037, 238397, 140221, 58429, 91325, 124221, 58813, 40766, 24510, 122942, 254142, 303422, 270782, 205374,
    238270, 271166, 156606, 58430, 25790, 25918, 42430, 26174, 24511, 335935, 483519, 123199, 156095, 188991, 107199, 90943, 123839, 140351, 91327, 42303,
    26047, 139328, 155840, 24896, 238016, 156224, 139968, 90944, 74688, 123968, 42176, 25920, 41281, 139713, 205377, 189121, 90945, 58305, 42049, 25793,
    221762, 189122, 74562, 25794, 74307, 41667, 25539, 25667]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state205 : Colony := unpackColony
  #[57835, 66046, 77306, 69105, 64032, 63029, 74292, 58886, 64022, 66064, 74182, 70181, 71184, 59894, 66039, 65095, 71191, 77313, 68085, 75302,
    74237, 70151, 67043, 73226, 62950, 68060, 69065, 75250, 67074, 67139, 77289, 76217, 68035, 76284, 71180, 70089, 61996, 70070, 73203, 71131,
    71160, 58888, 69130, 76270, 73182, 69132, 74188, 59903, 69128, 67031, 69067, 71115, 76255, 66051, 68031, 75263, 73200, 74184, 68093, 65013,
    67020, 66036, 66999, 70122, 65047, 66029, 77275, 60899, 72162, 67070, 68028, 63932, 72185, 64027, 73210, 72195, 66027, 70130, 75233, 70148,
    72177, 75206, 63918, 71167, 74186, 65982, 67067, 74243, 66012, 77252, 62949, 72208, 69060, 73212, 67059, 74250, 69102, 75267, 68063, 75252,
    74216, 71153, 67063, 77315, 66034, 69139, 68048, 69121, 57844, 72213, 69119, 77239, 66091, 67090, 73251, 77297, 69108, 63983, 76298, 69126,
    70182, 72166, 70076, 70161, 61945, 77356, 68076, 61004, 65026, 70163, 71119, 76258, 66031, 75314, 67041, 72129, 73225, 70173, 70062, 75278,
    72263, 72255, 74177, 73221, 72145, 67044, 72197, 70124, 73273, 71192, 68099, 71139, 72199, 68091, 70158, 74262, 67098, 67036, 70137, 70133,
    70117, 78325, 69101, 69076, 72149, 69116, 75273, 74241, 70169, 72142, 75246, 73162, 72134, 75258, 68086, 70171, 72190, 74295, 72206, 66005,
    71157, 75285, 60941, 72200, 73151, 73218, 70111, 74239, 69078, 69175, 61936, 73172, 72205, 70128, 73217, 73192, 71189, 74233, 76305, 77325,
    70164, 72158, 71142, 72146, 74227, 73243, 57882, 67056, 73165, 66024, 62972, 74208, 78337, 72160, 60924, 73186, 74235, 72139, 68071, 75270,
    67054, 65059, 60959, 73207, 72226, 67068, 73208, 68044, 72173, 63956, 70100, 79312, 67053, 63997, 69113, 70108, 71148, 63001, 69125, 66041,
    68066, 68083, 78330, 68095, 64006, 73239, 72222, 70093, 66988, 69072, 62940, 71112, 77301, 60936, 75341, 69086, 67023, 67015, 70090, 76274,
    72259, 67000, 70105, 74201, 67065, 71133, 76269, 69093, 77304, 71173, 66093, 67117, 75214, 67002, 65019, 68058, 76238, 66067, 75299, 71202,
    69081, 70097, 70080, 73189, 71129, 71116, 66021, 61933, 76272, 75249, 78321, 58917, 73233, 73245, 70188, 68043, 71106, 74174, 75226, 77270,
    68114, 76331, 73254, 65964, 64948, 75213, 73169, 68057, 74205, 67049, 75224, 78296, 63989, 69148, 77291, 75211, 66019, 75230, 65043, 62990,
    74254, 69150, 74270, 73152, 71120, 74193, 76240, 62953, 76288, 68105]
  #[7621, 8522, 8394, 7865, 8649, 7231, 8521, 7484, 7359, 8520, 9792, 8519, 8630, 9270, 8390, 8117, 8245, 8135, 7227, 9665,
    8121, 7355, 9915, 7356, 9916, 7872, 9014, 7992, 9657, 7868, 7873, 8387, 9795, 8903, 7991, 7610, 7612, 7229, 7486, 7744,
    9029, 7879, 9415, 9288, 7738, 7740, 7101, 9791, 8000, 7617, 9666, 7363, 7619, 9667, 9156, 9412, 8133, 8262, 7880, 9527,
    9783, 9528, 8250, 7739, 8123, 7100, 7997, 9789, 9917, 7870, 8514, 8259, 7748, 9668, 9796, 9541, 7878, 8775, 9160, 9544,
    8265, 9161, 7990, 8374, 8758, 8119, 8247, 8375, 8503, 9399, 8504, 8632, 8888, 9144, 9272, 9400, 9784, 8377, 8505, 9145,
    9401, 9529, 8634, 8762, 8890, 9530, 9658, 9786, 8251, 8635, 8763, 9147, 9275, 9403, 9531, 9659, 7228, 8636, 8892, 9276,
    9660, 8381, 8509, 8637, 9149, 9277, 7358, 7998, 8126, 8254, 8382, 8510, 8638, 8894, 9150, 9278, 9662, 9790, 9918, 7487,
    7615, 7743, 7999, 8127, 8383, 8639, 8767, 8895, 9407, 9663, 7488, 8256, 8512, 8640, 9024, 9152, 9280, 9536, 8001, 8129,
    8257, 8385, 8641, 8769, 9153, 9281, 8002, 8770, 9026, 8643, 8899, 9155, 9411, 7492, 7620, 8389, 8517, 8901, 9157, 9797,
    8006, 9414, 8391, 8647, 9032, 7753, 8137, 9033, 9545]
  #[25528, 74426, 24897, 24887, 41272, 57784, 57912, 25400, 25656, 24761, 90425, 74169, 90681, 107193, 58169, 41913, 25657, 25785, 24762, 74042,
    90554, 90682, 156474, 91066, 24635, 24763, 155963, 287163, 123451, 90811, 123707, 41915, 74811, 25787, 24252, 90300, 205116, 254396, 238140, 123580,
    222012, 156604, 91196, 25788, 122941, 221373, 139581, 123325, 221757, 271037, 238397, 140221, 58429, 91325, 140605, 58813, 40766, 24510, 139326, 270526,
    319806, 287166, 221758, 238270, 271166, 172990, 58430, 42174, 25918, 42430, 26174, 24511, 352319, 516287, 123199, 172479, 188991, 123583, 107327, 123839,
    140351, 107711, 42303, 26047, 139328, 155840, 24896, 254400, 172608, 139968, 90944, 91072, 123968, 58560, 24001, 139713, 205377, 189121, 107329, 74689,
    42049, 42177, 24642, 238146, 205506, 90946, 74818, 25794, 74307, 41667, 25539, 25667, 25156, 25540, 25796, 25670]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state206 : Colony := unpackColony
  #[58857, 67064, 78328, 69103, 64042, 63035, 74286, 59904, 62996, 66074, 73156, 70175, 71194, 58868, 65013, 66113, 72209, 77323, 68091, 74276,
    74231, 71169, 66021, 74248, 61924, 68054, 69075, 74228, 66052, 66117, 77299, 76215, 69057, 76278, 71174, 70099, 61990, 69044, 74225, 70109,
    71158, 58898, 70152, 77288, 72156, 69138, 74182, 58877, 69126, 68049, 68045, 70093, 75229, 67073, 67005, 74237, 73198, 74194, 68087, 65019,
    67026, 66042, 65973, 69100, 66065, 66023, 78297, 61921, 71140, 66044, 68034, 63938, 72195, 63005, 72188, 73217, 65005, 69108, 75243, 70142,
    72187, 74180, 64936, 70141, 73164, 64956, 68089, 75265, 66018, 77246, 62955, 72206, 69066, 73206, 68081, 75272, 68076, 74245, 69081, 75246,
    74214, 71151, 66037, 76293, 67056, 68117, 68058, 69119, 57838, 72219, 68093, 78257, 65069, 66068, 74273, 77295, 69114, 62957, 75276, 68100,
    71200, 73184, 70070, 70159, 61943, 77350, 68082, 60998, 64004, 71185, 72137, 75236, 67049, 76336, 67051, 72139, 73223, 70167, 71080, 76296,
    71237, 73273, 74175, 73227, 72155, 67038, 72203, 70118, 73283, 71190, 69121, 72161, 71173, 67069, 69132, 75280, 68120, 67030, 70135, 70127,
    70111, 78331, 69107, 69082, 72143, 69122, 75283, 74239, 70179, 73160, 76264, 74184, 73152, 76280, 67060, 69149, 73208, 75313, 73224, 66011,
    71163, 75279, 60947, 72210, 74169, 74240, 69085, 75257, 68052, 70193, 61946, 73166, 72199, 70138, 73215, 73190, 71183, 74243, 76315, 77331,
    70170, 73176, 70116, 71124, 75249, 74265, 56860, 67054, 73171, 66034, 62966, 74206, 78335, 72170, 60930, 72164, 73213, 71117, 69089, 76288,
    66028, 64037, 59933, 72181, 71204, 67074, 73218, 68050, 72167, 63950, 70106, 79322, 67059, 64003, 69111, 70114, 71142, 63011, 69131, 66051,
    67044, 69105, 79352, 69113, 62980, 74257, 73240, 70087, 66982, 69070, 62934, 71122, 77307, 60934, 75335, 68060, 65997, 68033, 69068, 75252,
    73281, 66998, 70103, 74199, 67063, 71127, 76263, 69099, 77302, 71167, 66087, 67123, 74188, 68024, 66041, 67036, 75212, 65045, 76321, 70180,
    69079, 70095, 70090, 73183, 71139, 71110, 66015, 61927, 76282, 75259, 78319, 58911, 73243, 73251, 70182, 69065, 72128, 75192, 76248, 76244,
    69136, 77353, 72228, 65970, 64942, 75219, 73179, 68067, 74211, 67047, 75222, 78306, 63995, 69154, 76269, 76233, 64997, 74204, 64021, 61964,
    73228, 68124, 75288, 73150, 71118, 74203, 76238, 62963, 76286, 68115, 68104, 67017, 72144, 71128, 62945, 74217, 63985, 78321, 70144, 60937,
    75297, 74288]
  #[7621, 8522, 8394, 7865, 8649, 7231, 8521, 7484, 7359, 8520, 8519, 8630, 9270, 8390, 8117, 8135, 7227, 8121, 7355, 9915,
    7356, 9916, 7872, 9014, 7992, 9657, 9795, 8903, 7610, 7744, 9029, 7879, 9415, 9288, 7738, 7740, 7101, 9666, 7363, 9667,
    8133, 8262, 7880, 9783, 9528, 7739, 8123, 7100, 9789, 9917, 7870, 8259, 7748, 9668, 9796, 8775, 9160, 9544, 8265, 9161,
    7990, 8119, 9399, 9784, 9786, 7228, 9660, 7358, 9918, 7488, 8001, 8129, 8257, 8385, 9411, 7492, 7620, 8517, 8901, 9157,
    9797, 8006, 8391, 8647, 7753, 8137, 9033, 9545, 7989, 8373, 8757, 8118, 9654, 8759, 9143, 9271, 8376, 8760, 9016, 9656,
    8633, 8761, 8889, 9017, 9273, 7994, 8378, 8506, 9018, 9146, 9274, 9914, 7867, 8379, 8507, 8891, 9019, 9787, 8252, 8380,
    8508, 8764, 9020, 9148, 9404, 9532, 7741, 7869, 8253, 8765, 8893, 9021, 9405, 9533, 9661, 7230, 7742, 8766, 9022, 9406,
    9534, 7871, 8255, 8511, 9023, 9151, 9279, 9535, 7360, 8128, 8384, 8768, 8896, 9408, 9664, 7361, 8513, 8897, 9025, 9409,
    9537, 8130, 8258, 8386, 8642, 8898, 9154, 9282, 9410, 9538, 7235, 7875, 8003, 8771, 9027, 9283, 7364, 8004, 8132, 8772,
    8900, 9028, 7749, 8261, 8773, 9669, 8646, 9286, 9031, 9159, 8136, 8392, 7625, 9417]
  #[140090, 74427, 42045, 24382, 156224, 24630, 24887, 57656, 57784, 57912, 25400, 25528, 25656, 90425, 90553, 107065, 123577, 58169, 41913, 25657,
    25785, 25913, 24762, 90426, 90554, 90682, 90810, 91066, 25658, 25786, 24635, 24763, 155963, 303547, 139835, 140091, 58299, 91195, 25787, 24124,
    24636, 106684, 205116, 254396, 238140, 139964, 238396, 156604, 107580, 25788, 122941, 237757, 139581, 139709, 221757, 271037, 238397, 140221, 107709, 156989,
    75197, 24254, 24510, 155710, 303294, 336190, 303550, 221758, 238270, 271166, 172990, 74814, 58558, 25918, 58814, 24511, 368703, 532671, 123199, 188863,
    205375, 123583, 123711, 140223, 140351, 107711, 42303, 26047, 26175, 24384, 155712, 172224, 24896, 270784, 156352, 90944, 107456, 140352, 58560, 25920,
    156097, 221761, 189121, 123713, 91073, 42049, 58561, 41026, 238146, 221890, 107330, 74818, 42178, 90691, 41667, 41923, 25667, 41540, 25540, 25668]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state207 : Colony := unpackColony
  #[58867, 67074, 78338, 70121, 63020, 64057, 75304, 59902, 62990, 67096, 73150, 69149, 70172, 58874, 65007, 66123, 72219, 76301, 69113, 74270,
    75249, 71167, 66027, 74258, 61930, 67028, 68053, 74222, 66046, 66111, 76277, 77233, 69067, 75252, 70148, 69077, 60964, 69050, 74235, 70103,
    72176, 57876, 70162, 77286, 72162, 70160, 75200, 58883, 70144, 68047, 68039, 70099, 75223, 67071, 66999, 74243, 74216, 75216, 69105, 63997,
    68048, 67064, 65967, 69094, 66063, 64997, 78295, 61919, 71134, 66050, 67012, 64960, 71173, 63011, 72194, 73227, 64999, 69102, 76265, 71160,
    73209, 74174, 64934, 70135, 73158, 64962, 68087, 75263, 67040, 78264, 63977, 71180, 70088, 74224, 68091, 75270, 68070, 74239, 69091, 74220,
    75232, 70125, 66031, 76287, 67066, 68111, 69080, 70137, 58856, 73241, 68099, 78267, 65075, 66074, 74283, 76269, 68092, 62963, 75282, 68094,
    71198, 73182, 71088, 71177, 60917, 76324, 67060, 62016, 63998, 71183, 72135, 75242, 67059, 76346, 66029, 73161, 74241, 71185, 71090, 76294,
    71231, 73271, 73149, 72205, 73177, 66012, 73225, 69092, 74305, 70164, 69131, 72159, 71179, 67063, 69126, 75278, 68130, 66004, 69109, 69101,
    71129, 77309, 68085, 68060, 71117, 68100, 76305, 73213, 71201, 73170, 76262, 74182, 73162, 76278, 67054, 69143, 73206, 75323, 73234, 64989,
    70141, 74253, 59925, 71188, 74167, 74250, 69079, 75267, 68058, 70203, 60924, 74184, 73217, 69116, 72189, 72164, 70157, 73221, 75293, 78353,
    71192, 73186, 70122, 71118, 75247, 74263, 56854, 68072, 74193, 65012, 61940, 75224, 79353, 73192, 59908, 72170, 73219, 71123, 69099, 76298,
    66034, 64043, 59927, 72187, 71210, 68096, 72196, 69072, 71141, 64968, 69084, 80344, 66037, 62981, 70129, 71136, 72160, 61989, 68109, 65029,
    67050, 69115, 79362, 69123, 62986, 74255, 73250, 69061, 68000, 68044, 63952, 70100, 76285, 61952, 76353, 68066, 65991, 68043, 69074, 75258,
    73279, 68016, 71121, 73173, 68081, 72145, 75237, 68077, 78320, 72185, 67105, 68145, 74194, 68034, 66039, 67042, 75206, 65051, 76331, 70186,
    70097, 69069, 71112, 74201, 70117, 72128, 67033, 60901, 77304, 74237, 77293, 57885, 72221, 72229, 69156, 69063, 72126, 75190, 76258, 76238,
    69134, 77351, 72234, 64948, 63916, 74197, 72157, 69089, 73189, 66021, 76240, 77284, 62973, 68132, 76275, 76243, 64991, 74198, 64015, 61958,
    73222, 68118, 75286, 72124, 70092, 73181, 77256, 63985, 75260, 67093, 68102, 67027, 72142, 71126, 62955, 74227, 63995, 78331, 70142, 60947,
    75307, 74286, 65968, 68024, 70081, 75208, 70104, 61921, 74208, 71145, 71152, 77296, 65016, 64000, 66065, 72208, 70177, 74272]
  #[7621, 8522, 8394, 7865, 8649, 7231, 8521, 7484, 8520, 8519, 9270, 8135, 7227, 8121, 7355, 7356, 9916, 9014, 9657, 9795,
    8903, 7610, 7744, 9029, 9415, 9288, 7738, 7101, 9667, 8262, 7880, 9783, 9528, 7739, 8123, 7100, 9917, 9796, 8775, 9544,
    8265, 9161, 7990, 9784, 9786, 7228, 9660, 9918, 8001, 8129, 8257, 8385, 7492, 7620, 8517, 8901, 9157, 9797, 8006, 8391,
    8647, 7753, 8137, 9033, 9545, 7989, 8373, 8757, 8118, 9654, 8759, 8376, 9656, 7994, 9914, 7867, 7741, 7230, 7871, 7360,
    8128, 9664, 7361, 8386, 9154, 9538, 7235, 8003, 7364, 8132, 7749, 8261, 8773, 8646, 9031, 8136, 8392, 7625, 9417, 8372,
    8885, 8246, 8374, 8758, 9526, 9782, 8375, 8503, 9655, 8504, 8632, 8888, 9144, 9272, 7993, 8249, 8377, 8505, 9145, 9401,
    9529, 7866, 8634, 8762, 8890, 9402, 9530, 8251, 8635, 8763, 9147, 9275, 9403, 9531, 7868, 8124, 8636, 8892, 9276, 9788,
    7229, 7357, 8125, 8381, 8509, 8637, 9149, 9277, 7998, 8126, 8254, 8382, 8510, 8638, 8894, 9150, 9278, 9662, 9790, 7743,
    7999, 8127, 8383, 8639, 8767, 8895, 9407, 9663, 9791, 9919, 7616, 8000, 8256, 8512, 8640, 9024, 9152, 9280, 9536, 7617,
    7745, 8641, 8769, 9153, 9281, 9665, 7362, 7618, 7874, 8002, 8514, 8770, 9026, 7107, 7491, 8515, 8643, 8899, 9155, 9539,
    7876, 8260, 8644, 9156, 9284, 9412, 9540, 8005, 9285, 8774, 9414, 9542, 7624, 8264, 8904, 9416]
  #[41528, 123451, 91196, 254653, 221886, 42430, 24642, 90946, 25156, 25527, 26167, 74040, 57784, 41784, 25528, 25656, 106809, 90553, 107065, 139961,
    58169, 58297, 25657, 25913, 41146, 106810, 123322, 107066, 107194, 140090, 107450, 58426, 42170, 25914, 24635, 24763, 155963, 303547, 90811, 140091,
    74683, 91195, 25787, 24636, 106684, 205116, 287164, 238140, 156348, 238396, 172988, 42172, 122941, 237757, 155965, 156093, 238141, 238397, 140221, 42045,
    124093, 156989, 75197, 24254, 24382, 24510, 172094, 319678, 336190, 303550, 221758, 271166, 172990, 91198, 74942, 42302, 24383, 368703, 549055, 139583,
    205247, 221759, 139967, 123711, 140223, 140351, 124095, 42303, 42431, 26175, 155712, 172224, 41280, 287168, 156224, 156352, 90944, 123840, 140352, 74944,
    25920, 172481, 221761, 205505, 123713, 91073, 58433, 58561, 25921, 238146, 238274, 91202, 42178, 90691, 41667, 41923, 25667, 25540, 25669, 25797]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state208 : Colony := unpackColony
  #[57845, 66052, 77316, 70131, 63014, 64067, 75314, 60920, 64008, 67106, 74168, 69155, 70166, 57852, 63981, 67145, 71197, 76295, 69111, 75288,
    75259, 70141, 65005, 73236, 62952, 67022, 68047, 73196, 67064, 67129, 76271, 77231, 68045, 75246, 70142, 69083, 60970, 68028, 73213, 69077,
    72186, 57870, 71184, 76260, 71140, 70158, 75210, 59905, 70154, 67021, 67013, 71121, 74197, 66045, 65973, 75265, 74214, 75214, 69103, 64003,
    68058, 67062, 66985, 68068, 65037, 65003, 77269, 60893, 72152, 67072, 67018, 64970, 71167, 64033, 73216, 74249, 63973, 68076, 76275, 71158,
    73219, 75192, 65952, 71153, 72132, 63940, 67061, 74237, 67050, 78262, 63987, 71174, 70098, 74222, 67069, 76288, 69088, 75257, 70113, 74226,
    75242, 70119, 67049, 77305, 68088, 69129, 69078, 70135, 58854, 73239, 69121, 79289, 64053, 65052, 75305, 76263, 68086, 61941, 74260, 69112,
    70172, 72156, 71098, 71187, 60911, 76330, 67066, 62026, 62972, 72201, 73153, 74220, 68081, 75324, 66023, 73159, 74239, 71195, 70068, 75268,
    70205, 74289, 73143, 72199, 73175, 66018, 73223, 69098, 74303, 70170, 70153, 73177, 70157, 66037, 68100, 76296, 67108, 65998, 69115, 69107,
    71139, 77315, 68091, 68054, 71111, 68106, 76303, 73207, 71211, 72148, 77280, 73156, 74184, 77296, 66028, 70161, 72180, 76345, 74256, 64995,
    70147, 74259, 59919, 71182, 73141, 75272, 68053, 74245, 67036, 71225, 60918, 74194, 73215, 69122, 72183, 72158, 70163, 73227, 75287, 78363,
    71190, 72164, 69100, 72136, 76265, 75281, 57872, 68070, 74203, 65018, 61934, 75222, 79351, 73190, 59902, 71148, 74241, 72145, 70121, 75276,
    67056, 65065, 60945, 71165, 72232, 68094, 72202, 69070, 71147, 64966, 69090, 80354, 66043, 62975, 70139, 71134, 72170, 61983, 68103, 65035,
    68072, 70137, 78340, 70145, 61964, 73229, 74272, 69067, 68010, 68050, 63950, 70106, 76279, 61950, 76351, 67044, 67009, 69065, 70096, 76280,
    74297, 68026, 71119, 73167, 68079, 72155, 75231, 68083, 78318, 72195, 67115, 68155, 73172, 69056, 65013, 66020, 76224, 64029, 75309, 71208,
    70095, 69063, 71122, 74199, 70111, 72138, 67043, 60895, 77302, 74231, 77287, 57891, 72215, 72223, 69162, 68037, 73144, 76208, 75236, 75212,
    68108, 78369, 73256, 64954, 63922, 74191, 72151, 69087, 73183, 66015, 76238, 77290, 62979, 68126, 75253, 77265, 63965, 75216, 62989, 60932,
    72196, 67092, 76304, 72118, 70086, 73187, 77254, 63983, 75266, 67099, 67076, 66005, 73160, 70100, 61933, 75249, 65017, 79353, 69116, 61969,
    74285, 73260, 65966, 68022, 70091, 75206, 70102, 61931, 74206, 71155, 71150, 77294, 65014, 63998, 66075, 72206, 70187, 74270, 66064, 70176,
    78265, 74177, 67024, 76241, 62960, 78329, 73241, 73249]
  #[7621, 8522, 8394, 7865, 8649, 7231, 8521, 7484, 8520, 8519, 8135, 7227, 7355, 7356, 9916, 9014, 9795, 7610, 7738, 7101,
    9667, 8262, 7880, 9528, 7100, 9917, 9796, 9161, 7990, 9784, 7228, 9918, 8129, 8385, 7492, 8517, 9157, 9797, 8006, 8391,
    8647, 7753, 8137, 9033, 9545, 8373, 8757, 8759, 9656, 9914, 7867, 7230, 9664, 7361, 8003, 7364, 8132, 7749, 8261, 8646,
    9031, 8136, 8392, 7625, 9417, 8372, 8885, 8758, 9526, 9782, 8375, 9655, 8888, 7993, 8249, 8377, 7866, 9531, 7868, 9788,
    7229, 7743, 7616, 7617, 7745, 9665, 7362, 7874, 8002, 7107, 7491, 8515, 9539, 8260, 9412, 8774, 9414, 9542, 7624, 8264,
    8904, 9416, 8116, 8500, 8245, 8502, 8886, 9398, 8631, 9015, 9143, 9271, 8120, 8248, 8760, 9016, 9400, 8633, 8761, 8889,
    9017, 9273, 8250, 8378, 8506, 9018, 9146, 9274, 8379, 8507, 8891, 9019, 10043, 7612, 7740, 8252, 8380, 8508, 8764, 9020,
    9148, 9404, 9532, 7869, 7997, 8253, 8765, 8893, 9021, 9405, 9533, 9661, 7358, 7614, 7742, 7870, 8766, 9022, 9406, 9534,
    7359, 7487, 7615, 8255, 8511, 9023, 9151, 9279, 9535, 7488, 7872, 8384, 8768, 8896, 9408, 9792, 9920, 7873, 8513, 8897,
    9025, 9409, 9537, 7106, 7234, 7490, 8258, 8642, 8898, 9282, 9410, 9794, 8131, 8259, 8387, 8771, 9027, 9283, 9411, 7748,
    8388, 8516, 8772, 8900, 9028, 9668, 7877, 9413, 9541, 8134, 8518, 9158, 8007, 8263, 9159, 9543, 7752]
  #[24762, 25539, 25527, 74040, 74168, 41528, 41784, 41912, 24761, 106809, 106937, 107065, 139961, 58169, 74681, 42041, 25913, 123194, 139706, 107066,
    123578, 156474, 123834, 74810, 42170, 24635, 24763, 155963, 303547, 139835, 90811, 156475, 74683, 107579, 25787, 41020, 123068, 205116, 287164, 238140,
    172732, 238396, 189372, 91196, 42172, 25916, 26044, 24125, 122941, 254141, 172349, 172477, 238141, 271037, 238397, 140221, 42045, 124093, 156989, 75197,
    24382, 40894, 172094, 336062, 352574, 303550, 221758, 238270, 287550, 172990, 107582, 74942, 42302, 42430, 24255, 24383, 24511, 368703, 565439, 155967,
    221631, 238143, 139967, 123711, 140223, 140351, 124095, 42303, 42431, 155712, 172224, 57664, 303552, 156224, 156352, 107328, 140224, 140352, 91328, 42304,
    26048, 172481, 254529, 205505, 140097, 91073, 58433, 58561, 42305, 254530, 254658, 90946, 25538, 107586, 42178, 90691, 41667, 25667, 25285, 25669,
    25797]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state209 : Colony := unpackColony
  #[57851, 66046, 77322, 71153, 64032, 63045, 76336, 60918, 64018, 68128, 74166, 68133, 71184, 57858, 63987, 67155, 71191, 77313, 70129, 75286,
    74237, 70135, 64999, 73230, 62950, 65996, 69065, 73190, 67074, 67127, 75245, 78249, 68039, 74220, 71160, 68061, 61992, 68022, 73219, 69071,
    73208, 58888, 71182, 76266, 71134, 71176, 74188, 59903, 69132, 67027, 67007, 71131, 74203, 66051, 65967, 75263, 75232, 76232, 70121, 62981,
    69080, 68080, 66983, 68074, 65043, 63981, 77263, 60887, 72150, 67070, 68040, 63948, 72185, 64043, 73226, 74259, 63967, 68070, 77297, 72176,
    72197, 75202, 65962, 71163, 72138, 63934, 67055, 74243, 66028, 77236, 62965, 70148, 69076, 75240, 67063, 76298, 69098, 75267, 70111, 73204,
    76264, 69093, 67059, 77315, 68086, 69139, 70096, 69109, 57828, 74257, 69131, 79299, 64059, 65058, 75303, 75237, 69104, 61947, 74266, 69122,
    70178, 72162, 70076, 72209, 61929, 77352, 66044, 63048, 62966, 72199, 73163, 74214, 68091, 75318, 64997, 74177, 73213, 70173, 70074, 75274,
    70199, 74299, 74161, 73217, 72149, 67040, 74241, 68076, 75321, 71192, 70163, 73187, 70151, 66031, 68094, 76294, 67114, 64972, 68093, 68085,
    70117, 78337, 69113, 67028, 70085, 69128, 75277, 74225, 70189, 72154, 77290, 73150, 74182, 77306, 66034, 70171, 72186, 76343, 74254, 63973,
    71169, 75281, 60937, 70156, 73135, 75270, 68059, 74239, 67042, 71235, 59892, 75216, 72189, 68100, 71157, 71132, 69141, 72205, 74261, 79385,
    70164, 72170, 69094, 72134, 76263, 75279, 57870, 67044, 73181, 63996, 62952, 76240, 78325, 72164, 58876, 71154, 74251, 72143, 70119, 75282,
    67066, 65075, 60955, 71159, 72242, 67068, 73224, 68044, 72169, 63940, 68068, 79332, 67065, 63993, 69117, 70108, 73192, 63001, 69121, 66057,
    68082, 70147, 78346, 70143, 61970, 73223, 74282, 70089, 66988, 69072, 62924, 69084, 75253, 60924, 75325, 67050, 67019, 69063, 70106, 76278,
    74307, 67004, 70093, 74185, 69097, 73177, 76249, 67061, 79336, 71173, 66093, 69177, 73178, 69066, 65007, 66026, 76222, 64035, 75315, 71218,
    69069, 70081, 70100, 73173, 71129, 73160, 68065, 61913, 78320, 75249, 78305, 56869, 73233, 71197, 68140, 68031, 73142, 76206, 75242, 75206,
    68114, 78367, 73254, 63932, 64944, 73165, 71125, 70105, 74201, 67033, 77256, 78312, 64001, 67100, 75259, 77275, 63959, 75226, 62995, 60938,
    72190, 67086, 76314, 71092, 69060, 74209, 76228, 62957, 76288, 68121, 67082, 66011, 73170, 70094, 61927, 75247, 65027, 79363, 69110, 61979,
    74279, 73266, 64940, 66996, 71113, 74180, 71120, 60909, 75224, 70133, 70124, 76268, 66032, 65016, 67097, 71180, 69165, 73244, 66062, 70174,
    78275, 74187, 67022, 76251, 62958, 78339, 73251, 73259, 73152, 68049, 74193, 66017, 71136, 77280, 71145, 65008, 62968, 76281, 71208, 75305]
  #[8522, 8394, 7865, 8649, 8521, 7484, 8520, 8135, 7227, 7355, 9916, 7610, 7738, 7101, 9667, 8262, 7880, 7100, 9917, 9161,
    9784, 7228, 8385, 7492, 8517, 9797, 8647, 8137, 9033, 9545, 8757, 8759, 9914, 7867, 7361, 7364, 8132, 7749, 8261, 8646,
    9031, 8136, 8392, 7625, 9417, 8372, 8885, 8375, 9655, 7866, 9531, 7868, 9788, 7229, 7617, 9665, 7362, 7874, 8002, 7107,
    7491, 9539, 8260, 9412, 8774, 9542, 7624, 8264, 8904, 9416, 8116, 8500, 8886, 9398, 8631, 9015, 8248, 10043, 7612, 7740,
    7358, 7359, 9920, 7106, 7490, 8642, 9794, 7748, 8516, 8900, 9028, 9668, 7877, 8134, 8518, 9158, 8007, 8263, 9159, 7752,
    8244, 8501, 9653, 8246, 9142, 8119, 8503, 8887, 9399, 9783, 9911, 7992, 8376, 8504, 8632, 9144, 9272, 8121, 8505, 9145,
    9401, 9529, 8634, 8762, 8890, 9402, 9530, 9658, 7611, 7995, 8251, 8635, 8763, 9147, 9275, 9403, 7996, 8124, 8636, 8892,
    9276, 9660, 10044, 7613, 7741, 8125, 8381, 8509, 8637, 9149, 9277, 9789, 7998, 8126, 8254, 8382, 8510, 8638, 8894, 9150,
    9278, 9662, 7871, 7999, 8127, 8383, 8639, 8767, 8895, 9407, 9663, 9791, 9919, 8000, 8256, 8512, 8640, 9024, 9152, 9280,
    9536, 7233, 7489, 8001, 8641, 8769, 9153, 9281, 7618, 7746, 8386, 8770, 9026, 9154, 9538, 7747, 8899, 9155, 7236, 7876,
    8004, 8644, 9156, 9284, 8133, 8389, 8645, 8773, 8901, 9029, 9285, 9286, 8775, 8903, 9287, 9415, 8008, 8393]
  #[25528, 106810, 58426, 24636, 156348, 254653, 24510, 25919, 24629, 25654, 24759, 25527, 74040, 90552, 41528, 41784, 25656, 41145, 106809, 123321,
    123449, 139961, 74553, 91065, 58425, 25913, 26041, 41146, 139706, 107066, 139962, 172858, 140218, 42170, 24635, 24763, 155963, 303547, 172603, 123579,
    156475, 91067, 107579, 25787, 123068, 221500, 303548, 238140, 238396, 205756, 107580, 58556, 25916, 24125, 24253, 139325, 270525, 172349, 188861, 254525,
    254781, 140221, 42045, 156861, 156989, 75197, 24254, 24382, 172094, 336062, 368958, 319934, 221758, 254654, 287550, 172990, 107582, 74942, 42302, 42430,
    26174, 40767, 24511, 368703, 581823, 172351, 221631, 238143, 156351, 156479, 156607, 140351, 124095, 42431, 155712, 172224, 57664, 319936, 172608, 156352,
    107328, 140224, 140352, 107712, 42304, 26048, 24001, 24641, 188865, 254529, 205505, 140097, 91073, 74817, 74945, 42305, 270914, 271042, 90946, 25538,
    107586, 58562, 24771, 107075, 58051, 25539, 25667, 24388, 24900, 25540, 25669, 25798, 25926]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state210 : Colony := unpackColony
  #[56829, 67064, 78344, 71151, 64030, 63051, 76334, 61936, 65040, 68126, 75184, 68139, 71194, 56836, 65009, 68177, 72209, 77323, 70139, 76304,
    74231, 71153, 63973, 72204, 61924, 65990, 69075, 74208, 66052, 68145, 75239, 78259, 67013, 74226, 71158, 68055, 61990, 69040, 74241, 70089,
    73218, 58886, 72200, 75244, 72152, 71186, 74182, 60921, 69138, 66005, 65981, 70109, 75225, 67073, 66985, 74237, 75242, 76230, 70131, 62975,
    69078, 68078, 65957, 69096, 64021, 63975, 78281, 59861, 73168, 66044, 68038, 63942, 72195, 63021, 74248, 73237, 62941, 69088, 77295, 72186,
    72203, 74180, 64940, 72185, 71116, 64952, 66029, 75265, 66022, 77230, 62959, 70142, 69082, 75250, 66037, 75276, 70120, 74245, 69085, 73210,
    76274, 69099, 68081, 76293, 67060, 70161, 70094, 69115, 57834, 74267, 70153, 78277, 65081, 66080, 74277, 75231, 69102, 60925, 73244, 70144,
    69156, 71140, 70082, 72207, 61927, 77362, 66038, 63058, 63984, 71173, 74185, 73188, 67069, 76336, 65003, 74175, 73207, 70167, 71096, 74252,
    69173, 75321, 74171, 73215, 72143, 67050, 74239, 68082, 75319, 71190, 71185, 72165, 71169, 67049, 69112, 75268, 68136, 64978, 68087, 68091,
    70111, 78347, 69111, 67022, 70079, 69126, 75271, 74223, 70195, 71132, 76268, 74168, 73156, 78328, 67056, 69149, 71164, 75317, 73228, 63979,
    71179, 75291, 60935, 70162, 74153, 76288, 67037, 75257, 66020, 72257, 59886, 75214, 72183, 68106, 71163, 71126, 69147, 72199, 74255, 79395,
    70170, 71148, 68068, 73152, 77281, 76297, 56844, 67038, 73187, 64002, 62962, 76238, 78319, 72158, 58882, 72176, 75273, 73161, 71137, 74260,
    68088, 66097, 59933, 70133, 71220, 67074, 73222, 68050, 72179, 63946, 68062, 79338, 67063, 63991, 69123, 70114, 73190, 63011, 69119, 66067,
    69104, 69125, 77324, 69117, 62992, 72197, 75304, 70099, 66982, 69070, 62930, 69090, 75247, 60918, 75331, 68072, 65997, 68037, 71128, 77296,
    73285, 67010, 70087, 74195, 69095, 73175, 76247, 67067, 79334, 71167, 66099, 69175, 74200, 68044, 63981, 65004, 77240, 65057, 74293, 70196,
    69063, 70091, 70106, 73167, 71139, 73158, 68075, 61923, 78330, 75259, 78303, 56863, 73231, 71203, 68146, 67005, 72116, 77224, 74220, 76224,
    67092, 79385, 72228, 63926, 64954, 73171, 71131, 70103, 74199, 67043, 77266, 78310, 63999, 67094, 76281, 76253, 64977, 76248, 64017, 61960,
    73208, 66060, 77336, 71098, 69066, 74207, 76222, 62951, 76286, 68131, 68104, 67033, 72148, 71112, 60901, 76265, 64005, 80385, 68084, 63001,
    73253, 74288, 64934, 66990, 71123, 74186, 71118, 60915, 75222, 70127, 70118, 76262, 66030, 65014, 67107, 71174, 69171, 73250, 67080, 71192,
    79297, 73165, 68040, 77273, 63976, 77317, 74273, 72237, 73150, 68059, 74203, 66027, 71134, 77278, 71155, 65006, 62966, 76291, 71206, 75315,
    65960, 74160, 72128, 77256, 67024, 66009, 73177, 61929, 72168, 73193, 78320, 65017, 77305, 68097, 60937, 69129, 75280, 67096, 64033, 74281]
  #[8522, 8649, 8521, 7484, 8520, 8135, 7227, 7355, 7738, 7101, 9667, 8262, 7100, 9161, 7492, 9797, 8137, 9033, 9545, 8757,
    9914, 7867, 7364, 8646, 9031, 8136, 8392, 7625, 9417, 8885, 9655, 7866, 7229, 7362, 7107, 7491, 8260, 7624, 8264, 9416,
    8116, 8500, 9398, 8631, 9015, 8248, 10043, 7612, 7358, 7106, 7490, 9794, 7748, 8900, 9028, 9668, 7877, 8518, 8263, 9159,
    7752, 8244, 8501, 9653, 8246, 8119, 8887, 9399, 9783, 9911, 8376, 9401, 9658, 7611, 10044, 9791, 9919, 7489, 8001, 7618,
    8386, 9538, 7236, 7876, 8644, 8133, 9029, 9286, 8775, 8903, 8008, 8393, 8117, 8245, 8373, 9141, 9525, 9781, 8118, 8374,
    8502, 9270, 9654, 7991, 9143, 9527, 8760, 9016, 9400, 9528, 9912, 7993, 8249, 8377, 8633, 8761, 8889, 9017, 9273, 9657,
    7994, 8378, 8506, 9018, 9146, 9274, 7739, 8379, 8507, 8891, 9019, 9659, 8252, 8380, 8508, 8764, 9020, 9148, 9404, 9532,
    7869, 7997, 8253, 8765, 8893, 9021, 9405, 9533, 9661, 7486, 7614, 7870, 8766, 9022, 9406, 9534, 9790, 7231, 7487, 7615,
    7743, 8255, 8511, 9023, 9151, 9279, 9535, 7232, 7872, 8128, 8384, 8768, 8896, 9408, 9664, 9792, 8257, 8897, 9025, 9409,
    9537, 9793, 8130, 8514, 8898, 9282, 9410, 7619, 7875, 8387, 8515, 8771, 9283, 9795, 9923, 7108, 8772, 8005, 9157, 9413,
    9669, 8390, 8902, 9030, 9414, 9288, 7881]
  #[25400, 24762, 74683, 238397, 123837, 26047, 41280, 172481, 42178, 24757, 24759, 25527, 25655, 24760, 90424, 90552, 57912, 25528, 25656, 41145,
    106809, 123321, 139833, 139961, 74553, 91065, 74809, 25913, 24506, 123194, 156090, 107066, 156346, 172858, 156602, 58426, 42170, 41147, 172347, 319931,
    188987, 139963, 156475, 123963, 25787, 25915, 26043, 24124, 24636, 123068, 221500, 319932, 238140, 172732, 238396, 222140, 107580, 58556, 25916, 24253,
    24381, 24509, 155709, 286909, 188733, 205245, 270909, 271037, 58429, 173245, 173373, 75197, 23998, 24254, 40766, 40894, 188478, 352446, 401726, 336318,
    221758, 271038, 303934, 172990, 123966, 74942, 42302, 42430, 40767, 368703, 598207, 188735, 238015, 254527, 172735, 172863, 172991, 140351, 124095, 42303,
    24384, 155712, 188608, 336320, 172608, 172736, 107328, 140224, 140352, 124096, 58688, 26048, 24641, 254529, 205505, 172865, 107457, 91201, 91329, 42305,
    26049, 26177, 287298, 287426, 90946, 25538, 107586, 107075, 58051, 25539, 25667, 24900, 25284, 41924, 24901, 24902, 25158, 25670, 25798, 25926]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state211 : Colony := unpackColony
  #[56823, 67074, 78342, 70125, 65048, 64073, 77352, 61946, 65038, 67100, 75182, 67117, 70172, 56830, 65019, 68175, 72219, 76301, 69117, 76302,
    75249, 71163, 63967, 72210, 61918, 64964, 68053, 74218, 66046, 68143, 74213, 77237, 67019, 73204, 72176, 67029, 60964, 69050, 74251, 70087,
    72196, 59904, 72198, 75250, 72150, 72208, 75200, 60919, 68116, 65999, 65975, 70103, 75235, 67071, 66983, 74243, 76264, 75204, 71153, 63993,
    70096, 69096, 65963, 69106, 64015, 64993, 78291, 59855, 73166, 66050, 69056, 64960, 71173, 63027, 74258, 73231, 62947, 69098, 76269, 73208,
    73225, 74174, 64946, 72183, 71122, 64950, 66035, 75263, 64996, 76204, 61933, 71160, 68060, 76272, 66031, 75282, 70118, 74239, 69079, 74232,
    77296, 68077, 68091, 76287, 67054, 70171, 69068, 68093, 58856, 75289, 70163, 78271, 65079, 66078, 74271, 76249, 70120, 60931, 73238, 70142,
    69162, 71134, 71104, 71181, 62945, 76340, 67056, 62036, 63994, 71179, 74183, 73194, 67063, 76346, 63981, 75193, 74225, 71185, 71094, 74246,
    69179, 75331, 73149, 72189, 71117, 66028, 73213, 67060, 74293, 70164, 71183, 72171, 71167, 67059, 69122, 75274, 68146, 63956, 69105, 69113,
    71129, 79369, 70129, 65996, 71097, 70144, 74245, 75241, 69173, 71138, 76274, 74178, 73150, 78326, 67066, 69143, 71158, 75323, 73222, 65001,
    72201, 74269, 61953, 69140, 74163, 76298, 67043, 75267, 66026, 72267, 60904, 74188, 71157, 67084, 70141, 72144, 68125, 73217, 75273, 78373,
    71192, 71154, 68074, 73162, 77291, 76295, 56838, 66012, 74209, 62980, 63984, 77256, 79337, 71132, 57860, 72174, 75271, 73171, 71147, 74266,
    68086, 66095, 59939, 70139, 71226, 68096, 74240, 69072, 73201, 64968, 67036, 78316, 68081, 65009, 68101, 71136, 72164, 64033, 70137, 65045,
    69114, 69119, 77318, 69111, 63002, 72191, 75302, 69077, 68000, 68044, 63952, 68068, 74221, 59892, 76353, 68082, 66003, 68031, 71126, 77306,
    73279, 68032, 69061, 75217, 70113, 72149, 77265, 66045, 80352, 72185, 67121, 68149, 74210, 68038, 63987, 64998, 77238, 65067, 74299, 70190,
    70081, 71113, 69084, 74185, 70117, 74176, 67053, 60901, 79352, 74237, 79321, 55837, 74249, 72225, 69168, 66999, 72110, 77222, 74214, 76222,
    67098, 79383, 72234, 64944, 65976, 74193, 72153, 71121, 73173, 68065, 78288, 79328, 65017, 66068, 76279, 76247, 64987, 76258, 64027, 61970,
    73206, 66066, 77334, 72120, 70088, 75225, 75196, 63969, 75260, 67109, 68114, 67031, 72154, 71110, 60907, 76263, 63999, 80395, 68078, 62999,
    73247, 74286, 63908, 65964, 70101, 75208, 70092, 61937, 76240, 69101, 69092, 75236, 65004, 66032, 66085, 70148, 70193, 72228, 67090, 71202,
    79295, 73159, 68050, 77271, 63974, 77323, 74283, 72243, 72124, 69081, 73181, 67049, 70108, 76252, 70133, 66024, 61940, 75269, 70180, 76337,
    65958, 74158, 72126, 77254, 67022, 66019, 73187, 61939, 72166, 73203, 78318, 65027, 77315, 68107, 60947, 69139, 75278, 67094, 64043, 74291,
    72129, 69128, 66985, 67000, 67009, 72137, 76232, 64976, 74200, 77273, 61920, 62953, 62961, 64000, 66057, 70152, 78345, 68128, 73248, 75313]
  #[8649, 8521, 7484, 8520, 7227, 7355, 7738, 7101, 7100, 9161, 7492, 9797, 8137, 9033, 9545, 8757, 9914, 7364, 9031, 8136,
    8392, 7625, 9417, 8885, 7362, 7624, 8264, 8500, 8631, 9015, 10043, 7358, 7106, 7490, 9794, 9668, 8263, 9159, 7752, 8501,
    8246, 9399, 9783, 9911, 7611, 10044, 9919, 7489, 8001, 7618, 7236, 8133, 8775, 8903, 8008, 8393, 9141, 9525, 9781, 8118,
    8374, 8502, 9654, 7991, 9400, 7994, 7739, 7486, 7231, 7487, 7743, 7232, 7872, 8128, 9792, 8514, 7619, 9795, 7108, 8772,
    8005, 9157, 9669, 8390, 9030, 9288, 8372, 9269, 7990, 8630, 9014, 9782, 8247, 8375, 8759, 9271, 7992, 8504, 8632, 9144,
    9272, 9784, 8505, 9145, 9529, 9785, 7482, 8122, 8250, 8634, 8762, 8890, 9402, 9530, 8251, 8635, 8763, 9147, 9275, 9403,
    9531, 9787, 7740, 7868, 7996, 8636, 8892, 9276, 9660, 9788, 9916, 7485, 7741, 8125, 8381, 8509, 8637, 9149, 9277, 9789,
    9917, 7742, 7998, 8126, 8254, 8382, 8510, 8638, 8894, 9150, 9278, 9662, 7103, 7871, 7999, 8127, 8383, 8639, 8767, 8895,
    9407, 9663, 7104, 7360, 7616, 8000, 8256, 8512, 8640, 9024, 9152, 9280, 9536, 10048, 7105, 7617, 7745, 8385, 8513, 8641,
    8769, 9153, 9281, 9665, 7874, 8002, 8258, 8642, 8770, 9026, 9154, 8003, 8643, 8899, 9155, 9411, 8004, 8132, 8388, 8516,
    9156, 9284, 9924, 8517, 9285, 9541, 8774, 9542, 9670, 9415, 9032, 9160, 7882]
  #[156097, 58169, 107579, 238145, 25540, 24629, 26038, 41911, 25655, 25783, 90424, 106936, 57912, 25528, 42040, 24633, 57529, 106809, 123321, 139833,
    139961, 91065, 91193, 24762, 139578, 172474, 123450, 172730, 189242, 156602, 58426, 42170, 25914, 26170, 41147, 172347, 336315, 188987, 156347, 172859,
    74683, 25787, 42299, 24380, 24508, 24636, 123068, 237884, 319932, 254524, 172732, 238396, 222140, 140348, 74940, 42300, 23997, 24381, 40893, 172093,
    303293, 205117, 221629, 287293, 271037, 254781, 123837, 74813, 173245, 189757, 75197, 23998, 24126, 57150, 40894, 204862, 385214, 418110, 352702, 221758,
    303806, 320318, 205758, 123966, 91326, 58686, 42430, 57151, 385087, 614591, 188735, 254399, 270911, 189119, 172863, 189375, 156735, 140479, 42303, 26047,
    155712, 188608, 57664, 336320, 172608, 172736, 107328, 156608, 173120, 124096, 58688, 42432, 205505, 172865, 107457, 91201, 107713, 58689, 26049, 25026,
    303682, 287426, 90946, 25538, 107586, 42178, 123459, 58051, 25539, 42051, 25284, 25412, 24901, 25669, 41286, 25030, 25158, 25670, 42310]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state212 : Colony := unpackColony
  #[57841, 66052, 77316, 70119, 65058, 64083, 77350, 62968, 66056, 67094, 76200, 67111, 70166, 55804, 66041, 67149, 71197, 76295, 69123, 77320,
    75259, 72185, 64985, 73232, 60892, 64958, 68047, 75240, 67064, 67117, 74219, 77243, 65997, 73210, 72186, 67023, 60958, 70072, 75273, 71105,
    72202, 59914, 71172, 74228, 73168, 72206, 75198, 61937, 68122, 67017, 64949, 69077, 74213, 66045, 65957, 75265, 76274, 75210, 71151, 63991,
    70094, 69094, 64941, 70128, 62989, 65003, 77269, 60873, 72140, 67072, 69054, 64970, 71167, 62005, 73236, 72205, 63969, 70120, 76263, 73218,
    73223, 73148, 65968, 73201, 72144, 63924, 67057, 74237, 64990, 76210, 61939, 71158, 68054, 76282, 67049, 74260, 71136, 75257, 68053, 74242,
    77294, 68083, 67069, 77305, 66028, 69149, 69062, 68087, 58866, 75287, 71185, 77245, 66097, 67096, 75289, 76247, 70130, 61953, 72212, 69116,
    68140, 72152, 71114, 71175, 62943, 76346, 67054, 62030, 65016, 70157, 73157, 74216, 66037, 75324, 63975, 75191, 74223, 71195, 72112, 73220,
    68157, 74309, 73143, 72183, 71111, 66022, 73207, 67066, 74287, 70170, 72201, 71149, 70141, 68081, 70144, 74252, 67124, 63962, 69103, 69111,
    71139, 79379, 70139, 65990, 71107, 70154, 74251, 75251, 69167, 72160, 75252, 75200, 74168, 79344, 68088, 68117, 70132, 76345, 72196, 64999,
    72211, 74263, 61963, 69146, 73141, 75276, 66021, 74245, 65004, 73289, 60914, 74182, 71163, 67090, 70147, 72154, 68119, 73215, 75283, 78367,
    71190, 72176, 69096, 74184, 76269, 75269, 55812, 66018, 74207, 62986, 63982, 77266, 79335, 71126, 57866, 73192, 76289, 72149, 70125, 73244,
    67060, 67113, 60961, 71161, 72248, 68094, 74238, 69070, 73199, 64978, 67030, 78322, 68079, 65007, 68107, 71134, 72158, 64031, 70135, 65039,
    70136, 68093, 78336, 68085, 61980, 73209, 76320, 69083, 67998, 68050, 63950, 68062, 74227, 59898, 76363, 69104, 67025, 69049, 70100, 78328,
    72253, 68030, 69067, 75215, 70123, 72143, 77275, 66039, 80350, 72195, 67119, 68143, 75232, 67012, 65009, 66016, 76212, 66089, 73277, 71208,
    70091, 71123, 69090, 74195, 70111, 74174, 67059, 60895, 79350, 74231, 79331, 55831, 74247, 72235, 69178, 65973, 73128, 78240, 73188, 77240,
    66076, 80401, 71212, 64942, 65974, 74203, 72163, 71119, 73167, 68075, 78298, 79326, 65015, 66074, 77297, 75221, 63965, 75236, 65049, 60948,
    72180, 67088, 78352, 72118, 70098, 75223, 75202, 63967, 75266, 67115, 69136, 68049, 71132, 72128, 59885, 77281, 62973, 79373, 67052, 61973,
    72221, 73260, 63902, 65958, 70107, 75218, 70086, 61935, 76238, 69107, 69098, 75230, 65010, 66030, 66079, 70142, 70191, 72222, 66068, 70180,
    78269, 72133, 67028, 78289, 62948, 78345, 75305, 73265, 72130, 69079, 73187, 67047, 70114, 76258, 70127, 66034, 61946, 75263, 70186, 76335,
    66976, 73132, 71100, 78272, 68040, 64997, 72165, 62961, 73184, 74225, 77292, 66049, 76293, 69129, 61969, 70161, 76296, 68112, 65065, 73269,
    72139, 69126, 66995, 66998, 67019, 72147, 76230, 64974, 74198, 77283, 61918, 62963, 62971, 63998, 66067, 70150, 78355, 68126, 73246, 75323,
    73249, 65960, 77233, 68033, 67032, 73177, 76249, 68064, 60904, 72168, 68097, 71176, 73225, 74264, 71200, 72224, 68144, 69168, 70193, 74288,
    76337]
  #[8649, 7484, 8520, 7227, 7355, 7738, 7101, 7100, 9161, 9797, 8137, 9545, 8757, 9914, 7364, 9031, 8136, 8392, 7625, 9417,
    8885, 7362, 7624, 8264, 10043, 7358, 7106, 7490, 9794, 9668, 8263, 7752, 8501, 7611, 7489, 7236, 8775, 8008, 8393, 9141,
    9781, 8502, 7991, 7231, 7487, 7619, 9795, 7108, 9157, 9288, 7990, 8630, 9014, 9782, 8759, 7992, 9784, 9785, 7482, 9787,
    9660, 9788, 7485, 7871, 7360, 10048, 7105, 7617, 7745, 8002, 8643, 8132, 9284, 9924, 9541, 9670, 9032, 9160, 7882, 7988,
    8244, 9652, 8245, 8373, 9013, 9397, 8886, 9270, 8503, 8887, 9143, 9527, 8120, 8376, 8760, 8888, 9016, 9656, 7481, 8121,
    8249, 8377, 8633, 8761, 8889, 9017, 9273, 9401, 9657, 8378, 8506, 9018, 9146, 9274, 9658, 9786, 7995, 8123, 8379, 8507,
    8891, 9019, 9659, 9915, 7612, 8124, 8252, 8380, 8508, 8764, 9020, 9148, 9404, 9532, 7357, 7613, 7869, 7997, 8253, 8765,
    8893, 9021, 9405, 9533, 9661, 7102, 7614, 7870, 8766, 9022, 9406, 9534, 9790, 8255, 8511, 9023, 9151, 9279, 9535, 7488,
    7744, 8384, 8768, 8896, 9408, 9664, 8129, 8257, 8897, 9025, 9409, 9537, 9793, 9921, 10049, 7746, 8130, 8386, 8898, 9282,
    9410, 9666, 9922, 6979, 7875, 8131, 8259, 8387, 8515, 8771, 9027, 9283, 7620, 8260, 8900, 9028, 9412, 9796, 8261, 8389,
    8645, 8773, 9029, 7878, 8134, 8518, 8646, 9286, 9414, 8647, 9287, 9543, 9416, 9544, 8009, 7754]
  #[74040, 24763, 58299, 25915, 221500, 238397, 41280, 189121, 91073, 25667, 24902, 25926, 24628, 24501, 24630, 24758, 25015, 41911, 25655, 25783,
    26039, 106936, 57912, 25400, 25528, 42040, 24633, 57529, 123193, 139705, 156217, 156345, 74553, 91065, 91193, 25785, 41146, 172346, 172474, 123450,
    189114, 205626, 156602, 74810, 58554, 25914, 26042, 26170, 23995, 24379, 24507, 172347, 336315, 188987, 156347, 172859, 107579, 25787, 24380, 24508,
    41020, 123068, 319932, 270908, 189116, 254780, 238524, 140348, 74940, 58684, 24381, 57277, 172093, 319677, 205117, 238013, 303677, 271037, 140221, 91197,
    173245, 189757, 75197, 23998, 24126, 57150, 57278, 221246, 401598, 418110, 369086, 238142, 303806, 336702, 205758, 140350, 107710, 58686, 42430, 24255,
    57151, 385087, 630975, 205119, 254399, 303679, 189119, 189247, 205759, 173119, 140479, 42303, 26047, 172096, 188608, 352704, 188992, 189120, 123712, 172992,
    189504, 140480, 58688, 42432, 24257, 156097, 254529, 205633, 107585, 124097, 58689, 26049, 24642, 24898, 25026, 320066, 303810, 107330, 25538, 123970,
    42178, 26178, 24643, 25027, 123459, 58051, 25411, 25539, 41285, 25157, 25669, 25415, 25799, 25927]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state213 : Colony := unpackColony
  #[57851, 66046, 77322, 69093, 66080, 63061, 76324, 62966, 66054, 66068, 76210, 68129, 71184, 55798, 66039, 67155, 71191, 77313, 68101, 77330,
    74237, 72183, 64983, 73242, 60898, 65976, 69065, 75238, 67074, 67123, 73197, 76221, 66003, 74232, 73208, 65997, 59932, 70070, 75271, 71103,
    73224, 60936, 71178, 74222, 73166, 71180, 76216, 61947, 69144, 67015, 64943, 69071, 74207, 66051, 65963, 75263, 77296, 76232, 70125, 65009,
    69068, 70112, 64935, 70126, 62983, 63981, 77275, 60883, 72146, 67070, 70072, 65992, 72185, 61999, 73230, 72211, 63979, 70118, 75237, 72196,
    74241, 73154, 65978, 73211, 72142, 63930, 67067, 74243, 63964, 75188, 60917, 72176, 67028, 77304, 67059, 74266, 71146, 75267, 68059, 73220,
    76268, 67061, 67063, 77315, 66034, 69155, 70080, 69105, 59888, 74261, 71183, 77239, 66107, 67094, 75299, 77265, 71152, 61951, 72206, 69110,
    68134, 72150, 72136, 70149, 63961, 77368, 68072, 63048, 65026, 70151, 73151, 74226, 66031, 75318, 64993, 76209, 75241, 70173, 72110, 73214,
    68151, 74315, 74161, 71157, 70085, 64996, 74225, 66044, 75305, 71192, 72199, 71155, 70135, 68091, 70142, 74246, 67118, 64984, 70121, 70129,
    70117, 80401, 69117, 67008, 72129, 69132, 73229, 76273, 68141, 72158, 75258, 75210, 74178, 79354, 68086, 68111, 70138, 76343, 72190, 63973,
    71189, 73237, 62985, 70168, 73135, 75282, 66027, 74239, 64998, 73287, 61936, 75200, 70141, 68112, 71169, 73176, 69137, 72189, 76305, 77341,
    70164, 72174, 69106, 74182, 76275, 75275, 55806, 67040, 75225, 61964, 62956, 78288, 80353, 72144, 56844, 73202, 76299, 72155, 70131, 73238,
    67054, 67111, 60959, 71171, 72246, 67068, 73212, 68044, 74217, 63956, 66004, 79344, 69097, 66025, 67085, 70108, 71132, 65049, 69109, 64013,
    70146, 68099, 78346, 68079, 61974, 73207, 76330, 68061, 69016, 69072, 64968, 67036, 73205, 60920, 77385, 69114, 67023, 69059, 70094, 78338,
    72259, 67004, 70089, 74189, 71145, 71117, 78297, 67057, 79324, 71173, 66093, 69161, 75230, 67018, 65019, 66014, 76206, 66087, 73271, 71218,
    71113, 70101, 68068, 75217, 71129, 75192, 66037, 59869, 80368, 75249, 78309, 56849, 75265, 73257, 70200, 65967, 73126, 78250, 73194, 77250,
    66082, 80411, 71206, 65960, 66992, 73181, 73185, 70093, 74185, 67053, 79320, 78300, 66033, 67096, 77307, 75215, 63971, 75242, 65047, 60942,
    72186, 67086, 78350, 71092, 69076, 76241, 74180, 62941, 76288, 68137, 69146, 68047, 71138, 72126, 59891, 77279, 62979, 79379, 67046, 61979,
    72227, 73266, 64920, 64932, 69085, 74196, 69060, 62953, 77256, 68085, 68076, 76248, 63988, 65004, 65053, 71160, 69165, 71196, 66062, 70174,
    78263, 72139, 67034, 78287, 62942, 78343, 75315, 73275, 73152, 70097, 74209, 66021, 71136, 77280, 69101, 65012, 60924, 76281, 71208, 75309,
    66986, 73138, 71106, 78270, 68050, 65003, 72171, 62959, 73182, 74235, 77298, 66059, 76287, 69139, 61967, 70171, 76294, 68122, 65075, 73263,
    73161, 70144, 65973, 68016, 68041, 73169, 77248, 63948, 73172, 78305, 62936, 63985, 63993, 65016, 65045, 69124, 79377, 67100, 74264, 74301,
    73259, 65958, 77243, 68043, 67030, 73187, 76259, 68062, 60902, 72166, 68107, 71174, 73235, 74262, 71198, 72222, 68142, 69166, 70203, 74286,
    76347, 68032, 69048, 74168, 71120, 60889, 77289, 62969, 70152, 74248, 78353, 66073, 70185, 72249, 75320]
  #[8649, 7484, 8520, 7227, 7355, 7738, 7101, 7100, 9797, 8137, 8757, 9914, 7364, 8136, 8392, 7625, 9417, 8885, 7362, 7624,
    8264, 7106, 7490, 8263, 7752, 8501, 7236, 8775, 8008, 9781, 8502, 7991, 7231, 7108, 8630, 9782, 7992, 9785, 7482, 9788,
    7360, 10048, 7105, 7617, 8002, 9284, 9924, 9670, 9032, 9160, 7882, 7988, 9652, 8373, 9013, 9397, 8886, 9270, 9527, 8120,
    9656, 7481, 9657, 7612, 7357, 7869, 7102, 7488, 10049, 8130, 9666, 6979, 7875, 8260, 9412, 9796, 7878, 8134, 9414, 9287,
    9416, 9544, 8009, 7754, 7987, 8499, 8372, 9780, 8117, 9525, 8118, 8246, 8374, 9142, 9398, 9526, 9654, 8119, 8631, 9271,
    9399, 9655, 9783, 8248, 8504, 8632, 9144, 9272, 9400, 9528, 7609, 7993, 8505, 9145, 9529, 8122, 8634, 8762, 8890, 9402,
    9530, 7739, 7867, 8635, 8763, 9147, 9275, 9403, 9531, 7868, 7996, 8636, 8892, 9276, 9916, 7741, 8125, 8381, 8509, 8637,
    9149, 9277, 7230, 7742, 7998, 8126, 8254, 8382, 8510, 8638, 8894, 9150, 9278, 9662, 9918, 6975, 7743, 7999, 8127, 8383,
    8639, 8767, 8895, 9407, 9663, 9791, 6976, 8256, 8512, 8640, 9024, 9152, 9280, 9536, 9792, 7233, 7873, 8513, 8641, 8769,
    9153, 9281, 9665, 6978, 7618, 8258, 8514, 8642, 8770, 9026, 9154, 10050, 7747, 8003, 8899, 9155, 9411, 8388, 8772, 9156,
    9540, 8133, 8517, 8901, 9285, 9413, 7750, 8262, 8390, 8774, 9158, 9542, 8519, 9159, 9415, 7753, 8010]
  #[57656, 172730, 58813, 238145, 91201, 24500, 24628, 24501, 24629, 24630, 24758, 25910, 41911, 25783, 25911, 26039, 24760, 123320, 74296, 25400,
    25528, 42040, 41017, 73913, 139577, 156089, 172601, 156345, 90937, 107449, 91193, 42169, 24634, 41146, 172346, 172474, 123450, 205626, 172986, 74810,
    58554, 25914, 26042, 26170, 24251, 40763, 24507, 24763, 188731, 336315, 188987, 172731, 189243, 74683, 107579, 42171, 25915, 26171, 24380, 40892,
    41020, 123068, 221500, 319932, 287292, 189116, 254780, 238524, 140348, 91324, 58684, 24253, 24381, 73661, 172093, 336061, 221501, 238013, 320061, 287421,
    254781, 156605, 107581, 189629, 189757, 23870, 23998, 24126, 73534, 73662, 237630, 401598, 434494, 401854, 238142, 320190, 353086, 222142, 156734, 107710,
    58686, 42430, 57151, 24511, 385087, 647359, 205119, 270783, 320063, 189119, 222015, 222143, 189503, 156863, 42303, 42431, 188480, 188608, 41280, 352704,
    221760, 205504, 140096, 172992, 205888, 140480, 58688, 42432, 26176, 24129, 24257, 24641, 24769, 156097, 205505, 205633, 107457, 124097, 58689, 26049,
    24642, 24898, 25026, 320066, 320194, 107330, 41922, 140354, 42178, 25027, 156227, 58051, 25411, 25539, 25667, 24644, 24900, 57669, 25029, 25669,
    24902, 25542, 25798, 25926, 25159, 25927]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state214 : Colony := unpackColony
  #[58873, 67064, 78344, 69099, 66078, 63067, 76330, 63984, 65028, 66074, 77232, 68139, 71194, 56816, 65013, 66133, 72209, 77323, 68107, 78352,
    74231, 73201, 63957, 74264, 61920, 65986, 69075, 76256, 66052, 68145, 73203, 76227, 64981, 74242, 73218, 65991, 59926, 71088, 76289, 72121,
    73222, 60934, 70156, 73196, 72140, 71174, 76214, 62969, 69154, 68033, 63917, 70089, 73181, 67073, 64941, 74237, 77294, 76230, 70119, 65007,
    69062, 70122, 65953, 71144, 64001, 63975, 76253, 59861, 71124, 66044, 70082, 66002, 72195, 63017, 72204, 73233, 62957, 71136, 75231, 72202,
    74239, 74176, 64956, 72189, 73160, 64952, 68089, 75265, 63958, 75194, 60911, 72186, 67022, 77302, 68081, 73244, 70124, 74245, 67037, 73226,
    76262, 67067, 66037, 76293, 67056, 68133, 70090, 69103, 59898, 74255, 72201, 76213, 67129, 68112, 76321, 77275, 71150, 60925, 73224, 68084,
    69152, 73168, 72146, 70143, 63971, 77378, 68070, 63058, 64004, 71169, 74169, 75248, 67049, 74292, 65003, 76207, 75251, 70167, 71084, 74232,
    69169, 73293, 74159, 71163, 70079, 64990, 74223, 66038, 75303, 71190, 71173, 72177, 71153, 67069, 69116, 73220, 68136, 64994, 70131, 70139,
    70111, 80399, 69123, 67018, 72139, 69138, 73235, 76283, 68147, 73176, 76280, 74188, 75200, 78332, 67060, 67085, 71160, 75317, 73208, 63979,
    71183, 73243, 62983, 70178, 74153, 74260, 65005, 75257, 66016, 72261, 61934, 75198, 70147, 68110, 71179, 73174, 69135, 72183, 76315, 77335,
    70170, 73192, 70128, 73156, 75253, 74253, 54780, 67050, 75223, 61958, 62962, 78298, 80363, 72154, 56850, 74224, 75277, 71133, 69109, 72212,
    66028, 66085, 61977, 70149, 73264, 67074, 73206, 68050, 74215, 63950, 65998, 79342, 69095, 66035, 67079, 70114, 71126, 65059, 69115, 64007,
    69124, 69121, 77324, 67053, 62992, 72181, 75308, 68055, 69026, 69070, 64978, 67030, 73211, 60930, 77395, 70136, 68041, 70081, 71112, 79360,
    73281, 66998, 70099, 74183, 71155, 71111, 78307, 67055, 79318, 71167, 66087, 69171, 74204, 65996, 66041, 67032, 75180, 65061, 72245, 70196,
    71123, 70107, 68062, 75215, 71139, 75190, 66043, 59863, 80378, 75259, 78315, 56847, 75275, 73267, 70198, 66985, 74144, 79272, 74216, 78272,
    67104, 79389, 72224, 65970, 66990, 73187, 73195, 70087, 74195, 67059, 79330, 78294, 66031, 67106, 78329, 76233, 64993, 74220, 64021, 59916,
    71164, 68104, 79368, 71098, 69082, 76239, 74186, 62947, 76286, 68135, 68124, 67021, 72160, 73144, 58869, 78297, 61957, 78357, 68064, 63001,
    71205, 74288, 64930, 64926, 69091, 74190, 69066, 62951, 77254, 68091, 68082, 76246, 63994, 65010, 65047, 71158, 69159, 71202, 67080, 71192,
    77237, 71117, 66012, 77261, 61916, 77317, 76337, 74297, 73150, 70095, 74207, 66015, 71134, 77290, 69107, 65018, 60918, 76291, 71206, 75315,
    68008, 74160, 70084, 77244, 67028, 66025, 71149, 61933, 72156, 73213, 78320, 65037, 77305, 70161, 62985, 69149, 75268, 67100, 66097, 74281,
    73159, 70154, 65979, 68014, 68039, 73179, 77246, 63954, 73166, 78303, 62934, 63983, 63991, 65014, 65051, 69130, 79387, 67094, 74274, 74307,
    72237, 66976, 78265, 69065, 68048, 72165, 75237, 69080, 59876, 73184, 69129, 72192, 74257, 75280, 70172, 73240, 67116, 70184, 71225, 73260,
    75325, 68030, 69046, 74166, 71118, 60899, 77299, 62979, 70150, 74246, 78363, 66083, 70195, 72259, 75318, 65960, 76217, 67008, 72128, 77264,
    62937, 63960, 67040, 68073, 72168, 75240, 76264, 59888, 61937, 76272, 68097, 78337, 61960, 66056, 76296, 66065, 72216, 69160, 70201, 76344]
  #[8649, 7484, 8520, 7227, 7355, 7738, 7101, 7100, 9797, 8137, 8757, 9914, 7364, 8136, 8392, 7625, 9417, 8885, 7362, 7624,
    8264, 7490, 7752, 8501, 7236, 8008, 7108, 8630, 7992, 7482, 7360, 10048, 8002, 9284, 9924, 9670, 7988, 9652, 9397, 8120,
    7481, 7357, 7102, 7488, 10049, 6979, 7875, 9796, 7878, 9416, 9544, 8009, 7754, 7987, 8499, 8372, 9780, 8118, 8119, 8248,
    9528, 7609, 7739, 7868, 9916, 7741, 7230, 9791, 6976, 7233, 6978, 7618, 8003, 9411, 8772, 9156, 8133, 7750, 8262, 8774,
    8519, 7753, 8010, 8115, 8627, 8116, 8244, 9140, 8245, 9141, 8758, 8247, 8375, 8759, 8887, 9015, 9143, 8376, 8760, 8888,
    9016, 8121, 8249, 8377, 8633, 8761, 8889, 9017, 9273, 9401, 7610, 7994, 8250, 8378, 8506, 9018, 9146, 9274, 9658, 9786,
    7483, 7611, 7995, 8123, 8251, 8379, 8507, 8891, 9019, 9659, 9787, 9915, 8124, 8252, 8380, 8508, 8764, 9020, 9148, 9404,
    9532, 9660, 10044, 7997, 8253, 8765, 8893, 9021, 9405, 9533, 9661, 6974, 7486, 7614, 7870, 8766, 9022, 9406, 9534, 10046,
    7615, 7871, 8255, 8511, 9023, 9151, 9279, 9535, 9919, 7872, 8128, 8384, 8768, 8896, 9408, 9664, 7745, 8001, 8257, 8385,
    8897, 9025, 9409, 9537, 9793, 7746, 8386, 8898, 9282, 9410, 9538, 9794, 9922, 7491, 7619, 8131, 8259, 8387, 8515, 8643,
    8771, 9027, 9283, 9667, 10051, 8516, 8644, 8900, 9028, 7749, 8261, 8389, 8645, 8773, 9157, 9541, 8518, 8902, 9030, 9031,
    9543, 9671, 7881, 9289, 9673, 8394]
  #[24379, 106684, 205117, 238397, 173245, 173373, 42302, 24896, 42305, 24500, 24628, 24501, 24757, 24630, 24758, 42294, 26038, 41911, 25783, 26039,
    24632, 57656, 123320, 107064, 41912, 58424, 25912, 41017, 90297, 139577, 172473, 188985, 172729, 107321, 107449, 91193, 42169, 24378, 24506, 24634,
    41146, 188730, 172474, 123450, 189114, 205626, 172986, 74810, 58554, 25914, 26170, 24507, 24635, 41147, 188731, 336315, 188987, 189115, 189243, 91067,
    123963, 42171, 25915, 42555, 24380, 57276, 41020, 221500, 319932, 303676, 205500, 271164, 254908, 140348, 91324, 58684, 24125, 24253, 24381, 73661,
    188477, 352445, 238013, 320061, 303805, 172989, 123965, 58813, 23998, 89918, 90046, 254014, 417982, 450878, 401854, 254526, 336574, 353086, 238526, 173118,
    124094, 58814, 57151, 24511, 401471, 663743, 205119, 287167, 336447, 221887, 238399, 238527, 205887, 156863, 58687, 42431, 26175, 24128, 24384, 188480,
    204992, 369088, 238144, 221888, 156480, 172992, 222272, 156864, 58688, 42432, 24257, 41153, 24897, 172481, 238145, 205505, 222017, 107457, 91201, 124097,
    42433, 24898, 25026, 320066, 320194, 123714, 41922, 156738, 42178, 26178, 25027, 156227, 58051, 41923, 25667, 24644, 24900, 25028, 25284, 74053,
    25669, 24902, 25158, 41926, 42182, 25926]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state215 : Colony := unpackColony
  #[58883, 67074, 78342, 68077, 65052, 62045, 77352, 63994, 65034, 67096, 77242, 67117, 70172, 56814, 65007, 66127, 72219, 76301, 67085, 78350,
    75249, 73211, 63963, 74262, 61930, 67008, 68053, 76254, 66046, 68143, 72181, 77249, 64975, 73220, 72196, 64965, 58900, 71098, 76299, 72119,
    74240, 61952, 70150, 73190, 72146, 70148, 77232, 62967, 70176, 68043, 63911, 70087, 73175, 67071, 64935, 74243, 76268, 75204, 69093, 66025,
    70080, 71144, 65951, 71142, 64011, 64993, 76247, 59867, 71118, 66050, 71104, 67024, 71173, 63027, 72210, 73243, 62951, 71146, 76249, 73224,
    73213, 74186, 64962, 72195, 73170, 64950, 68087, 75263, 62932, 74172, 61929, 73208, 65996, 78320, 68091, 73238, 70130, 74239, 67043, 72204,
    75236, 66045, 66031, 76287, 67066, 68139, 71112, 70121, 58876, 75273, 72199, 76207, 67139, 68122, 76331, 78297, 70124, 60931, 73234, 68078,
    69150, 73166, 73168, 71161, 62949, 76356, 67044, 62036, 63998, 71167, 74179, 75246, 67059, 74286, 63981, 77225, 76273, 71185, 71090, 74230,
    69179, 73287, 75177, 70141, 69053, 63964, 75241, 67056, 76321, 70164, 71179, 72175, 71163, 67063, 69110, 73214, 68146, 66016, 71153, 69117,
    71129, 79373, 68101, 68040, 73161, 68116, 72213, 77305, 69169, 73186, 76278, 74194, 75210, 78338, 67054, 67091, 71170, 75311, 73206, 65001,
    70157, 72221, 61957, 71200, 74163, 74266, 64999, 75267, 66014, 72255, 60908, 76216, 71169, 69128, 72201, 72148, 70153, 71157, 75293, 78353,
    71192, 73202, 70126, 73150, 75259, 74247, 54774, 66028, 76241, 62976, 63984, 79320, 79341, 73176, 55828, 74234, 75283, 71139, 69103, 72206,
    66034, 66079, 61987, 70155, 73274, 68096, 74224, 69072, 75233, 64968, 64972, 80360, 70113, 65013, 66053, 71136, 72144, 64037, 68093, 65025,
    69118, 69131, 77318, 67047, 63002, 72187, 75302, 67029, 68004, 68044, 63956, 66004, 74233, 59908, 76373, 70146, 68051, 70079, 71110, 79370,
    73291, 68016, 69077, 75201, 70133, 70085, 77285, 68073, 78292, 72185, 67105, 68149, 74198, 66002, 66039, 67030, 75186, 65055, 72251, 70202,
    70101, 69085, 67036, 74189, 70117, 76208, 67065, 58837, 79356, 74237, 77293, 57865, 76297, 72245, 69172, 66995, 74154, 79282, 74226, 78282,
    67114, 79383, 72222, 64948, 68008, 74209, 72173, 69061, 75217, 66037, 80352, 77268, 65005, 66084, 78327, 76243, 64991, 74214, 64027, 59910,
    71158, 68114, 79378, 72120, 68060, 77257, 75208, 63969, 75260, 67109, 68130, 67027, 72158, 73142, 58863, 78295, 61951, 78363, 68062, 62999,
    71211, 74298, 65952, 63900, 68069, 73164, 70088, 61925, 78272, 69113, 67060, 77264, 62972, 63988, 66065, 72176, 68133, 72224, 67078, 71202,
    77231, 71123, 66018, 77255, 61922, 77323, 76347, 74307, 72124, 69069, 75225, 64989, 70108, 78312, 68085, 63996, 59892, 75269, 70180, 74293,
    68006, 74170, 70090, 77238, 67034, 66023, 71155, 61939, 72162, 73219, 78330, 65031, 77315, 70171, 62995, 69155, 75274, 67106, 66095, 74291,
    74177, 69132, 67001, 66988, 69057, 72157, 78264, 64976, 74184, 77277, 63952, 62957, 65009, 66032, 66073, 68108, 78365, 66068, 75296, 73285,
    72231, 66974, 78275, 69063, 68046, 72171, 75243, 69090, 59882, 73182, 69139, 72202, 74255, 75278, 70178, 73250, 67122, 70182, 71235, 73266,
    75319, 69048, 68020, 75184, 70092, 59877, 76277, 64001, 69124, 75264, 77341, 65061, 71217, 71237, 76336, 65958, 76227, 67006, 72126, 77262,
    62947, 63958, 67038, 68083, 72166, 75238, 76262, 59886, 61947, 76270, 68107, 78347, 61958, 66054, 76294, 66075, 72214, 69158, 70211, 76342,
    64936, 65968, 75192, 65985, 68032, 73152, 67017, 72137, 74200, 73192, 74216, 60913, 77296, 65016, 62984, 70193]
  #[8649, 8520, 7227, 7355, 7738, 7101, 7100, 9797, 8137, 8757, 7364, 8136, 8392, 7625, 9417, 7362, 7624, 8264, 7752, 7236,
    8008, 7108, 7992, 7360, 10048, 9924, 9670, 7988, 9652, 8120, 7481, 7357, 7488, 6979, 9796, 7878, 9416, 9544, 8009, 7754,
    7987, 8499, 9780, 8118, 7609, 7230, 6976, 7233, 6978, 7618, 8003, 9411, 9156, 8133, 7750, 8519, 7753, 8010, 8627, 9140,
    9141, 8758, 8375, 8121, 7610, 7483, 7611, 9915, 9660, 10044, 6974, 10046, 9919, 8001, 7746, 9538, 9922, 7491, 7619, 9667,
    10051, 7749, 8261, 8902, 9031, 9671, 7881, 9289, 9673, 8394, 8628, 9268, 7989, 8117, 8373, 9269, 9525, 9909, 8246, 8374,
    8886, 9270, 9398, 9526, 9654, 8503, 9271, 9399, 9527, 9655, 9783, 8504, 8632, 9144, 9272, 9400, 9656, 9784, 7993, 8505,
    9145, 9529, 9657, 7866, 8122, 8634, 8762, 8890, 9402, 9530, 7867, 8635, 8763, 9147, 9275, 9403, 9531, 7612, 7740, 7996,
    8636, 8892, 9276, 9788, 7613, 7869, 8125, 8381, 8509, 8637, 9149, 9277, 9789, 9917, 10045, 7358, 7742, 7998, 8126, 8254,
    8382, 8510, 8638, 8894, 9150, 9278, 9662, 9790, 6847, 7359, 7487, 7999, 8127, 8383, 8639, 8767, 8895, 9407, 9663, 10047,
    7616, 7744, 8000, 8256, 8512, 8640, 9024, 9152, 9280, 9536, 9792, 9920, 7105, 7489, 7873, 8129, 8513, 8641, 8769, 9153,
    9281, 9665, 9921, 7106, 7874, 8130, 8258, 8514, 8642, 8770, 9026, 9154, 9666, 7747, 8899, 9155, 9539, 9795, 9923, 8132,
    8260, 8388, 9412, 9540, 7877, 8517, 9029, 9285, 9413, 8646, 9158, 9286, 9414, 9542, 8391, 8775, 8903, 9287, 9415, 9032,
    9160, 9288, 9672, 9161, 7882, 8266, 9674, 7883]
  #[41272, 25528, 73913, 90937, 107579, 156605, 107581, 42430, 24500, 24628, 24757, 24758, 42294, 26038, 24759, 25015, 41911, 26039, 24504, 123320,
    123448, 58424, 25784, 25912, 26168, 24505, 41017, 155961, 172473, 188985, 172729, 123833, 107577, 42169, 26041, 24378, 24506, 24634, 73914, 188730,
    188858, 123450, 189114, 205626, 189370, 74810, 58554, 25914, 42554, 40763, 24507, 24635, 41147, 188731, 336315, 188987, 189115, 205627, 91067, 42171,
    42299, 42555, 24124, 24380, 57276, 57404, 123068, 221500, 336316, 303676, 221884, 271164, 254908, 156732, 107708, 58684, 40509, 24253, 24381, 73661,
    204861, 352445, 221501, 238013, 336445, 303805, 238397, 189629, 173373, 58813, 89918, 90046, 286782, 450750, 450878, 401854, 270910, 352958, 369470, 238526,
    173118, 124094, 58686, 26174, 57151, 417855, 680127, 205119, 303551, 336447, 221887, 238399, 271295, 222271, 173247, 58687, 42431, 26175, 40512, 24384,
    204864, 204992, 41280, 369088, 238144, 238272, 172864, 189376, 238656, 173248, 58688, 58816, 41153, 41281, 188865, 238145, 205505, 238401, 107457, 91201,
    140481, 42305, 42433, 26177, 26305, 24642, 24898, 25026, 320066, 320194, 140098, 41922, 156738, 42178, 26178, 26306, 24515, 25027, 172611, 58051,
    25411, 41923, 25667, 24644, 24772, 41284, 41412, 25284, 25412, 24773, 74053, 25669, 41286, 25030, 41926, 42182, 25926]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state216 : Colony := unpackColony
  #[59905, 66052, 77316, 68083, 65046, 62039, 77362, 65016, 66056, 67106, 78264, 67111, 70166, 55788, 63981, 67145, 71197, 76295, 67079, 79368,
    75259, 72189, 62941, 75280, 60908, 67018, 68047, 75228, 67064, 67117, 72175, 77247, 63949, 73226, 72202, 64971, 58906, 70076, 75277, 73137,
    74238, 61950, 71168, 74208, 71124, 70142, 77230, 63985, 70186, 69065, 62885, 71105, 74193, 66045, 65953, 75265, 76262, 75210, 69099, 66035,
    70090, 71154, 66969, 70116, 65033, 65003, 75221, 60889, 72136, 67072, 71114, 67034, 71167, 64049, 73232, 74265, 63969, 70124, 76247, 73222,
    73207, 73164, 65984, 73217, 72148, 63924, 67061, 74237, 62938, 74178, 61939, 73218, 65990, 78318, 67069, 72212, 69108, 75257, 66021, 72198,
    75230, 66039, 67049, 77305, 68088, 69161, 71122, 70131, 58882, 75283, 71173, 75181, 68161, 67100, 75309, 78307, 70118, 61953, 74256, 67052,
    70168, 72140, 73178, 71159, 62943, 76362, 67038, 62042, 62972, 70141, 75201, 76264, 68081, 73260, 63975, 77235, 76283, 71195, 72112, 73204,
    68157, 72261, 75187, 70147, 69047, 63958, 75251, 67054, 76319, 70170, 70157, 73193, 72185, 66037, 68084, 74232, 67124, 66026, 71151, 69123,
    71139, 79379, 68107, 68038, 73159, 68122, 72219, 77303, 69167, 72164, 77296, 73172, 74188, 79360, 66028, 66069, 70148, 74285, 72180, 64999,
    70163, 72215, 61963, 71210, 75185, 73244, 66017, 74245, 67032, 71229, 60914, 76214, 71179, 69126, 72211, 72142, 70151, 71163, 75299, 78363,
    71190, 74224, 71144, 74168, 76281, 73221, 55792, 66022, 76239, 62986, 63982, 79318, 79347, 73174, 55834, 73212, 74261, 72161, 68077, 73224,
    67056, 67097, 60965, 71177, 72252, 68094, 74222, 69070, 75243, 64966, 64978, 80358, 70123, 65019, 66059, 71134, 72154, 64031, 68087, 65035,
    68092, 70153, 78336, 68065, 61980, 71165, 74276, 67023, 67998, 68050, 63950, 65998, 74243, 59914, 76367, 69124, 67029, 71097, 72128, 80392,
    74313, 68026, 69083, 75199, 70127, 70079, 77291, 68071, 78286, 72195, 67103, 68143, 75216, 64980, 65013, 68048, 76208, 66073, 73273, 71224,
    70107, 69091, 67030, 74183, 70111, 76206, 67063, 58831, 79362, 74231, 77287, 57863, 76307, 72239, 69178, 68017, 75176, 78260, 75248, 77260,
    66092, 78357, 73240, 64954, 68018, 74207, 72167, 69067, 75215, 66043, 80350, 77262, 65011, 66090, 77301, 77265, 66009, 73188, 65049, 58884,
    70132, 69136, 80400, 72130, 68054, 77255, 75218, 63967, 75266, 67115, 67108, 66005, 73176, 74160, 57837, 79313, 62969, 79385, 69080, 61973,
    70189, 75320, 65962, 63906, 68063, 73170, 70098, 61931, 78270, 69111, 67066, 77274, 62966, 63994, 66063, 72186, 68127, 72234, 68096, 70180,
    78249, 72145, 64996, 76229, 62944, 78345, 75325, 75329, 72118, 69063, 75223, 64983, 70114, 78310, 68091, 64002, 59886, 75263, 70174, 74299,
    69024, 75192, 69068, 76212, 66012, 67041, 72177, 62961, 71140, 74241, 77308, 66049, 76293, 69149, 64017, 68133, 74252, 68128, 65069, 75313,
    74175, 69138, 66999, 66994, 69055, 72151, 78262, 64974, 74194, 77271, 63962, 62963, 65007, 66030, 66083, 68114, 78371, 66074, 75294, 73291,
    73249, 67992, 79297, 68037, 67020, 71149, 74221, 70112, 58860, 72156, 70161, 71180, 73229, 76296, 69156, 74272, 66100, 71200, 70213, 74288,
    74293, 69058, 68014, 75182, 70086, 59871, 76271, 63999, 69130, 75274, 77347, 65067, 71215, 71231, 76334, 66976, 75205, 65980, 73144, 76236,
    61925, 64976, 68056, 69105, 73184, 76256, 77280, 60904, 60925, 77288, 69129, 77325, 60932, 65028, 75268, 65053, 71188, 70176, 69189, 75316,
    64934, 65966, 75190, 65995, 68030, 73150, 67027, 72147, 74198, 73190, 74214, 60923, 77294, 65014, 62982, 70203, 66985, 67001, 78273, 69073,
    78288, 64984, 76249, 78296, 75232, 62953, 76272, 78321, 69113, 78328, 67080, 72224, 68144, 69169, 73265, 76337]
  #[8649, 8520, 7227, 7355, 7738, 7100, 9797, 8137, 8757, 7364, 8136, 7625, 9417, 7624, 8264, 7752, 7236, 8008, 7108, 7992,
    10048, 9924, 9670, 9652, 7481, 6979, 9796, 9416, 8009, 8499, 9780, 7609, 7230, 6976, 7618, 8133, 7750, 8519, 7753, 8010,
    8627, 9140, 9141, 8758, 7610, 7611, 6974, 10046, 7746, 9538, 7491, 7619, 10051, 7749, 9671, 7881, 9289, 9673, 8394, 8628,
    9268, 7989, 9909, 8503, 7993, 9529, 7867, 7612, 9788, 7358, 6847, 7487, 10047, 9920, 7105, 7489, 7106, 8130, 9666, 7747,
    9539, 9923, 7877, 9029, 8391, 8903, 9415, 9032, 9672, 7882, 8266, 9674, 7883, 8243, 8371, 8116, 8244, 8500, 8501, 9397,
    9653, 8502, 9014, 9142, 9910, 8631, 8759, 8887, 9015, 9143, 8248, 8376, 8760, 8888, 9528, 8249, 8377, 8633, 8761, 8889,
    9017, 9273, 9401, 9785, 7354, 7994, 8250, 8378, 8506, 9018, 9146, 9274, 9658, 9786, 7995, 8123, 8251, 8379, 8507, 8891,
    9019, 9659, 9787, 7484, 7868, 8124, 8252, 8380, 8508, 8764, 9020, 9148, 9404, 9532, 7485, 7741, 7997, 8253, 8765, 8893,
    9021, 9405, 9533, 9661, 6846, 7486, 7614, 7870, 8766, 9022, 9406, 9534, 7743, 7871, 8255, 8511, 9023, 9151, 9279, 9535,
    9791, 7872, 8128, 8384, 8768, 8896, 9408, 9664, 8385, 8897, 9025, 9409, 9537, 9793, 8386, 8898, 9282, 9410, 9794, 7875,
    8131, 8259, 8387, 8515, 8643, 8771, 9027, 9283, 7748, 8004, 8516, 8644, 8772, 8900, 9028, 8389, 8901, 9541, 9669, 8390,
    8518, 8774, 9030, 8647, 9159, 9543, 8776, 8904, 8265, 9546, 7755]
  #[172474, 26170, 25915, 26171, 91324, 42302, 287167, 24769, 24902, 25542, 24500, 24628, 25781, 41142, 24886, 25782, 42294, 26038, 25015, 25143,
    41911, 25655, 25783, 26039, 24504, 57656, 139704, 123448, 25528, 74808, 25784, 25912, 24377, 40889, 57401, 90297, 155961, 205241, 188985, 172729,
    90937, 123833, 107577, 58553, 25913, 26041, 24378, 40890, 24634, 90298, 188730, 123450, 189114, 222010, 189370, 91194, 91322, 25914, 26298, 24251,
    57147, 41019, 41147, 205115, 352699, 188987, 189115, 205627, 91067, 107579, 42171, 24124, 24380, 73660, 73788, 123068, 221500, 336316, 303676, 238268,
    287548, 254908, 156732, 58684, 26044, 26172, 40509, 40765, 73661, 204861, 368829, 221501, 238013, 352829, 320189, 238397, 156605, 123965, 189629, 189757,
    75197, 24254, 89918, 106430, 286782, 467134, 467262, 418238, 287294, 369342, 385854, 254910, 189502, 140478, 58814, 24255, 73535, 24511, 417855, 696511,
    221503, 352831, 221887, 254783, 271295, 238655, 173247, 58687, 58815, 40512, 24384, 221248, 221376, 41280, 385472, 254528, 254656, 189248, 222144, 238656,
    189632, 58688, 58816, 24641, 41281, 205249, 238145, 221889, 238401, 123841, 91201, 156865, 42305, 42433, 26177, 26305, 24642, 24898, 25026, 336450,
    320194, 156482, 41922, 173122, 58562, 26178, 26306, 24515, 24643, 24771, 24899, 25027, 172611, 58051, 25411, 41923, 25667, 24644, 41156, 57668,
    41412, 25284, 24773, 74053, 25157, 25285, 25413, 25669, 25670, 58566, 25287, 25799, 25929]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state217 : Colony := unpackColony
  #[59915, 66046, 77322, 67061, 64020, 63057, 78384, 65026, 66066, 66084, 78274, 68129, 71184, 55782, 63987, 67155, 71191, 77313, 66053, 79378,
    74237, 72195, 62947, 75278, 60902, 68040, 69065, 75222, 67074, 67123, 71149, 78265, 63955, 72204, 73224, 63949, 57884, 70082, 75283, 73135,
    73212, 60924, 71166, 74218, 71118, 71160, 76204, 63995, 69164, 69063, 62879, 71103, 74191, 66051, 65951, 75263, 75236, 76232, 68077, 65013,
    71112, 70132, 66967, 70122, 65043, 63981, 75215, 60887, 72134, 67070, 72136, 68056, 72185, 64059, 73242, 74263, 63979, 70130, 77265, 74240,
    74225, 73158, 65982, 73227, 72154, 63918, 67055, 74243, 63960, 73156, 60917, 72196, 64964, 79336, 67063, 72206, 69102, 75267, 66027, 73216,
    76248, 67057, 67059, 77315, 68086, 69171, 70100, 71153, 57860, 76305, 71179, 75187, 68159, 67106, 75303, 79329, 69092, 61963, 74254, 67046,
    70166, 72146, 72156, 72177, 61917, 75340, 66012, 63064, 62978, 70135, 75211, 76262, 68091, 73254, 64993, 76213, 77305, 70173, 72110, 73198,
    68163, 72267, 74165, 71169, 70065, 62932, 76273, 68072, 75293, 71192, 70151, 73203, 72183, 66031, 68078, 74230, 67130, 67048, 70125, 68101,
    70117, 78357, 67085, 69056, 74177, 69144, 73241, 78321, 70185, 72170, 77306, 73178, 74194, 79358, 66034, 66063, 70154, 74279, 72186, 63973,
    69141, 73233, 60941, 72232, 75195, 73238, 66015, 74239, 67030, 71235, 61936, 77232, 72201, 70144, 71189, 71116, 69125, 70141, 74277, 77341,
    70164, 74234, 71142, 74178, 76279, 73215, 55790, 64996, 75213, 61964, 62956, 80336, 78325, 72148, 56856, 73218, 74267, 72159, 68071, 73234,
    67066, 67095, 60959, 71175, 72246, 67068, 75240, 68044, 76265, 65984, 63956, 81376, 71145, 63997, 65037, 70108, 73176, 65049, 69105, 64013,
    68098, 70163, 78346, 68063, 61986, 71159, 74270, 65997, 66972, 69072, 62924, 64972, 73221, 60936, 77385, 69118, 67035, 71095, 72138, 80402,
    74311, 69048, 68061, 76217, 69101, 69053, 78313, 67045, 77260, 71173, 66077, 69161, 75226, 64974, 65007, 68046, 76218, 66071, 73271, 71222,
    69085, 68069, 66004, 75201, 71129, 77224, 68081, 59849, 80384, 75249, 78305, 58881, 77329, 71213, 70200, 68015, 75174, 78254, 75246, 77254,
    66086, 78363, 73250, 63932, 69040, 75225, 71141, 70089, 74189, 67065, 81368, 78280, 63989, 65068, 77295, 77263, 66007, 73194, 65047, 58878,
    70138, 69146, 80410, 71108, 67028, 78273, 74196, 62941, 76288, 68137, 67102, 66011, 73186, 74170, 57831, 79323, 62967, 79383, 69090, 61979,
    70183, 75318, 64940, 62884, 67037, 74192, 69076, 62953, 79288, 70129, 66044, 78296, 61940, 62972, 67081, 73208, 67101, 73256, 68106, 70186,
    78259, 72143, 65002, 76235, 62942, 78343, 75331, 75327, 71092, 70081, 76241, 66001, 71136, 77284, 69113, 62980, 58860, 76281, 69148, 73277,
    69022, 75202, 69074, 76206, 66018, 67039, 72175, 62959, 71134, 74251, 77302, 66059, 76287, 69155, 64027, 68139, 74246, 68126, 65075, 75323,
    75193, 68116, 68017, 65972, 68029, 71125, 79280, 65992, 75216, 76245, 64984, 63985, 66025, 65004, 65061, 67092, 79393, 67096, 76312, 72269,
    73259, 67990, 79307, 68031, 67026, 71155, 74215, 70110, 58854, 72162, 70171, 71186, 73223, 76294, 69162, 74282, 66094, 71198, 70219, 74298,
    74287, 68036, 66988, 74156, 69060, 60889, 75245, 65017, 68108, 76296, 76325, 66089, 70189, 70205, 75308, 66986, 75199, 65974, 73142, 76242,
    61919, 64986, 68054, 69115, 73182, 76254, 77290, 60914, 60919, 77286, 69139, 77319, 60926, 65034, 75274, 65059, 71194, 70174, 69183, 75310,
    63908, 66984, 76208, 67017, 67004, 72124, 68049, 73169, 73172, 72164, 75232, 59901, 76268, 66032, 61956, 69181, 66995, 67011, 78283, 69083,
    78286, 64982, 76259, 78294, 75230, 62963, 76270, 78331, 69123, 78326, 67078, 72222, 68142, 69179, 73275, 76347, 68145, 64929, 65953, 75177,
    70073, 73145, 77240, 76225, 73160, 79312, 74200, 61920, 61929, 64000, 69128, 79368, 72208, 71201, 67113, 74288, 71225, 76360]
  #[8649, 7227, 7355, 7738, 7100, 9797, 8137, 8757, 7364, 8136, 7625, 9417, 7624, 8264, 7752, 7236, 8008, 7108, 7992, 10048,
    9924, 9652, 7481, 8009, 9780, 7609, 7230, 6976, 7618, 7750, 7753, 8010, 8627, 9140, 9141, 8758, 7610, 10046, 7491, 7619,
    10051, 7749, 9671, 7881, 9673, 8394, 9268, 7989, 9909, 7612, 7358, 6847, 7487, 10047, 7105, 7106, 9666, 7877, 8391, 9672,
    7882, 8266, 9674, 7883, 8243, 8500, 9910, 9015, 8376, 7354, 7484, 6846, 7486, 8386, 7875, 7748, 8004, 9669, 8774, 9030,
    9543, 8904, 8265, 9546, 7860, 7988, 8372, 8245, 8373, 9525, 9781, 7990, 8374, 8630, 9270, 9398, 9526, 9654, 9782, 8119,
    8247, 8375, 9271, 9399, 9655, 9783, 8120, 8504, 8632, 9016, 9144, 9272, 9400, 9656, 9784, 9912, 7353, 8121, 8505, 9145,
    9657, 8122, 8634, 8762, 8890, 9402, 9530, 9914, 7483, 8635, 8763, 9147, 9275, 9403, 9531, 10043, 7740, 7996, 8636, 8892,
    9276, 9660, 10044, 6973, 7229, 7357, 7613, 7869, 8125, 8381, 8509, 8637, 9149, 9277, 9789, 7742, 7998, 8126, 8254, 8382,
    8510, 8638, 8894, 9150, 9278, 9662, 9790, 9918, 7615, 7999, 8127, 8383, 8639, 8767, 8895, 9407, 9663, 7232, 7360, 7488,
    7616, 7744, 8000, 8256, 8512, 8640, 9024, 9152, 9280, 9536, 9792, 7745, 7873, 8129, 8257, 8513, 8641, 8769, 9153, 9281,
    9665, 9921, 10049, 8002, 8258, 8514, 8642, 8770, 9026, 9154, 9922, 10050, 7363, 8003, 8899, 9155, 9411, 9795, 7620, 8260,
    8388, 9156, 9284, 9412, 9668, 8261, 8517, 8645, 8773, 9157, 9285, 9413, 8006, 8262, 8646, 9158, 9286, 9414, 9542, 8775,
    9031, 9287, 8648, 8393, 9161, 9545, 7754]
  #[25527, 107449, 91195, 24125, 188865, 140098, 41142, 24886, 25270, 25782, 58678, 26038, 41399, 25655, 25783, 25911, 24504, 57656, 156088, 139832,
    25528, 91192, 42168, 26168, 24377, 40889, 73785, 90297, 155961, 205241, 188985, 172729, 107321, 107577, 58553, 42297, 42425, 26169, 40762, 40890,
    41018, 90298, 205114, 172474, 123450, 189114, 222010, 205754, 91194, 91322, 42298, 26170, 40635, 57147, 57403, 41147, 221499, 352699, 188987, 205499,
    222011, 91067, 58555, 25915, 26171, 24380, 90044, 73788, 139452, 221500, 336316, 303676, 254652, 287548, 254908, 156732, 91324, 75068, 26044, 26172,
    24253, 40765, 90045, 204861, 385213, 237885, 254397, 369213, 320189, 254781, 156605, 123965, 206013, 206141, 91581, 23998, 24254, 89918, 106430, 286782,
    467134, 483646, 418238, 320062, 369342, 385854, 254910, 205886, 140478, 42302, 58814, 26174, 24255, 73535, 24511, 417855, 712895, 221503, 303551, 369215,
    221887, 271167, 287679, 255039, 173247, 58687, 75199, 40512, 221248, 221376, 57664, 385472, 270912, 254656, 205632, 254912, 255040, 189632, 58688, 58816,
    24001, 24129, 24513, 24641, 24769, 41281, 238145, 221889, 254785, 140225, 107585, 156865, 42305, 42433, 26177, 41026, 24770, 24898, 25026, 352834,
    352962, 58306, 173122, 58562, 26178, 42690, 24515, 24643, 41155, 24899, 25027, 188995, 58051, 25411, 58307, 42051, 24644, 41156, 57668, 41412,
    24645, 90437, 25029, 41541, 25285, 25413, 25541, 42053, 25542, 58566, 25159, 25799]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state218 : Colony := unpackColony
  #[58893, 67064, 78344, 67067, 64026, 63055, 78394, 64004, 67088, 66090, 79296, 68139, 71194, 56800, 65009, 68177, 72209, 77323, 66059, 80400,
    74231, 73217, 61925, 76296, 59876, 68038, 69075, 74196, 66052, 66101, 71143, 78263, 62933, 72198, 73222, 63943, 57878, 69060, 74261, 72109,
    73206, 60930, 70140, 75240, 72136, 71158, 76210, 65017, 69170, 68037, 63897, 72121, 75209, 67073, 64925, 74237, 75230, 76242, 68083, 65019,
    71122, 70126, 67985, 69100, 64021, 63975, 76233, 59861, 71108, 66044, 72146, 68066, 72195, 63037, 74264, 75281, 62957, 69108, 77275, 74238,
    74223, 72132, 64956, 74249, 71132, 62892, 66029, 75265, 63970, 73162, 60911, 72202, 64970, 79346, 66037, 73224, 68076, 74245, 65005, 73214,
    76246, 67055, 68081, 76293, 67060, 70193, 70106, 71151, 57866, 76315, 70157, 76209, 69177, 68128, 74277, 79339, 69098, 62985, 73228, 68064,
    69140, 71124, 72150, 72187, 61911, 75346, 66006, 63062, 61956, 71153, 74189, 77280, 67069, 72228, 65003, 76219, 77303, 70167, 73128, 72172,
    67141, 71245, 74171, 71179, 70063, 62926, 76283, 68070, 75299, 71190, 71169, 74225, 73201, 67049, 67052, 73204, 68152, 67046, 70119, 68107,
    70111, 78351, 67079, 69054, 74175, 69154, 73239, 78319, 70183, 71148, 78328, 74200, 73172, 80376, 67056, 65037, 71176, 73253, 71164, 63979,
    69147, 73231, 60935, 72242, 76217, 72212, 67033, 75257, 68048, 72257, 61934, 77230, 72211, 70154, 71183, 71110, 69131, 70147, 74283, 77335,
    70170, 73212, 70116, 75200, 77297, 74233, 54764, 64990, 75207, 61970, 62962, 80346, 78331, 72142, 56866, 74240, 73245, 73177, 69089, 74256,
    68088, 66069, 59933, 72193, 71220, 67074, 75250, 68050, 76275, 65994, 63950, 81386, 71155, 64003, 65043, 70114, 73174, 65059, 69103, 64007,
    69120, 71185, 77324, 69081, 63008, 70133, 75288, 65991, 66966, 69070, 62918, 64978, 73227, 60946, 77383, 68092, 66013, 72113, 71116, 81424,
    75329, 69058, 68055, 76227, 69107, 69047, 78311, 67039, 77266, 71167, 66071, 69159, 76248, 63948, 63981, 67020, 75196, 65045, 72245, 72240,
    69091, 68063, 65998, 75199, 71139, 77234, 68079, 59847, 80382, 75259, 78315, 58879, 77327, 71207, 70198, 69033, 76192, 77228, 76264, 76228,
    65060, 79385, 74272, 63926, 69038, 75223, 71147, 70099, 74183, 67063, 81378, 78290, 63995, 65062, 78313, 76237, 67025, 74216, 66065, 59896,
    71160, 68124, 81432, 71102, 67022, 78271, 74190, 62935, 76286, 68135, 68120, 64989, 72164, 75192, 58849, 78301, 63985, 78357, 70112, 60957,
    71201, 74292, 64934, 62890, 67031, 74202, 69082, 62951, 79298, 70139, 66038, 78306, 61946, 62966, 67091, 73218, 67095, 73254, 69128, 71208,
    79281, 73161, 66024, 75213, 63960, 77317, 74309, 76345, 71086, 70091, 76239, 66011, 71134, 77290, 69111, 62974, 58866, 76291, 69142, 73271,
    67996, 76224, 70096, 75180, 64996, 68057, 73193, 61933, 72152, 75273, 76276, 67081, 77305, 68133, 65049, 69161, 73220, 69144, 64053, 74301,
    75191, 68122, 68027, 65966, 68023, 71131, 79278, 66002, 75214, 76251, 64994, 63983, 66035, 65010, 65055, 67098, 79391, 67106, 76322, 72263,
    74281, 69008, 78285, 69049, 66004, 72177, 73189, 69084, 59872, 71140, 69149, 70164, 72197, 75268, 70184, 75304, 65068, 70172, 69197, 75320,
    73261, 68042, 66994, 74150, 69066, 60899, 75239, 65015, 68114, 76306, 76319, 66087, 70195, 70211, 75314, 68008, 74173, 66992, 74160, 77264,
    62937, 63964, 69072, 70137, 72156, 75228, 76268, 59892, 61937, 76260, 70161, 78337, 59900, 66056, 74252, 64037, 72216, 71192, 70201, 74284,
    63914, 66982, 76206, 67027, 67010, 72130, 68059, 73179, 73166, 72158, 75242, 59907, 76262, 66030, 61962, 69175, 68017, 68033, 77261, 70105,
    79304, 63956, 75237, 79312, 74204, 61941, 77288, 77309, 70145, 77300, 68096, 73240, 67116, 68157, 72253, 77369, 68155, 64939, 65963, 75187,
    70083, 73155, 77238, 76235, 73158, 79310, 74198, 61918, 61939, 63998, 69126, 79366, 72206, 71211, 67123, 74286, 71235, 76358, 73144, 71088,
    64961, 78273, 66016, 74209, 60912, 78321, 69113, 60936, 79377, 66072, 72232]
  #[8649, 7227, 7355, 7738, 7100, 9797, 8137, 8757, 7364, 8136, 7625, 7624, 8264, 7752, 7236, 8008, 7108, 7992, 9652, 8009,
    9780, 7609, 7230, 6976, 7618, 7750, 7753, 8010, 9140, 10046, 7491, 7749, 9671, 7881, 9268, 9909, 7358, 6847, 10047, 7105,
    7106, 7877, 9672, 8266, 9674, 8500, 7354, 7484, 6846, 7486, 7875, 8004, 9669, 8774, 8265, 9546, 8372, 8245, 7990, 8119,
    9912, 7353, 7483, 10043, 10044, 7229, 7613, 9918, 7488, 7616, 7873, 10049, 7363, 7620, 9668, 8006, 8262, 9542, 9031, 8648,
    8393, 9161, 7754, 8370, 8498, 7859, 8371, 8116, 8244, 9396, 8117, 8501, 9013, 9269, 9397, 9653, 8246, 8502, 8886, 9142,
    7991, 8503, 8631, 8759, 8887, 9143, 9527, 9911, 8248, 8760, 8888, 9528, 7865, 7993, 8249, 8377, 8633, 8761, 8889, 9017,
    9273, 9401, 9529, 9785, 9913, 7866, 7994, 8250, 8378, 8506, 9018, 9146, 9274, 9658, 9786, 10042, 7611, 7739, 7867, 7995,
    8123, 8251, 8379, 8507, 8891, 9019, 9787, 9915, 10171, 6972, 7228, 7356, 7868, 8124, 8252, 8380, 8508, 8764, 9020, 9148,
    9404, 9532, 9788, 9916, 10172, 7741, 7997, 8253, 8765, 8893, 9021, 9405, 9533, 9661, 9917, 7614, 7870, 8766, 9022, 9406,
    9534, 7359, 7871, 8255, 8511, 9023, 9151, 9279, 9535, 9791, 9919, 7872, 8128, 8384, 8768, 8896, 9408, 9664, 7489, 7617,
    8001, 8385, 8897, 9025, 9409, 9537, 9793, 8130, 8898, 9282, 9410, 9538, 9794, 7107, 7235, 7747, 8131, 8259, 8387, 8515,
    8643, 8771, 9027, 9283, 9539, 9667, 8132, 8516, 8644, 8772, 8900, 9540, 8133, 8389, 8901, 9029, 8134, 8390, 8518, 8902,
    9798, 8007, 8519, 8647, 8903, 9159, 9415, 8520, 9288, 9416, 8777, 9033]
  #[57404, 140348, 287167, 26306, 24629, 25013, 41142, 24886, 25782, 75062, 26038, 57783, 25655, 42167, 25911, 74040, 156088, 139832, 41912, 91192,
    58552, 25912, 24377, 40889, 73785, 90297, 155961, 205241, 188985, 172729, 107321, 123833, 123961, 74937, 42297, 42425, 26169, 40762, 40890, 41018,
    90298, 221498, 188858, 139834, 189114, 222010, 205754, 91194, 91322, 42298, 26170, 40635, 57147, 24507, 57403, 41147, 221499, 369083, 205371, 221883,
    222011, 91067, 91195, 58555, 42299, 26171, 40764, 90044, 139452, 221500, 336316, 320060, 271036, 287548, 254908, 91324, 75068, 26044, 42556, 40509,
    24253, 40765, 90045, 221245, 401597, 254269, 270781, 369213, 336573, 254781, 156605, 140349, 206013, 206141, 91581, 24254, 89918, 122814, 303166, 483518,
    483646, 434622, 320062, 385726, 385854, 271294, 205886, 140478, 58686, 75198, 24255, 89919, 24511, 417855, 729279, 221503, 385599, 238271, 271167, 287679,
    271423, 173247, 75071, 75199, 26175, 24000, 40512, 24384, 221248, 237760, 57664, 385472, 270912, 254656, 222016, 271296, 271424, 206016, 58688, 58816,
    24129, 24513, 41025, 24769, 41281, 205249, 254529, 238273, 254785, 172993, 123969, 156865, 42305, 58817, 42561, 41026, 41154, 24898, 25026, 369218,
    369346, 156482, 58306, 189506, 58562, 26178, 24515, 41155, 24899, 41411, 188995, 58051, 25411, 74691, 42051, 24516, 24644, 41156, 74052, 57796,
    25540, 25668, 24645, 90437, 25029, 41541, 41669, 25541, 74821, 25030, 25158, 25414, 25542, 58566, 24903, 25159, 25799]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state219 : Colony := unpackColony
  #[58887, 67074, 78342, 66045, 63004, 62029, 77372, 63998, 67098, 65068, 79294, 67117, 70172, 56798, 65019, 68187, 72219, 76301, 65037, 80410,
    75249, 73227, 61919, 76294, 59882, 69056, 68053, 74202, 66046, 66107, 72161, 79281, 62939, 73216, 74240, 62917, 58896, 69054, 74267, 72115,
    74224, 61952, 70134, 75238, 72134, 72176, 75188, 65027, 68148, 68031, 63907, 72131, 75207, 67071, 64919, 74243, 76248, 75220, 67061, 63997,
    70100, 69100, 67983, 69094, 64015, 64993, 76231, 59855, 71114, 66050, 73168, 69088, 71173, 63031, 74262, 75279, 62951, 69102, 76253, 73212,
    75241, 72126, 64962, 74259, 71138, 62886, 66035, 75263, 62948, 72140, 59885, 73224, 63948, 80368, 66031, 73234, 68070, 74239, 64999, 72188,
    77264, 68073, 68091, 76287, 67054, 70191, 69084, 70125, 56844, 77337, 70151, 76219, 69175, 68126, 74271, 80361, 68076, 62983, 73222, 68062,
    69134, 71118, 71124, 73209, 60885, 74324, 64980, 64080, 61950, 71163, 74195, 77290, 67063, 72222, 63981, 77241, 78321, 71185, 73138, 72178,
    67135, 71239, 73149, 72201, 69037, 61900, 77305, 67044, 74277, 70164, 71167, 74235, 73211, 67059, 67046, 73198, 68150, 66020, 69093, 67085,
    71129, 77325, 66053, 68028, 75193, 70176, 74257, 79337, 69157, 71154, 78326, 74210, 73178, 80374, 67066, 65031, 71174, 73247, 71158, 65001,
    70169, 74249, 59909, 71220, 76215, 72206, 67031, 75267, 68046, 72267, 60908, 76204, 71189, 69132, 70157, 70084, 68109, 71169, 73261, 78353,
    71192, 73218, 70122, 75210, 77307, 74231, 54758, 63964, 76225, 60948, 63984, 81368, 79353, 71116, 57888, 74250, 73239, 73187, 69099, 74254,
    68086, 66063, 59939, 72203, 71226, 68096, 76272, 69072, 77297, 67016, 62924, 80364, 70133, 62981, 66065, 71136, 72148, 66081, 70121, 65025,
    69130, 71183, 77318, 69091, 63018, 70139, 75298, 64965, 65940, 68044, 63936, 63956, 72205, 61968, 76357, 68098, 66019, 72123, 71122, 81434,
    75327, 68036, 67029, 77249, 68085, 70065, 77285, 66013, 78288, 72185, 67089, 68133, 76258, 63954, 63987, 67026, 75190, 65051, 72239, 72250,
    68069, 67037, 64972, 76217, 70117, 76212, 69097, 60865, 79356, 74237, 77293, 57853, 78345, 70181, 69172, 69043, 76202, 77234, 76262, 76234,
    65066, 79395, 74282, 62900, 70056, 76241, 72169, 69077, 75201, 68081, 82400, 79312, 62973, 64036, 78323, 76243, 67023, 74226, 66075, 59906,
    71170, 68130, 81442, 70076, 65996, 79289, 73164, 61909, 75260, 67109, 68118, 64995, 72170, 75202, 58847, 78307, 63995, 78363, 70110, 60951,
    71199, 74286, 63908, 61868, 66005, 73180, 68060, 61925, 80320, 69117, 67056, 79328, 60924, 61940, 66069, 72196, 68113, 74272, 69138, 71206,
    79291, 73171, 66022, 75219, 63958, 77323, 74315, 76355, 72104, 71113, 75213, 67033, 70108, 78312, 70129, 61948, 59888, 75269, 70160, 74289,
    67990, 76222, 70106, 75186, 65002, 68055, 73203, 61939, 72150, 75271, 76282, 67079, 77315, 68139, 65047, 69171, 73214, 69142, 64059, 74295,
    76209, 69144, 69049, 64940, 66997, 72153, 78252, 67024, 74188, 75229, 66016, 62957, 65013, 63988, 64029, 68120, 80409, 66084, 77344, 73281,
    74291, 69018, 78291, 69047, 66010, 72175, 73195, 69078, 59870, 71134, 69155, 70158, 72191, 75274, 70194, 75314, 65074, 70178, 69203, 75318,
    73255, 67020, 65972, 73124, 70088, 59877, 74213, 66033, 67092, 77328, 75293, 67105, 71217, 69189, 74292, 68006, 74167, 67002, 74170, 77262,
    62935, 63970, 69082, 70147, 72162, 75222, 76274, 59898, 61947, 76266, 70171, 78347, 59894, 66066, 74246, 64043, 72214, 71202, 70211, 74278,
    62892, 65956, 77224, 68049, 65988, 71108, 69081, 72157, 74184, 71132, 76264, 60929, 75236, 65004, 60940, 70193, 68015, 68043, 77255, 70115,
    79302, 63962, 75243, 79322, 74198, 61935, 77286, 77303, 70143, 77294, 68106, 73250, 67122, 68163, 72259, 77367, 69177, 65961, 66985, 74165,
    71105, 72133, 78256, 77257, 74176, 78284, 73172, 60892, 60917, 65016, 70144, 80384, 71180, 72233, 68145, 75304, 70213, 77376, 73142, 71086,
    64971, 78283, 66014, 74219, 60910, 78331, 69123, 60934, 79387, 66070, 72230, 79376, 68017, 73152, 69065, 64985, 78297, 71145, 62961, 69104,
    64000, 61960, 75281, 65057, 66088, 69160, 71209, 72240, 73264, 68153, 70200]
  #[7227, 7355, 9797, 8137, 7364, 8136, 7625, 7624, 8264, 7752, 7236, 8008, 9652, 8009, 9780, 7609, 7230, 6976, 7750, 7753,
    8010, 9140, 10046, 7749, 6847, 7105, 7106, 7877, 8266, 9674, 8500, 7354, 6846, 7875, 9669, 8265, 9546, 7353, 7483, 10044,
    7229, 10049, 7363, 7620, 9668, 9542, 8648, 8393, 9161, 7754, 7859, 8371, 8244, 9396, 9269, 8246, 9142, 7991, 8759, 9911,
    10042, 7611, 9915, 10171, 6972, 7228, 9916, 9919, 7872, 8128, 7489, 8001, 7107, 7235, 7747, 9667, 8134, 8518, 9798, 8007,
    8903, 9159, 8520, 8777, 9033, 8626, 7987, 8115, 8499, 9524, 7861, 7989, 8629, 8885, 9141, 9525, 8374, 8630, 9014, 9270,
    9398, 9526, 9654, 9782, 9910, 9015, 9271, 9399, 9783, 7480, 7864, 8120, 8376, 8504, 8632, 9016, 9144, 9272, 9400, 9784,
    8121, 8505, 9145, 9657, 7482, 8122, 8634, 8762, 8890, 9402, 9530, 9914, 8635, 8763, 9147, 9275, 9403, 9531, 9659, 7612,
    7740, 7996, 8636, 8892, 9276, 9660, 6845, 7869, 8125, 8381, 8509, 8637, 9149, 9277, 9789, 10173, 7742, 7998, 8126, 8254,
    8382, 8510, 8638, 8894, 9150, 9278, 9662, 9790, 7487, 7743, 7999, 8127, 8383, 8639, 8767, 8895, 9407, 9663, 7744, 8000,
    8256, 8512, 8640, 9024, 9152, 9280, 9536, 9792, 9920, 7233, 7361, 7745, 8129, 8257, 8513, 8641, 8769, 9153, 9281, 9665,
    7234, 7746, 8002, 8258, 8386, 8514, 8642, 8770, 9026, 9154, 9666, 9922, 10050, 10178, 7619, 8003, 8899, 9155, 9411, 9923,
    10179, 7876, 8260, 8388, 9028, 9156, 9284, 9412, 8261, 8517, 8645, 8773, 9157, 9285, 9413, 8646, 9030, 9158, 9286, 9414,
    7879, 8775, 9287, 9543, 9799, 8392, 8776, 8904, 9032, 9544, 8905, 7882, 8522, 9418]
  #[25528, 188857, 320189, 418238, 42178, 25285, 24372, 24629, 25013, 41142, 25782, 91446, 26038, 24887, 74167, 25399, 25655, 42167, 42295, 26295,
    24504, 74040, 156088, 139832, 25272, 25400, 91192, 74936, 25912, 24377, 57273, 73785, 106681, 172345, 188985, 189113, 107321, 123833, 123961, 91321,
    42297, 58809, 42553, 40762, 40890, 41018, 123066, 221498, 205242, 139834, 189114, 222010, 222138, 107578, 107706, 42298, 42554, 40635, 57147, 73787,
    41147, 221499, 385467, 205371, 238267, 222011, 91067, 91195, 58555, 58683, 24252, 40764, 90044, 73788, 139452, 237884, 369084, 320060, 271036, 303932,
    254908, 156732, 91324, 75068, 42428, 42556, 23869, 40509, 24253, 40765, 106429, 221245, 401597, 270653, 303549, 385597, 271165, 172989, 140349, 206013,
    206141, 107965, 26429, 24126, 106302, 122814, 303166, 499902, 500030, 336446, 385726, 385854, 271294, 222270, 140478, 58686, 75198, 26174, 24127, 24255,
    106303, 40895, 434239, 745663, 221503, 287167, 385599, 238271, 287551, 320447, 271423, 189631, 91455, 75199, 26175, 26303, 23872, 40384, 40512, 237632,
    254144, 57664, 385472, 287296, 287424, 222016, 271296, 287808, 206016, 58688, 75200, 24513, 41025, 24769, 57665, 205249, 270913, 254657, 271169, 189377,
    140353, 173249, 42305, 58817, 42561, 24002, 73794, 57538, 41282, 25026, 369218, 369346, 156482, 74690, 205890, 26178, 24515, 41155, 24899, 41411,
    205379, 74435, 41795, 74691, 42051, 26435, 41028, 41156, 90436, 57796, 25156, 41924, 42052, 90437, 41541, 25541, 74821, 24902, 41414, 41542,
    25286, 25670, 58566, 25799]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state220 : Colony := unpackColony
  #[59905, 66052, 77316, 66039, 63010, 62035, 77366, 62972, 66076, 65062, 78268, 67111, 70166, 57816, 66041, 67165, 71197, 76295, 65043, 79388,
    75259, 74249, 62937, 75268, 58860, 69054, 68047, 75224, 67064, 65085, 72171, 79279, 61917, 73214, 74238, 62923, 58906, 70072, 73245, 73137,
    74222, 61950, 71152, 76256, 71108, 72186, 75194, 66049, 68154, 69049, 62885, 73153, 74181, 66045, 65937, 75265, 76246, 75226, 67067, 64003,
    70106, 69106, 69001, 68068, 62989, 65003, 77249, 60873, 70092, 67072, 73178, 69086, 71167, 64049, 75280, 76297, 63969, 68076, 76259, 73206,
    75251, 71100, 65984, 73237, 72160, 63904, 67057, 74237, 62942, 72134, 59879, 73222, 63942, 80366, 67049, 74256, 69088, 75257, 66017, 72182,
    77274, 68071, 67069, 77305, 66028, 69165, 69090, 70119, 56850, 77335, 71169, 75197, 68149, 69144, 75289, 80371, 68082, 61957, 72196, 69080,
    68108, 72136, 71130, 73219, 60879, 74318, 64986, 64078, 60924, 72185, 73173, 76268, 66037, 73240, 63975, 77251, 78319, 71195, 74160, 71156,
    68153, 70213, 73143, 72211, 69043, 61894, 77303, 67038, 74283, 70170, 70141, 73213, 72189, 68081, 68064, 72172, 67124, 66014, 69099, 67079,
    71139, 77331, 66059, 68022, 75191, 70186, 74267, 79347, 69151, 72176, 77300, 75232, 74200, 79348, 68088, 64005, 72192, 72221, 70132, 64999,
    70179, 74247, 59903, 71214, 75189, 73224, 68049, 74245, 67020, 73289, 60902, 76210, 71183, 69138, 70163, 70078, 68115, 71179, 73267, 78363,
    71190, 74240, 69100, 74188, 78329, 73205, 55776, 63958, 76235, 60942, 63982, 81366, 79351, 71110, 57886, 75272, 72213, 72165, 70121, 73228,
    67060, 65037, 58917, 71181, 72248, 68094, 76282, 69070, 77295, 67026, 62918, 80358, 70127, 62987, 66063, 71134, 72142, 66079, 70131, 65023,
    70152, 72201, 78336, 70113, 64040, 71161, 76320, 64971, 65934, 68050, 63946, 63950, 72199, 61966, 76363, 69120, 64997, 73145, 72144, 82456,
    76345, 68042, 67023, 77259, 68091, 70075, 77291, 66007, 78298, 72195, 67087, 68127, 75236, 62932, 65009, 66004, 74164, 64029, 73257, 71228,
    68063, 67031, 64978, 76227, 70111, 76218, 69095, 60875, 79362, 74231, 77287, 57847, 78355, 70175, 69178, 70065, 77224, 78256, 77280, 75212,
    64044, 78373, 75304, 62894, 70066, 76239, 72179, 69083, 75199, 68079, 82410, 79310, 62967, 64030, 79345, 77265, 68041, 75248, 65053, 58884,
    70148, 67108, 80420, 70082, 65990, 79287, 73170, 61903, 75266, 67115, 67092, 63973, 71148, 76224, 57821, 77285, 65017, 77341, 69084, 61969,
    70173, 73260, 63902, 61862, 65999, 73186, 68054, 61931, 80330, 69123, 67054, 79326, 60918, 61946, 66075, 72202, 68111, 74270, 70160, 72224,
    80313, 72149, 67040, 76241, 64976, 78345, 73293, 77377, 72114, 71123, 75207, 67043, 70114, 78310, 70139, 61954, 59898, 75263, 70158, 74287,
    69008, 77240, 71128, 76208, 66024, 69073, 74225, 62961, 73168, 76289, 75260, 68097, 76293, 69161, 66065, 70193, 74232, 68116, 65081, 73269,
    76207, 69154, 69059, 64934, 67003, 72163, 78246, 67034, 74182, 75235, 66026, 62963, 65019, 63994, 64035, 68130, 80419, 66090, 77342, 73291,
    75313, 67996, 77269, 68021, 64988, 73193, 74217, 68052, 58844, 72152, 68133, 69132, 73209, 74252, 69172, 76336, 66096, 69156, 68181, 74292,
    72229, 67014, 65978, 73130, 70098, 59871, 74219, 66031, 67098, 77326, 75299, 67103, 71227, 69195, 74298, 66980, 73141, 65980, 75192, 76236,
    63953, 64992, 70104, 69125, 71140, 74196, 75252, 60920, 62969, 75244, 69149, 77325, 60912, 67088, 73220, 63021, 71188, 70180, 71233, 73252,
    62898, 65962, 77234, 68059, 65982, 71102, 69079, 72151, 74194, 71126, 76274, 60939, 75230, 65010, 60934, 70203, 69033, 69065, 78273, 69093,
    80320, 62940, 74221, 80344, 75216, 62953, 76260, 76277, 69117, 78312, 69128, 74272, 66100, 69185, 73281, 78385, 69187, 65971, 66995, 74171,
    71115, 72139, 78254, 77255, 74174, 78278, 73166, 60898, 60911, 65014, 70154, 80394, 71174, 72243, 68143, 75302, 70219, 77386, 72116, 70060,
    65993, 77261, 67032, 75241, 61928, 77309, 70145, 61952, 80409, 65044, 71204, 79374, 68027, 73150, 69075, 64995, 78307, 71155, 62971, 69102,
    63998, 61958, 75291, 65067, 66086, 69158, 71219, 72238, 73262, 68163, 70198, 72121, 79289, 64961, 68033, 78280, 78288, 63960, 76249, 62944,
    74209, 59880, 61937, 63985, 78321, 79353, 60944, 75320]
  #[7227, 9797, 8137, 7364, 8136, 7625, 7624, 8264, 7752, 8008, 9652, 8009, 9780, 7609, 7230, 6976, 7750, 7749, 6847, 7106,
    8266, 9674, 7354, 6846, 9669, 8265, 9546, 7353, 10044, 7229, 10049, 7363, 7620, 9542, 8393, 9161, 7754, 7859, 8371, 9396,
    9269, 7991, 10042, 6972, 7228, 7489, 7107, 7235, 7747, 9798, 9159, 8777, 8626, 7987, 8115, 8499, 9524, 7989, 9141, 9783,
    7480, 8376, 9784, 7482, 9659, 7612, 6845, 10173, 9920, 7233, 7361, 7234, 8002, 10050, 10178, 7619, 7876, 7879, 9287, 9543,
    9799, 8392, 8905, 7882, 8522, 9418, 8497, 8114, 8242, 8498, 8627, 7860, 7988, 7733, 8117, 8245, 8373, 8501, 8757, 9013,
    9653, 9781, 7862, 8502, 8758, 8375, 8503, 8631, 9143, 9527, 9655, 7608, 7992, 8248, 8760, 8888, 9528, 9656, 9912, 10040,
    7481, 7737, 7865, 7993, 8249, 8377, 8633, 8761, 8889, 9017, 9273, 9401, 9529, 9785, 7610, 7738, 7866, 7994, 8250, 8378,
    8506, 9018, 9146, 9274, 9658, 9786, 7099, 7739, 7867, 7995, 8123, 8251, 8379, 8507, 8891, 9019, 9787, 6844, 7484, 7868,
    8124, 8252, 8380, 8508, 8764, 9020, 9148, 9404, 9532, 9788, 10300, 7485, 7613, 7741, 7997, 8253, 8765, 8893, 9021, 9405,
    9533, 9661, 9917, 10045, 7486, 7614, 7870, 8766, 9022, 9406, 9534, 7231, 7615, 7871, 8255, 8511, 9023, 9151, 9279, 9535,
    9791, 7360, 7488, 7616, 8384, 8768, 8896, 9408, 9664, 10048, 7617, 8385, 8897, 9025, 9409, 9537, 9793, 7362, 7618, 8130,
    8898, 9282, 9410, 9794, 8131, 8259, 8387, 8515, 8643, 8771, 9027, 9283, 9795, 10051, 7492, 8004, 8132, 8516, 8644, 8772,
    8900, 9924, 10180, 8005, 8133, 8389, 8901, 9029, 7878, 8390, 8774, 8902, 9670, 8263, 8391, 8519, 8647, 9031, 9415, 9671,
    9160, 9672, 9289, 8650, 9290, 8523]
  #[57656, 26169, 26170, 40763, 42299, 140348, 89918, 24372, 24629, 25013, 41142, 24886, 25142, 25782, 91446, 26038, 24887, 90551, 25143, 25527,
    42039, 74935, 42295, 156088, 139832, 25272, 25400, 25528, 107576, 74936, 42296, 26168, 24377, 57273, 73785, 123065, 188729, 205241, 188985, 189113,
    123705, 123833, 123961, 91321, 58681, 58809, 57146, 40890, 57402, 139450, 237882, 205242, 139834, 205498, 238394, 238522, 107578, 107706, 58682, 23611,
    57019, 73787, 41147, 221499, 401851, 221755, 238267, 222011, 91067, 91195, 58555, 40764, 106428, 73788, 155836, 254268, 401852, 336444, 287420, 320316,
    254908, 107708, 91452, 58812, 58940, 56893, 24253, 40765, 106429, 237629, 417981, 287037, 319933, 385597, 320189, 287549, 172989, 156733, 222397, 206141,
    107965, 26173, 26429, 139198, 303166, 516286, 516414, 418238, 352830, 402110, 402238, 287678, 222270, 156862, 75070, 91582, 26302, 23871, 24127, 40639,
    106303, 40895, 434239, 762047, 237887, 287167, 385599, 238271, 303935, 336831, 287807, 206015, 91455, 75199, 26175, 23872, 40384, 56896, 254016, 270528,
    57664, 401856, 303680, 303808, 254784, 287680, 304192, 222400, 58688, 75200, 24001, 24513, 41025, 24769, 74049, 205249, 270913, 254657, 287553, 189377,
    156737, 173249, 42305, 75201, 42561, 24514, 73794, 57538, 57666, 25026, 385602, 369346, 156482, 74690, 205890, 42178, 26178, 24387, 24515, 24643,
    57539, 24899, 57795, 221763, 74435, 41795, 91075, 58435, 26051, 26435, 41028, 57540, 106820, 57796, 41540, 25412, 41924, 42052, 25796, 26436,
    90437, 41541, 25285, 41925, 74821, 24902, 41414, 57926, 25286, 25670, 58566, 24903, 25287]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state221 : Colony := unpackColony
  #[59903, 66046, 77322, 67057, 64032, 63057, 76340, 62978, 66082, 64036, 78274, 68129, 71184, 57814, 66039, 67159, 71191, 77313, 66065, 79382,
    74237, 74259, 62935, 75274, 58854, 68028, 69065, 75234, 67074, 65079, 73193, 80297, 61923, 72188, 73212, 63945, 59928, 70082, 73239, 73147,
    75240, 62968, 71162, 76254, 71114, 73208, 74172, 66059, 69176, 69047, 62891, 73163, 74175, 66051, 65935, 75263, 77264, 74204, 66045, 62981,
    69084, 68084, 69011, 68074, 62983, 63981, 77247, 60871, 70098, 67070, 72156, 70104, 72185, 64059, 75278, 76295, 63979, 68070, 77281, 74224,
    76273, 71094, 65982, 73231, 72158, 63902, 67067, 74243, 61916, 73152, 58853, 74240, 62916, 79340, 67059, 74254, 69098, 75267, 66015, 71156,
    78296, 67045, 67063, 77315, 66034, 69159, 68068, 69093, 57872, 78353, 71167, 75191, 68143, 69142, 75299, 79349, 67060, 61951, 72190, 69090,
    68102, 72134, 72152, 72197, 59853, 73292, 66008, 63052, 60930, 72183, 73179, 76274, 66031, 73250, 64993, 78273, 79337, 70173, 74170, 71150,
    68151, 70207, 74161, 71189, 68021, 62912, 78321, 66012, 73261, 71192, 70135, 73219, 72195, 68091, 68062, 72178, 67130, 64988, 68077, 66053,
    70117, 76309, 65037, 66996, 76209, 69164, 75289, 78325, 68125, 72174, 77294, 75230, 74210, 79342, 68086, 63999, 72202, 72227, 70138, 63973,
    71201, 75265, 60921, 70188, 75183, 73234, 68047, 74239, 67026, 73287, 59876, 75188, 70157, 68116, 69141, 71096, 67093, 72201, 72245, 79385,
    70164, 74250, 69094, 74194, 78327, 73199, 55774, 62932, 77257, 59916, 62956, 82384, 80369, 70084, 56860, 75270, 72207, 72171, 70119, 73222,
    67054, 65031, 58923, 71187, 72246, 67068, 77304, 68044, 76269, 68048, 63936, 79332, 69101, 61965, 67081, 70108, 71116, 65053, 71153, 66041,
    70162, 72199, 78346, 70111, 64038, 71171, 76330, 63949, 66952, 69072, 64968, 62924, 73217, 62984, 75341, 69130, 65003, 73143, 72142, 82466,
    76343, 67020, 65997, 76237, 69113, 69053, 78313, 64981, 79320, 71173, 66061, 67101, 75242, 62938, 65019, 66010, 74158, 64023, 73267, 71222,
    67037, 66005, 63956, 77249, 71129, 77240, 70113, 61897, 80384, 75249, 78305, 56821, 79377, 69149, 70200, 70063, 77222, 78266, 77290, 75218,
    64050, 78367, 75314, 63912, 71088, 75213, 73201, 68061, 76217, 69097, 81388, 80328, 61941, 65048, 79355, 77263, 68051, 75246, 65059, 58890,
    70154, 67102, 80414, 71104, 64964, 80305, 74192, 60877, 76288, 68137, 67086, 63967, 71154, 76222, 57827, 77279, 65027, 77335, 69078, 61979,
    70179, 73254, 62876, 62880, 64973, 74208, 67028, 62953, 79308, 68101, 68072, 80344, 59892, 60924, 67097, 73224, 69129, 73244, 70170, 72234,
    80323, 72155, 67038, 76251, 64986, 78343, 73299, 77375, 71092, 70101, 76225, 68065, 71136, 77284, 69117, 60932, 58876, 76281, 71176, 75305,
    69006, 77238, 71126, 76218, 66022, 69083, 74235, 62959, 73166, 76299, 75254, 68107, 76287, 69171, 66075, 70191, 74230, 68110, 65091, 73263,
    77225, 70176, 68037, 65952, 68025, 73185, 77220, 68056, 75200, 76257, 67048, 63985, 63997, 62972, 65057, 69152, 79397, 65068, 78360, 74313,
    75323, 68002, 77275, 68027, 64994, 73203, 74227, 68058, 58838, 72150, 68139, 69126, 73207, 74246, 69166, 76334, 66106, 69162, 68187, 74286,
    72223, 65988, 64956, 74152, 69076, 60889, 73197, 65005, 68120, 78344, 74277, 66077, 70205, 68173, 75320, 66974, 73135, 65974, 75202, 76242,
    63951, 64990, 70114, 69119, 71134, 74202, 75258, 60918, 62967, 75250, 69155, 77319, 60910, 67098, 73214, 63015, 71194, 70186, 71243, 73246,
    63920, 66984, 76212, 69081, 67000, 72120, 70097, 71125, 75216, 72144, 77296, 61961, 76248, 63988, 59908, 69181, 69043, 69063, 78271, 69087,
    80318, 62946, 74215, 80354, 75226, 62963, 76266, 76283, 69111, 78322, 69138, 74282, 66094, 69195, 73279, 78383, 68165, 64949, 65973, 73149,
    72137, 73161, 77228, 76229, 75192, 77252, 74184, 61920, 59885, 66032, 69132, 81416, 70148, 71221, 69161, 76320, 71241, 76364, 72110, 70066,
    65991, 77255, 67030, 75239, 61926, 77303, 70143, 61962, 80407, 65050, 71210, 80392, 69049, 72124, 68053, 66017, 79329, 70133, 63993, 70120,
    65016, 62976, 74269, 66089, 67104, 68132, 72241, 71212, 74280, 67141, 69172, 72131, 79299, 64971, 68043, 78278, 78286, 63958, 76259, 62942,
    74219, 59878, 61947, 63995, 78331, 79363, 60942, 75318, 78289, 63905, 65961, 69032, 70072, 74176, 70089, 73169, 57817, 72161, 61929, 80361,
    65008, 61952, 65041, 72208, 75281, 64024, 77336, 80416, 70193, 74288, 68153, 71224]
  #[9797, 8137, 8136, 7625, 7624, 8264, 7752, 8008, 9652, 6976, 7750, 7749, 6847, 8266, 9674, 7354, 6846, 9669, 8265, 9546,
    7353, 7229, 7620, 8393, 7859, 8371, 9396, 9269, 7991, 10042, 7228, 7489, 7107, 7747, 9159, 8115, 9524, 7989, 7480, 7482,
    6845, 10173, 7233, 7361, 7234, 8002, 10050, 10178, 7619, 7879, 9799, 8392, 8905, 7882, 9418, 8497, 8114, 8498, 8627, 7733,
    8117, 8373, 8501, 9013, 7608, 9912, 7481, 7610, 7738, 7099, 6844, 10300, 9917, 7486, 7231, 10048, 7362, 7492, 9924, 10180,
    7878, 8263, 8391, 9671, 8650, 9290, 8523, 8241, 8625, 7732, 8116, 8372, 7861, 8629, 9525, 9909, 8246, 8374, 8630, 9014,
    9142, 9270, 9398, 9526, 9654, 9782, 9910, 8247, 8759, 8887, 9015, 9271, 9399, 9911, 10039, 7736, 7864, 8120, 8504, 8632,
    9016, 9144, 9272, 9400, 8121, 8505, 9145, 9657, 9913, 10041, 8122, 8634, 8762, 8890, 9402, 9530, 10170, 7355, 7483, 8635,
    8763, 9147, 9275, 9403, 9531, 9915, 10043, 7996, 8636, 8892, 9276, 9660, 7357, 7869, 8125, 8381, 8509, 8637, 9149, 9277,
    9789, 10301, 7742, 7998, 8126, 8254, 8382, 8510, 8638, 8894, 9150, 9278, 9662, 9790, 9918, 10046, 7487, 7743, 7999, 8127,
    8383, 8639, 8767, 8895, 9407, 9663, 9919, 7744, 8000, 8256, 8512, 8640, 9024, 9152, 9280, 9536, 9792, 7745, 7873, 8129,
    8257, 8513, 8641, 8769, 9153, 9281, 9665, 9921, 7746, 8258, 8386, 8514, 8642, 8770, 9026, 9154, 9666, 8003, 8899, 9155,
    9411, 9667, 9923, 10307, 8260, 8388, 9028, 9156, 9284, 9412, 9540, 9796, 10052, 7877, 8261, 8517, 8645, 8773, 9157, 9285,
    9413, 8006, 8262, 8518, 8646, 9030, 9158, 9286, 9414, 8135, 8775, 8903, 8520, 8648, 8776, 8904, 8649, 9545, 9673, 8395]
  #[91192, 172601, 222138, 303932, 40509, 122814, 40512, 140098, 25794, 41542, 26037, 24630, 41142, 24886, 25142, 42166, 107830, 26038, 41271, 90551,
    25527, 58423, 74935, 58679, 26039, 26167, 24632, 57656, 156088, 139832, 25272, 41784, 25528, 74936, 42296, 26040, 42552, 24377, 73657, 73785,
    123065, 205113, 205241, 189113, 140089, 140217, 123961, 91321, 58681, 58809, 26169, 24250, 57146, 40890, 57402, 139450, 254266, 205242, 156218, 221882,
    238394, 107578, 107706, 58682, 57019, 40763, 90171, 57531, 237883, 418235, 238139, 254651, 238395, 91067, 91195, 58555, 58683, 23740, 24124, 40764,
    122812, 90172, 155836, 270652, 418236, 352828, 287420, 254908, 156732, 124092, 91452, 75196, 58940, 26300, 40637, 40765, 106429, 237629, 417981, 303421,
    336317, 385597, 320189, 303933, 172989, 156733, 222397, 222525, 107965, 26173, 26301, 106302, 319550, 532670, 516414, 418238, 352830, 418494, 418622, 287678,
    238654, 173246, 91454, 107966, 26174, 26302, 23871, 23999, 24127, 40639, 106303, 57279, 450623, 778431, 237887, 287167, 401983, 254655, 320319, 336831,
    287807, 222399, 91455, 75199, 26175, 23872, 40384, 40640, 254016, 270528, 74048, 401856, 303680, 303808, 254784, 304064, 320576, 238784, 75072, 75200,
    24001, 24129, 24513, 41025, 41153, 90433, 221633, 287297, 254657, 303937, 205761, 156737, 173249, 42305, 75201, 42561, 73794, 57538, 57666, 41410,
    385602, 385730, 91074, 205890, 26178, 26306, 40899, 24643, 90307, 41283, 57795, 238147, 74435, 41795, 91075, 58435, 26179, 26435, 41028, 57540,
    123204, 74180, 57924, 25412, 41924, 42052, 25796, 24645, 90437, 25029, 57925, 25285, 41925, 74821, 24902, 57798, 41670, 25414, 58566, 25926,
    25031, 25159, 25799]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state222 : Colony := unpackColony
  #[58877, 67064, 78344, 67055, 64042, 63055, 76334, 61956, 67104, 64030, 77252, 68139, 71194, 58832, 65013, 68177, 72209, 77323, 66063, 80400,
    74231, 73237, 63953, 74252, 59872, 68022, 69075, 74212, 66052, 66097, 73191, 80307, 60901, 72182, 73206, 63955, 59938, 69060, 72213, 72125,
    75250, 62978, 72184, 75228, 70092, 73218, 74178, 67081, 69186, 68021, 63913, 74185, 73149, 67073, 64909, 74237, 77274, 74210, 66039, 62975,
    69090, 68090, 67989, 69096, 64001, 63975, 78265, 59845, 71120, 66044, 72150, 70102, 72195, 63037, 76296, 75269, 62957, 69088, 77279, 74222,
    76283, 72112, 64956, 72205, 73176, 64920, 68089, 75265, 61910, 73150, 58847, 74238, 62922, 79346, 68081, 73228, 70120, 74245, 67033, 71162,
    78306, 67039, 66037, 76293, 67056, 70177, 68062, 69099, 57870, 78363, 70141, 74165, 67117, 68116, 76321, 79355, 67066, 60925, 73208, 70112,
    67076, 71108, 72162, 72203, 59859, 73286, 66018, 63046, 59908, 73201, 74201, 75252, 67049, 74272, 65003, 78283, 79335, 70167, 75192, 72168,
    67125, 69181, 74159, 71183, 68015, 62910, 78319, 66006, 73267, 71190, 71153, 74241, 73217, 67069, 69080, 71156, 68152, 64982, 68083, 66059,
    70111, 76303, 65043, 67002, 76207, 69170, 75287, 78331, 68119, 73192, 78312, 74204, 75232, 78316, 67060, 62973, 71180, 73249, 71160, 63979,
    71211, 75275, 60931, 70194, 76201, 74256, 67021, 75257, 66004, 74305, 59870, 75194, 70163, 68122, 69147, 71094, 67099, 72211, 72251, 79383,
    70170, 75272, 68068, 73172, 77301, 72173, 56792, 62926, 77255, 59922, 62962, 82394, 80367, 70078, 56866, 76288, 73225, 71149, 71137, 72196,
    66028, 66049, 57901, 70165, 71220, 67074, 77302, 68050, 76263, 68058, 63946, 79326, 69107, 61971, 67091, 70114, 71110, 65047, 71151, 66051,
    71184, 71173, 77324, 69085, 65056, 70149, 75308, 63943, 66962, 69070, 64966, 62918, 73215, 62982, 75335, 70152, 66025, 72117, 73160, 81444,
    77361, 67014, 65991, 76231, 69111, 69047, 78311, 64987, 79318, 71167, 66067, 67095, 74220, 61916, 66041, 64988, 73132, 62997, 74289, 72240,
    67031, 65999, 63950, 77259, 71139, 77250, 70123, 61907, 80382, 75259, 78315, 56815, 79387, 69143, 70198, 71081, 76196, 77244, 76268, 76240,
    65072, 79385, 76336, 63910, 71098, 75207, 73199, 68055, 76227, 69095, 81394, 80326, 61947, 65058, 80377, 76237, 67029, 76264, 64037, 59912,
    71176, 68120, 81432, 71114, 64970, 80315, 74202, 60871, 76286, 68135, 68104, 64985, 72176, 77240, 58849, 78297, 64005, 76309, 68052, 63001,
    69157, 72228, 62882, 62890, 64979, 74206, 67022, 62951, 79314, 68107, 68070, 80342, 59898, 60918, 67107, 73222, 69127, 73250, 69148, 71212,
    79301, 71133, 68056, 77273, 63964, 77317, 72277, 76349, 71086, 70107, 76235, 68075, 71134, 77290, 69123, 60926, 58870, 76291, 71186, 75303,
    67980, 76212, 70100, 75196, 67040, 70105, 73213, 61933, 72140, 75277, 76272, 69129, 77305, 70193, 65053, 69165, 73204, 67084, 66113, 72237,
    77235, 70186, 68043, 65962, 68035, 73195, 77226, 68066, 75198, 76267, 67046, 63983, 64003, 62966, 65067, 69162, 79403, 65062, 78370, 74323,
    74301, 66980, 76253, 67005, 63972, 74225, 75249, 67036, 57812, 73168, 69161, 68100, 72181, 73220, 68140, 77352, 67128, 70184, 69209, 73260,
    73241, 65982, 64950, 74150, 69082, 60899, 73203, 65011, 68130, 78354, 74283, 66071, 70211, 68167, 75330, 65948, 74153, 64948, 76224, 77264,
    64969, 66008, 69092, 68093, 72152, 75224, 76280, 61936, 63985, 74228, 68133, 78337, 61928, 66076, 74232, 64033, 72216, 71208, 72265, 72220,
    63930, 66982, 76218, 69079, 67010, 72118, 70095, 71131, 75214, 72154, 77294, 61959, 76246, 63994, 59902, 69175, 70065, 68037, 79289, 68061,
    79292, 61924, 73189, 79332, 76248, 61941, 75244, 75261, 68085, 79344, 70160, 75304, 65068, 70217, 72253, 77357, 68171, 64943, 65979, 73143,
    72147, 73159, 77222, 76223, 75190, 77246, 74194, 61930, 59879, 66030, 69138, 81426, 70142, 71215, 69159, 76318, 71239, 76370, 71084, 69044,
    67009, 78273, 68048, 76257, 62944, 76277, 69117, 62984, 79381, 64028, 70188, 80402, 69059, 72130, 68047, 66027, 79339, 70127, 63991, 70130,
    65014, 62986, 74263, 66087, 67102, 68126, 72239, 71206, 74278, 67147, 69178, 73153, 80321, 65993, 69065, 79296, 79304, 64976, 75237, 63960,
    75241, 60896, 62969, 65017, 77309, 78341, 61960, 74292, 78299, 63915, 65971, 69030, 70070, 74174, 70099, 73179, 57827, 72171, 61939, 80371,
    65006, 61950, 65051, 72206, 75291, 64022, 77334, 80414, 70203, 74286, 68163, 71222, 66993, 68024, 69048, 70080, 62928, 75217, 62936, 64992,
    77281, 78321, 60936, 65033, 74264, 66089, 68145, 75313, 75320]
  #[8137, 7625, 7624, 8264, 7752, 8008, 6976, 7750, 7749, 6847, 8266, 9674, 6846, 9669, 8265, 9546, 7353, 7229, 7620, 8393,
    9396, 7991, 10042, 8115, 9524, 7480, 7482, 6845, 7233, 10178, 7619, 7879, 9799, 9418, 8497, 8114, 8498, 8627, 7733, 8117,
    8501, 7610, 7738, 7099, 6844, 10300, 7231, 7362, 7492, 10180, 7878, 8650, 9290, 7732, 8116, 8372, 9525, 9909, 9014, 9782,
    9910, 9911, 7736, 10170, 7355, 7483, 7357, 10301, 8000, 9921, 7746, 10307, 9796, 7877, 8262, 8135, 8648, 8776, 8904, 9673,
    8395, 8369, 8626, 7987, 7860, 7988, 8244, 8500, 8245, 8757, 9141, 9397, 9653, 10037, 7990, 8118, 8502, 8758, 8886, 10038,
    8119, 8375, 8503, 8631, 9143, 9527, 9655, 9783, 7992, 8248, 8760, 8888, 9528, 9656, 9784, 10040, 7609, 7737, 7865, 7993,
    8249, 8377, 8633, 8761, 8889, 9017, 9273, 9401, 9529, 9785, 7226, 7866, 7994, 8250, 8378, 8506, 9018, 9146, 9274, 9658,
    9786, 10298, 6971, 7227, 7611, 7739, 7867, 7995, 8123, 8251, 8379, 8507, 8891, 9019, 9659, 9787, 7356, 7484, 7740, 7868,
    8124, 8252, 8380, 8508, 8764, 9020, 9148, 9404, 9532, 9788, 9916, 10044, 7485, 7613, 7741, 7997, 8253, 8765, 8893, 9021,
    9405, 9533, 9661, 10045, 7102, 7614, 7870, 8766, 9022, 9406, 9534, 7359, 7615, 7871, 8255, 8511, 9023, 9151, 9279, 9535,
    9791, 7488, 7616, 7872, 8128, 8384, 8768, 8896, 9408, 9664, 9920, 7617, 8385, 8897, 9025, 9409, 9537, 9793, 10049, 10177,
    8130, 8898, 9282, 9410, 9538, 9794, 9922, 7491, 8131, 8259, 8387, 8515, 8643, 8771, 9027, 9283, 9795, 10051, 7876, 8004,
    8132, 8516, 8644, 8772, 8900, 10308, 7365, 8133, 8901, 9029, 9541, 8134, 8774, 8902, 9542, 8007, 8519, 8647, 9415, 9160,
    7881, 8521, 9161, 9289, 9417, 8394, 9162]
  #[24758, 24887, 74167, 123448, 91322, 40635, 106428, 58812, 42051, 42182, 25269, 26037, 24630, 41270, 25014, 41526, 25398, 42166, 107830, 26038,
    24631, 24759, 41911, 58423, 74935, 75063, 26039, 26167, 26295, 24632, 24760, 57656, 172472, 25272, 41784, 25528, 91192, 74936, 58680, 42424,
    42552, 26296, 26424, 24377, 90041, 73785, 139449, 205113, 221625, 188985, 189113, 140089, 140217, 123961, 91321, 58681, 58809, 26169, 24122, 57146,
    57274, 57402, 139450, 270650, 205242, 172602, 221882, 254778, 222138, 107578, 58682, 40763, 24507, 90171, 73915, 254267, 434619, 238139, 271035, 238395,
    107451, 107579, 58555, 75067, 26043, 23740, 23868, 23996, 24124, 24252, 57148, 90172, 155836, 270652, 434620, 352828, 287420, 303932, 254908, 156732,
    140476, 91452, 75324, 42684, 56893, 40637, 40765, 122813, 270397, 417981, 303421, 352701, 401981, 320189, 320317, 189373, 156733, 238781, 238909, 107965,
    58941, 26301, 24126, 106302, 139198, 319550, 532670, 516414, 418238, 352830, 434878, 435006, 320446, 255038, 189630, 107838, 124350, 26302, 23871, 40383,
    40511, 40639, 106303, 57279, 467007, 794815, 254271, 287167, 418367, 271039, 320319, 353215, 304191, 222399, 107839, 75199, 26175, 26431, 23872, 40384,
    56896, 40640, 270400, 286912, 74048, 401856, 303680, 303808, 271168, 320448, 320576, 238784, 91456, 75200, 24129, 41025, 57537, 106817, 221633, 287297,
    271041, 320321, 222145, 156737, 189633, 58689, 91585, 42561, 73794, 57538, 74050, 57794, 401986, 385730, 140098, 91074, 222274, 25794, 26178, 26306,
    40899, 24643, 106691, 41283, 74179, 238147, 74435, 41795, 91075, 26179, 26435, 41028, 73924, 139588, 74180, 57924, 25412, 58308, 42052, 25796,
    24517, 106821, 41413, 57925, 58053, 41925, 91205, 26053, 74182, 57926, 41670, 25414, 25670, 25926, 41415, 25159, 25800]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state223 : Colony := unpackColony
  #[58883, 67074, 78342, 68073, 63020, 62029, 75308, 61950, 67114, 65048, 77258, 67117, 70172, 58842, 65007, 68187, 72219, 76301, 67081, 80410,
    75249, 73231, 63951, 74246, 59870, 66996, 68053, 74206, 66046, 66095, 72165, 81329, 60895, 71156, 74224, 64977, 60960, 69054, 72207, 72119,
    76272, 64000, 72182, 75222, 70098, 72196, 73156, 67079, 70208, 68027, 63923, 74183, 73155, 67071, 64903, 74243, 78296, 73188, 67057, 61949,
    68068, 69112, 67995, 69106, 63999, 64993, 78263, 59851, 71130, 66050, 71124, 71120, 71173, 63043, 76294, 75275, 62951, 69098, 76253, 75240,
    77305, 72110, 64962, 72211, 73186, 64918, 68087, 75263, 60884, 72124, 57821, 73212, 63944, 78324, 68091, 73222, 70118, 74239, 67031, 70140,
    79328, 66013, 66031, 76287, 67066, 70175, 67036, 68077, 56844, 79385, 70135, 74159, 67111, 68110, 76331, 78333, 66044, 60931, 73206, 70110,
    67082, 71114, 73184, 73225, 60881, 72260, 67040, 64064, 59914, 73211, 74211, 75258, 67059, 74282, 63981, 79305, 78309, 71185, 75202, 72166,
    67119, 69187, 75177, 70157, 66989, 63928, 79337, 64980, 72245, 70164, 71163, 74251, 73227, 67063, 69090, 71150, 68150, 66000, 67061, 65037,
    71129, 75277, 66065, 68024, 75181, 68148, 74261, 79353, 69137, 73202, 78322, 74198, 75230, 78310, 67054, 62979, 71186, 73259, 71170, 65001,
    72233, 76297, 61953, 71216, 76199, 74254, 67027, 75267, 66010, 74315, 58844, 74172, 69141, 69144, 70169, 70068, 68121, 71189, 71229, 78357,
    71192, 75270, 68074, 73178, 77295, 72179, 56790, 61900, 76229, 58900, 63984, 81372, 79341, 71096, 55844, 76298, 73235, 71155, 71147, 72190,
    66034, 66059, 57895, 70159, 71226, 68096, 78320, 69072, 75237, 69080, 64968, 80344, 68085, 62993, 66069, 71136, 70084, 64021, 70125, 65029,
    71182, 71179, 77318, 69079, 65054, 70155, 75302, 62917, 65940, 68044, 65984, 63936, 72189, 61956, 76353, 70162, 66023, 72123, 73170, 81450,
    77371, 68032, 64965, 75205, 70129, 70065, 77285, 66009, 80336, 72185, 65045, 68113, 74214, 61922, 66039, 64994, 73138, 62991, 74299, 72250,
    66005, 64973, 62924, 76237, 70117, 78272, 71145, 62929, 81400, 74237, 77293, 57833, 78365, 70161, 69172, 71091, 76202, 77250, 76274, 76250,
    65070, 79395, 76334, 62884, 70076, 76225, 74217, 67029, 77249, 70113, 80372, 79300, 60925, 66080, 80387, 76243, 67035, 76262, 64043, 59922,
    71174, 68118, 81442, 72136, 63948, 79293, 73180, 61889, 75260, 67109, 68114, 64983, 72174, 77238, 58847, 78295, 64011, 76315, 68058, 63011,
    69163, 72222, 63904, 61868, 63957, 75224, 65996, 61925, 78292, 67085, 67044, 79316, 58876, 59892, 66085, 74240, 70145, 72228, 69154, 71218,
    79295, 71139, 68054, 77271, 63970, 77323, 72271, 76343, 72104, 69085, 77257, 67053, 70108, 78312, 68101, 59900, 59888, 75269, 72208, 76321,
    67986, 76206, 70094, 75190, 67038, 70115, 73219, 61939, 72146, 75283, 76270, 69139, 77315, 70191, 65059, 69159, 73198, 67090, 66111, 72243,
    76213, 69164, 67021, 66984, 67013, 72173, 78248, 69088, 76216, 77289, 66020, 62957, 65025, 61940, 66089, 68140, 78381, 64036, 79392, 75345,
    74295, 66986, 76247, 67011, 63966, 74235, 75247, 67042, 57818, 73166, 69171, 68094, 72187, 73214, 68134, 77350, 67138, 70194, 69219, 73254,
    73251, 67000, 63924, 75168, 68060, 59877, 72181, 63989, 69152, 79376, 73261, 67089, 71233, 69185, 74308, 65942, 74163, 64954, 76222, 77262,
    64979, 66006, 69086, 68099, 72150, 75234, 76278, 61946, 63995, 74222, 68139, 78347, 61926, 66082, 74230, 64031, 72214, 71206, 72275, 72226,
    64952, 65956, 77240, 70097, 65988, 71092, 69069, 72153, 74188, 73176, 76268, 62977, 77264, 62972, 60920, 70193, 70063, 68031, 79287, 68067,
    79298, 61930, 73195, 79338, 76258, 61935, 75250, 75255, 68079, 79354, 70170, 75314, 65074, 70227, 72247, 77363, 69193, 63917, 64957, 74161,
    73169, 74177, 78240, 75197, 76208, 76220, 75216, 62952, 58853, 65004, 68116, 82448, 71160, 70189, 68133, 77336, 70213, 77392, 71078, 69038,
    67019, 78271, 68046, 76255, 62942, 76283, 69111, 62994, 79387, 64022, 70182, 79380, 68037, 71108, 69065, 67049, 78317, 69101, 65009, 71152,
    66032, 61964, 73237, 67105, 66076, 67100, 71213, 70180, 75296, 68169, 70200, 73163, 80319, 65991, 69063, 79306, 79314, 64986, 75243, 63958,
    75239, 60906, 62967, 65027, 77303, 78335, 61970, 74286, 79321, 62893, 64949, 70048, 69044, 75192, 69077, 72157, 56805, 73193, 60917, 79349,
    66024, 62968, 66073, 71180, 74269, 65040, 78352, 79388, 69181, 75304, 67141, 70196, 67003, 68022, 69046, 70078, 62926, 75227, 62934, 64990,
    77291, 78331, 60934, 65043, 74262, 66099, 68155, 75323, 75318, 71080, 77225, 65968, 65976, 73145, 72128, 80321, 75209, 78281, 61905, 77273,
    60896, 65016, 80376, 59905, 69120, 69128, 73240, 74272, 77353, 75328]
  #[8137, 7625, 7624, 7752, 8008, 6976, 7750, 7749, 6847, 8266, 9674, 6846, 8265, 7353, 7229, 7620, 9396, 6845, 7619, 9799,
    9418, 8114, 8627, 7733, 7610, 6844, 10300, 7231, 7362, 7878, 8650, 7732, 8116, 9909, 9782, 9910, 7736, 10170, 7357, 10301,
    9921, 10307, 7877, 8135, 9673, 8395, 8369, 8626, 7987, 8244, 8500, 8757, 9397, 10037, 7990, 7609, 7737, 9786, 10298, 6971,
    7227, 7611, 10044, 7485, 7613, 7102, 8128, 9920, 10049, 10177, 7491, 7876, 10308, 7365, 8007, 9161, 9289, 9417, 8394, 9162,
    8113, 8370, 8243, 8628, 9268, 9652, 7861, 7989, 8885, 9269, 8246, 8374, 8630, 9142, 9270, 9398, 9526, 9654, 7863, 8247,
    8759, 8887, 9015, 9271, 9399, 10039, 7608, 7864, 8120, 8376, 8504, 8632, 9016, 9144, 9272, 9400, 9912, 8121, 8505, 9145,
    9657, 9913, 7354, 8122, 8634, 8762, 8890, 9402, 9530, 9914, 8635, 8763, 9147, 9275, 9403, 9531, 9915, 10299, 7228, 7612,
    7996, 8636, 8892, 9276, 9660, 7101, 7869, 8125, 8381, 8509, 8637, 9149, 9277, 9789, 9917, 7358, 7742, 7998, 8126, 8254,
    8382, 8510, 8638, 8894, 9150, 9278, 9662, 9790, 9918, 10046, 10174, 7487, 7743, 7999, 8127, 8383, 8639, 8767, 8895, 9407,
    9663, 9919, 10047, 7744, 8256, 8512, 8640, 9024, 9152, 9280, 9536, 9792, 7489, 7745, 7873, 8129, 8257, 8513, 8641, 8769,
    9153, 9281, 9665, 7490, 7874, 8002, 8258, 8386, 8514, 8642, 8770, 9026, 9154, 9666, 10050, 7875, 8003, 8899, 9155, 9411,
    9539, 9923, 10179, 7108, 8260, 8388, 9028, 9156, 9284, 9412, 9540, 7237, 8005, 8261, 8389, 8517, 8645, 8773, 9157, 9285,
    9413, 9925, 8390, 8518, 8646, 9030, 9158, 9286, 9414, 9670, 8391, 8775, 9031, 9287, 9543, 7880, 8520, 9288, 9416, 8777,
    9033, 8522, 9034, 8651]
  #[25527, 25400, 74937, 40895, 385472, 205249, 74691, 25668, 24757, 24374, 24758, 41270, 25014, 57910, 25270, 25398, 42166, 124214, 26038, 24503,
    41143, 41271, 74167, 25399, 58423, 91319, 75063, 26039, 26167, 26295, 24504, 41016, 24760, 74040, 172472, 123448, 25272, 41912, 91192, 91320,
    58680, 58808, 42552, 26296, 40761, 106425, 73785, 139449, 205113, 221625, 188985, 189113, 140089, 156601, 123961, 58681, 75193, 26297, 23994, 24250,
    73530, 73658, 73786, 139450, 287034, 221626, 188986, 221882, 254778, 238522, 107578, 91322, 58682, 26042, 26170, 23611, 23739, 40635, 40763, 24507,
    106555, 90299, 254267, 451003, 238139, 287419, 238395, 107451, 107579, 74939, 91451, 23740, 23868, 40508, 24252, 57148, 122812, 106556, 155836, 287036,
    434620, 369212, 303804, 320316, 254908, 173116, 156860, 91452, 58812, 91708, 42684, 73277, 57021, 40765, 139197, 286781, 434365, 319805, 369085, 401981,
    336573, 336701, 205757, 173117, 255165, 238909, 107965, 75325, 42685, 40510, 122686, 139198, 335934, 532670, 516414, 434622, 352830, 451262, 451390, 320446,
    255038, 206014, 107838, 124350, 26302, 23871, 56767, 56895, 40639, 106303, 467007, 811199, 270655, 287167, 418367, 287423, 336703, 369599, 304191, 238783,
    107839, 75199, 26175, 26303, 56768, 73280, 40640, 270400, 303296, 90432, 303680, 320192, 271168, 336832, 336960, 255168, 91456, 91584, 24129, 41025,
    73921, 106817, 287297, 287425, 320321, 222145, 173121, 189633, 75073, 91585, 42561, 24258, 24386, 24514, 73794, 73922, 90434, 57794, 418370, 402114,
    156482, 91074, 238658, 25794, 42562, 26306, 40899, 41027, 106691, 41283, 74179, 270915, 74435, 58179, 42051, 26179, 26307, 26435, 57412, 73924,
    155972, 90564, 57924, 25412, 74692, 25796, 26308, 24517, 24773, 123205, 57797, 57925, 58053, 41925, 91205, 25925, 90566, 74310, 41670, 25414,
    25670, 42182, 25926, 41415, 25159, 25287, 24776, 25160]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def state224 : Colony := unpackColony
  #[57861, 66052, 77316, 68071, 63026, 62023, 75314, 60924, 68136, 65058, 78280, 67123, 70166, 57820, 63981, 67165, 71197, 76295, 67091, 79388,
    75259, 72205, 64969, 73220, 60888, 67002, 68047, 73180, 67064, 65069, 72159, 81339, 59869, 71162, 74222, 64975, 60958, 70072, 73225, 73137,
    76282, 64010, 73200, 74196, 71120, 72202, 73162, 68097, 70218, 67005, 64945, 73157, 74177, 66045, 65921, 75265, 78306, 73182, 67055, 61955,
    68062, 69110, 66973, 70128, 62973, 65003, 77237, 58829, 70108, 67072, 71130, 71118, 71167, 64065, 75268, 74253, 63969, 70120, 76259, 75250,
    77303, 73128, 65984, 73233, 72164, 63892, 67061, 74237, 60890, 72130, 57827, 73206, 63954, 78330, 67069, 72196, 71136, 75257, 68049, 70146,
    79338, 66007, 67049, 77305, 68088, 71193, 67030, 68083, 56838, 79383, 71153, 73133, 66085, 67084, 75309, 78327, 66038, 59909, 72180, 69084,
    66060, 70092, 73194, 73223, 60879, 72254, 67050, 64062, 60936, 72189, 75233, 76280, 68081, 75304, 63975, 79303, 78303, 71195, 76224, 73184,
    66093, 68165, 75175, 70163, 66983, 63938, 79335, 64986, 72251, 70170, 72185, 75273, 74249, 66037, 70112, 72168, 67124, 66010, 67067, 65043,
    71139, 75271, 66063, 68034, 75187, 68154, 74255, 79351, 69135, 74224, 79344, 75216, 74204, 79328, 66028, 61957, 70164, 74281, 70148, 64999,
    72243, 76307, 61951, 71226, 77217, 73228, 66005, 74245, 64988, 75337, 58838, 74178, 69147, 69154, 70179, 70062, 68131, 71183, 71223, 78351,
    71190, 76288, 69096, 74200, 78313, 71157, 57808, 61906, 76223, 58906, 63982, 81366, 79347, 71094, 55838, 75276, 74257, 72177, 70125, 73208,
    67056, 67081, 58913, 69133, 70204, 68094, 78318, 69070, 75231, 69078, 64966, 80354, 68091, 62991, 66075, 71134, 70078, 64027, 70119, 65035,
    72200, 70157, 78336, 68053, 66072, 71177, 74276, 62923, 65934, 68050, 65994, 63946, 72183, 61962, 76363, 71184, 67041, 73145, 72148, 80428,
    76349, 68030, 64971, 75211, 70139, 70075, 77291, 66019, 80346, 72195, 65039, 68111, 73188, 60900, 65013, 63972, 74160, 61965, 75321, 73272,
    65999, 64979, 62918, 76231, 70111, 78282, 71155, 62939, 81410, 74231, 77287, 57831, 78359, 70159, 69178, 70069, 75180, 76228, 75252, 77272,
    66088, 78373, 77352, 62878, 70082, 76235, 74215, 67023, 77259, 70123, 80378, 79306, 60919, 66078, 79365, 77265, 66013, 77280, 65065, 60944,
    72192, 67092, 80420, 72146, 63942, 79287, 73186, 61887, 75266, 67115, 69136, 63957, 73192, 76212, 59865, 77269, 62989, 77337, 67036, 64033,
    70185, 73240, 63914, 61874, 63951, 75222, 65990, 61919, 78298, 67079, 67038, 79322, 58870, 59886, 66091, 74238, 70155, 72234, 68132, 70196,
    80313, 72161, 69072, 78289, 64992, 78345, 71245, 77361, 72114, 69091, 77255, 67059, 70114, 78310, 68107, 59906, 59898, 75263, 72206, 76319,
    66964, 77224, 71112, 74164, 68056, 69093, 74241, 62961, 71124, 74261, 77288, 70161, 76293, 69165, 64037, 70177, 72172, 68112, 67129, 73265,
    76219, 69170, 67015, 66994, 67019, 72167, 78258, 69086, 76226, 77299, 66014, 62963, 65023, 61946, 66087, 68146, 78375, 64030, 79402, 75343,
    73269, 65964, 75221, 68033, 64984, 73213, 76265, 66020, 58840, 72140, 70193, 69112, 71165, 74232, 69152, 78368, 66116, 69172, 68197, 72228,
    74273, 67010, 63930, 75166, 68054, 59871, 72175, 63995, 69162, 79386, 73267, 67087, 71243, 69195, 74314, 66960, 75185, 63932, 77240, 76236,
    66001, 67024, 68060, 69121, 73168, 74212, 77296, 62968, 65017, 73196, 69161, 77325, 62944, 67104, 73204, 63005, 71188, 72224, 73297, 73248,
    64962, 65962, 77250, 70095, 65982, 71086, 69063, 72163, 74182, 73174, 76262, 62987, 77274, 62966, 60930, 70203, 69037, 69049, 78261, 67045,
    80320, 60908, 74217, 80360, 75236, 62953, 74228, 76273, 67053, 80376, 69148, 76336, 64052, 69205, 71221, 78385, 69203, 63923, 64951, 74159,
    73179, 74175, 78250, 75203, 76206, 76214, 75214, 62950, 58847, 65010, 68122, 82458, 71158, 70195, 68127, 77346, 70207, 77390, 72096, 70056,
    65997, 79289, 67020, 75229, 63960, 75261, 68085, 64016, 80409, 62996, 71200, 79374, 68043, 71102, 69075, 67047, 78323, 69107, 65007, 71150,
    66030, 61970, 73243, 67103, 66070, 67094, 71207, 70174, 75294, 68179, 70198, 74185, 79293, 67009, 68037, 80328, 80336, 63964, 74221, 64976,
    76257, 61928, 63985, 66049, 76277, 79353, 60948, 73260, 79319, 62899, 64943, 70058, 69050, 75190, 69083, 72151, 56799, 73191, 60911, 79355,
    66034, 62978, 66083, 71174, 74263, 65050, 78362, 79394, 69175, 75302, 67135, 70190, 65981, 69040, 68020, 69052, 63944, 76249, 63952, 66008,
    76269, 77309, 61952, 64021, 75280, 65077, 67133, 74301, 74292, 71078, 77235, 65966, 65974, 73155, 72126, 80331, 75219, 78291, 61915, 77283,
    60894, 65014, 80374, 59915, 69118, 69126, 73238, 74270, 77363, 75326, 66984, 64952, 75193, 78264, 71104, 78272, 60881, 62928, 70097, 76241,
    58848, 59872, 61920, 68073, 75240, 61937, 76296, 72209, 72216, 71208, 76328, 67136, 70208]
  #[8137, 7625, 7624, 7752, 6976, 7750, 7749, 6847, 8266, 6846, 8265, 7353, 6845, 7619, 9799, 8627, 6844, 10300, 7231, 7878,
    8650, 7732, 8116, 9909, 10170, 7357, 10301, 9921, 10307, 8135, 9673, 8395, 8369, 8626, 7987, 8500, 10037, 7609, 10298, 6971,
    10044, 7485, 7102, 9920, 10049, 10177, 7491, 10308, 7365, 8007, 9161, 9417, 8394, 9162, 8113, 8370, 8243, 8628, 9268, 9652,
    7863, 7608, 7354, 10299, 7228, 7101, 7358, 10174, 9666, 10050, 7875, 9411, 10179, 7108, 7237, 9925, 8390, 9158, 8391, 9543,
    8520, 8777, 8522, 8651, 8112, 8242, 8498, 8499, 7860, 7988, 8756, 8884, 9524, 9780, 8373, 8629, 9013, 9525, 9653, 9781,
    8118, 8502, 8758, 8886, 9014, 10166, 7991, 8119, 8375, 8503, 8631, 9143, 9527, 9655, 9783, 9911, 7992, 8248, 8760, 8888,
    9528, 9656, 9784, 10040, 7481, 7865, 7993, 8249, 8377, 8633, 8761, 8889, 9017, 9273, 9401, 9529, 9785, 7098, 7738, 7866,
    7994, 8250, 8378, 8506, 9018, 9146, 9274, 9658, 10042, 7355, 7483, 7867, 7995, 8123, 8251, 8379, 8507, 8891, 9019, 9659,
    9787, 10043, 10171, 7100, 7356, 7484, 7740, 7868, 8124, 8252, 8380, 8508, 8764, 9020, 9148, 9404, 9532, 9788, 9916, 7741,
    7997, 8253, 8765, 8893, 9021, 9405, 9533, 9661, 7486, 7614, 7870, 8766, 9022, 9406, 9534, 7359, 7615, 7871, 8255, 8511,
    9023, 9151, 9279, 9535, 9791, 10175, 7360, 7488, 7616, 7872, 8000, 8384, 8768, 8896, 9408, 9664, 10048, 7105, 8001, 8385,
    8897, 9025, 9409, 9537, 9793, 7746, 8130, 8898, 9282, 9410, 9794, 9922, 10306, 8131, 8259, 8387, 8515, 8643, 8771, 9027,
    9283, 9667, 9795, 10051, 6980, 7236, 8004, 8132, 8516, 8644, 8772, 8900, 9668, 9924, 10180, 8133, 8901, 9029, 9541, 9669,
    9797, 10181, 8134, 8262, 8774, 8902, 9542, 8263, 8519, 8647, 8903, 9415, 9671, 8392, 8648, 8776, 8904, 9032, 9544, 7753,
    8521, 8649, 8778, 8523, 8652]
  #[74935, 26168, 172602, 42298, 24124, 303421, 238781, 24126, 58689, 140098, 41795, 41669, 25525, 24374, 24758, 41270, 25014, 57910, 25270, 25398,
    58550, 124214, 26038, 26166, 24631, 57527, 41271, 90551, 25143, 25399, 25527, 58423, 75063, 26039, 26295, 24504, 41016, 41144, 90424, 172472,
    123448, 25400, 41912, 107576, 91320, 75064, 75192, 26296, 57145, 106425, 90169, 155833, 205113, 221625, 205369, 189113, 140089, 156601, 123961, 91321,
    75065, 75193, 26297, 26425, 89914, 90042, 73786, 139450, 319802, 238010, 221882, 271162, 238522, 107578, 124090, 26042, 26170, 23611, 40123, 40635,
    40763, 24507, 122939, 90299, 254267, 467387, 254523, 287419, 238395, 123835, 107579, 74939, 91451, 26171, 24252, 73532, 139196, 122940, 155836, 287036,
    434620, 385596, 320188, 336700, 271292, 189500, 173244, 107836, 75196, 91708, 59068, 23997, 73277, 57021, 57149, 139197, 286781, 450749, 369085, 418365,
    336573, 353085, 205757, 189501, 238909, 124349, 91709, 42685, 24254, 122686, 155582, 352318, 549054, 516414, 451006, 352830, 467646, 467774, 320446, 271422,
    206014, 107838, 140734, 42686, 23871, 56767, 73279, 57023, 106303, 40895, 467007, 827583, 287039, 287167, 418367, 303807, 336703, 385983, 320575, 238783,
    107839, 75199, 26175, 26303, 23872, 56768, 89664, 40640, 286784, 319680, 90432, 401856, 303680, 320192, 287552, 353216, 336960, 287936, 107840, 91584,
    40513, 57409, 90305, 106817, 205249, 287297, 287425, 336705, 238529, 173121, 206017, 91585, 42561, 24258, 40770, 24514, 73794, 90306, 90434, 57794,
    451138, 402114, 107458, 238658, 25794, 42562, 26306, 24387, 40899, 57411, 106691, 57667, 90563, 270915, 74435, 91075, 42051, 26179, 26307, 26435,
    57412, 73924, 172356, 90564, 57924, 25284, 25412, 74692, 42052, 25796, 26180, 26308, 24517, 24645, 24773, 123205, 74181, 74309, 41925, 91205,
    25797, 24774, 106950, 107078, 41670, 25414, 25670, 42182, 25926, 41415, 41543, 25287, 25415, 25799]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem solution : ∀ n, 28 ≤ n → Nat.nth matesAt (n - 1) = n + 128 := by
  have lateReach156 : colony 156 = state156 := checkpoint156
  have step156 : advanceBy 3 state156 = state159 := by
    apply eqOfSameColony
    decide +kernel
  have mating156 : allMating 3 state156 = true := by decide +kernel
  have reach159 : colony 159 = state159 := by
    rw [show 159 = 156 + 3 by decide, colony_add, lateReach156, step156]
  have step159 : advanceBy 3 state159 = state162 := by
    apply eqOfSameColony
    decide +kernel
  have mating159 : allMating 3 state159 = true := by decide +kernel
  have reach162 : colony 162 = state162 := by
    rw [show 162 = 159 + 3 by decide, colony_add, reach159, step159]
  have step162 : advanceBy 3 state162 = state165 := by
    apply eqOfSameColony
    decide +kernel
  have mating162 : allMating 3 state162 = true := by decide +kernel
  have reach165 : colony 165 = state165 := by
    rw [show 165 = 162 + 3 by decide, colony_add, reach162, step162]
  have step165 : advanceBy 3 state165 = state168 := by
    apply eqOfSameColony
    decide +kernel
  have mating165 : allMating 3 state165 = true := by decide +kernel
  have reach168 : colony 168 = state168 := by
    rw [show 168 = 165 + 3 by decide, colony_add, reach165, step165]
  have step168 : advanceBy 3 state168 = state171 := by
    apply eqOfSameColony
    decide +kernel
  have mating168 : allMating 3 state168 = true := by decide +kernel
  have reach171 : colony 171 = state171 := by
    rw [show 171 = 168 + 3 by decide, colony_add, reach168, step168]
  have step171 : advanceBy 3 state171 = state174 := by
    apply eqOfSameColony
    decide +kernel
  have mating171 : allMating 3 state171 = true := by decide +kernel
  have reach174 : colony 174 = state174 := by
    rw [show 174 = 171 + 3 by decide, colony_add, reach171, step171]
  have step174 : advanceBy 3 state174 = state177 := by
    apply eqOfSameColony
    decide +kernel
  have mating174 : allMating 3 state174 = true := by decide +kernel
  have reach177 : colony 177 = state177 := by
    rw [show 177 = 174 + 3 by decide, colony_add, reach174, step174]
  have step177 : advanceBy 3 state177 = state180 := by
    apply eqOfSameColony
    decide +kernel
  have mating177 : allMating 3 state177 = true := by decide +kernel
  have reach180 : colony 180 = state180 := by
    rw [show 180 = 177 + 3 by decide, colony_add, reach177, step177]
  have step180 : advanceBy 3 state180 = state183 := by
    apply eqOfSameColony
    decide +kernel
  have mating180 : allMating 3 state180 = true := by decide +kernel
  have reach183 : colony 183 = state183 := by
    rw [show 183 = 180 + 3 by decide, colony_add, reach180, step180]
  have step183 : advanceBy 3 state183 = state186 := by
    apply eqOfSameColony
    decide +kernel
  have mating183 : allMating 3 state183 = true := by decide +kernel
  have reach186 : colony 186 = state186 := by
    rw [show 186 = 183 + 3 by decide, colony_add, reach183, step183]
  have step186 : advanceBy 3 state186 = state189 := by
    apply eqOfSameColony
    decide +kernel
  have mating186 : allMating 3 state186 = true := by decide +kernel
  have reach189 : colony 189 = state189 := by
    rw [show 189 = 186 + 3 by decide, colony_add, reach186, step186]
  have step189 : advanceBy 3 state189 = state192 := by
    apply eqOfSameColony
    decide +kernel
  have mating189 : allMating 3 state189 = true := by decide +kernel
  have reach192 : colony 192 = state192 := by
    rw [show 192 = 189 + 3 by decide, colony_add, reach189, step189]
  have step192 : advanceBy 3 state192 = state195 := by
    apply eqOfSameColony
    decide +kernel
  have mating192 : allMating 3 state192 = true := by decide +kernel
  have reach195 : colony 195 = state195 := by
    rw [show 195 = 192 + 3 by decide, colony_add, reach192, step192]
  have step195 : advanceBy 3 state195 = state198 := by
    apply eqOfSameColony
    decide +kernel
  have mating195 : allMating 3 state195 = true := by decide +kernel
  have reach198 : colony 198 = state198 := by
    rw [show 198 = 195 + 3 by decide, colony_add, reach195, step195]
  have step198 : advanceBy 1 state198 = state199 := by
    apply eqOfSameColony
    decide +kernel
  have mating198 : allMating 1 state198 = true := by decide +kernel
  have reach199 : colony 199 = state199 := by
    rw [show 199 = 198 + 1 by decide, colony_add, reach198, step198]
  have step199 : advanceBy 1 state199 = state200 := by
    apply eqOfSameColony
    decide +kernel
  have mating199 : allMating 1 state199 = true := by decide +kernel
  have reach200 : colony 200 = state200 := by
    rw [show 200 = 199 + 1 by decide, colony_add, reach199, step199]
  have step200 : advanceBy 1 state200 = state201 := by
    apply eqOfSameColony
    decide +kernel
  have mating200 : allMating 1 state200 = true := by decide +kernel
  have reach201 : colony 201 = state201 := by
    rw [show 201 = 200 + 1 by decide, colony_add, reach200, step200]
  have step201 : advanceBy 1 state201 = state202 := by
    apply eqOfSameColony
    decide +kernel
  have mating201 : allMating 1 state201 = true := by decide +kernel
  have reach202 : colony 202 = state202 := by
    rw [show 202 = 201 + 1 by decide, colony_add, reach201, step201]
  have step202 : advanceBy 1 state202 = state203 := by
    apply eqOfSameColony
    decide +kernel
  have mating202 : allMating 1 state202 = true := by decide +kernel
  have reach203 : colony 203 = state203 := by
    rw [show 203 = 202 + 1 by decide, colony_add, reach202, step202]
  have step203 : advanceBy 1 state203 = state204 := by
    apply eqOfSameColony
    decide +kernel
  have mating203 : allMating 1 state203 = true := by decide +kernel
  have reach204 : colony 204 = state204 := by
    rw [show 204 = 203 + 1 by decide, colony_add, reach203, step203]
  have step204 : advanceBy 1 state204 = state205 := by
    apply eqOfSameColony
    decide +kernel
  have mating204 : allMating 1 state204 = true := by decide +kernel
  have reach205 : colony 205 = state205 := by
    rw [show 205 = 204 + 1 by decide, colony_add, reach204, step204]
  have step205 : advanceBy 1 state205 = state206 := by
    apply eqOfSameColony
    decide +kernel
  have mating205 : allMating 1 state205 = true := by decide +kernel
  have reach206 : colony 206 = state206 := by
    rw [show 206 = 205 + 1 by decide, colony_add, reach205, step205]
  have step206 : advanceBy 1 state206 = state207 := by
    apply eqOfSameColony
    decide +kernel
  have mating206 : allMating 1 state206 = true := by decide +kernel
  have reach207 : colony 207 = state207 := by
    rw [show 207 = 206 + 1 by decide, colony_add, reach206, step206]
  have step207 : advanceBy 1 state207 = state208 := by
    apply eqOfSameColony
    decide +kernel
  have mating207 : allMating 1 state207 = true := by decide +kernel
  have reach208 : colony 208 = state208 := by
    rw [show 208 = 207 + 1 by decide, colony_add, reach207, step207]
  have step208 : advanceBy 1 state208 = state209 := by
    apply eqOfSameColony
    decide +kernel
  have mating208 : allMating 1 state208 = true := by decide +kernel
  have reach209 : colony 209 = state209 := by
    rw [show 209 = 208 + 1 by decide, colony_add, reach208, step208]
  have step209 : advanceBy 1 state209 = state210 := by
    apply eqOfSameColony
    decide +kernel
  have mating209 : allMating 1 state209 = true := by decide +kernel
  have reach210 : colony 210 = state210 := by
    rw [show 210 = 209 + 1 by decide, colony_add, reach209, step209]
  have step210 : advanceBy 1 state210 = state211 := by
    apply eqOfSameColony
    decide +kernel
  have mating210 : allMating 1 state210 = true := by decide +kernel
  have reach211 : colony 211 = state211 := by
    rw [show 211 = 210 + 1 by decide, colony_add, reach210, step210]
  have step211 : advanceBy 1 state211 = state212 := by
    apply eqOfSameColony
    decide +kernel
  have mating211 : allMating 1 state211 = true := by decide +kernel
  have reach212 : colony 212 = state212 := by
    rw [show 212 = 211 + 1 by decide, colony_add, reach211, step211]
  have step212 : advanceBy 1 state212 = state213 := by
    apply eqOfSameColony
    decide +kernel
  have mating212 : allMating 1 state212 = true := by decide +kernel
  have reach213 : colony 213 = state213 := by
    rw [show 213 = 212 + 1 by decide, colony_add, reach212, step212]
  have step213 : advanceBy 1 state213 = state214 := by
    apply eqOfSameColony
    decide +kernel
  have mating213 : allMating 1 state213 = true := by decide +kernel
  have reach214 : colony 214 = state214 := by
    rw [show 214 = 213 + 1 by decide, colony_add, reach213, step213]
  have step214 : advanceBy 1 state214 = state215 := by
    apply eqOfSameColony
    decide +kernel
  have mating214 : allMating 1 state214 = true := by decide +kernel
  have reach215 : colony 215 = state215 := by
    rw [show 215 = 214 + 1 by decide, colony_add, reach214, step214]
  have step215 : advanceBy 1 state215 = state216 := by
    apply eqOfSameColony
    decide +kernel
  have mating215 : allMating 1 state215 = true := by decide +kernel
  have reach216 : colony 216 = state216 := by
    rw [show 216 = 215 + 1 by decide, colony_add, reach215, step215]
  have step216 : advanceBy 1 state216 = state217 := by
    apply eqOfSameColony
    decide +kernel
  have mating216 : allMating 1 state216 = true := by decide +kernel
  have reach217 : colony 217 = state217 := by
    rw [show 217 = 216 + 1 by decide, colony_add, reach216, step216]
  have step217 : advanceBy 1 state217 = state218 := by
    apply eqOfSameColony
    decide +kernel
  have mating217 : allMating 1 state217 = true := by decide +kernel
  have reach218 : colony 218 = state218 := by
    rw [show 218 = 217 + 1 by decide, colony_add, reach217, step217]
  have step218 : advanceBy 1 state218 = state219 := by
    apply eqOfSameColony
    decide +kernel
  have mating218 : allMating 1 state218 = true := by decide +kernel
  have reach219 : colony 219 = state219 := by
    rw [show 219 = 218 + 1 by decide, colony_add, reach218, step218]
  have step219 : advanceBy 1 state219 = state220 := by
    apply eqOfSameColony
    decide +kernel
  have mating219 : allMating 1 state219 = true := by decide +kernel
  have reach220 : colony 220 = state220 := by
    rw [show 220 = 219 + 1 by decide, colony_add, reach219, step219]
  have step220 : advanceBy 1 state220 = state221 := by
    apply eqOfSameColony
    decide +kernel
  have mating220 : allMating 1 state220 = true := by decide +kernel
  have reach221 : colony 221 = state221 := by
    rw [show 221 = 220 + 1 by decide, colony_add, reach220, step220]
  have step221 : advanceBy 1 state221 = state222 := by
    apply eqOfSameColony
    decide +kernel
  have mating221 : allMating 1 state221 = true := by decide +kernel
  have reach222 : colony 222 = state222 := by
    rw [show 222 = 221 + 1 by decide, colony_add, reach221, step221]
  have step222 : advanceBy 1 state222 = state223 := by
    apply eqOfSameColony
    decide +kernel
  have mating222 : allMating 1 state222 = true := by decide +kernel
  have reach223 : colony 223 = state223 := by
    rw [show 223 = 222 + 1 by decide, colony_add, reach222, step222]
  have step223 : advanceBy 1 state223 = state224 := by
    apply eqOfSameColony
    decide +kernel
  have mating223 : allMating 1 state223 = true := by decide +kernel
  have reach224 : colony 224 = state224 := by
    rw [show 224 = 223 + 1 by decide, colony_add, reach223, step223]
  have tail224 : allMating 0 state224 = true := rfl
  have tail223 : allMating 1 state223 = true := by
    rw [show 1 = 1 + 0 by decide, allMating_add, mating223, step223, tail224] <;> rfl
  have tail222 : allMating 2 state222 = true := by
    rw [show 2 = 1 + 1 by decide, allMating_add, mating222, step222, tail223] <;> rfl
  have tail221 : allMating 3 state221 = true := by
    rw [show 3 = 1 + 2 by decide, allMating_add, mating221, step221, tail222] <;> rfl
  have tail220 : allMating 4 state220 = true := by
    rw [show 4 = 1 + 3 by decide, allMating_add, mating220, step220, tail221] <;> rfl
  have tail219 : allMating 5 state219 = true := by
    rw [show 5 = 1 + 4 by decide, allMating_add, mating219, step219, tail220] <;> rfl
  have tail218 : allMating 6 state218 = true := by
    rw [show 6 = 1 + 5 by decide, allMating_add, mating218, step218, tail219] <;> rfl
  have tail217 : allMating 7 state217 = true := by
    rw [show 7 = 1 + 6 by decide, allMating_add, mating217, step217, tail218] <;> rfl
  have tail216 : allMating 8 state216 = true := by
    rw [show 8 = 1 + 7 by decide, allMating_add, mating216, step216, tail217] <;> rfl
  have tail215 : allMating 9 state215 = true := by
    rw [show 9 = 1 + 8 by decide, allMating_add, mating215, step215, tail216] <;> rfl
  have tail214 : allMating 10 state214 = true := by
    rw [show 10 = 1 + 9 by decide, allMating_add, mating214, step214, tail215] <;> rfl
  have tail213 : allMating 11 state213 = true := by
    rw [show 11 = 1 + 10 by decide, allMating_add, mating213, step213, tail214] <;> rfl
  have tail212 : allMating 12 state212 = true := by
    rw [show 12 = 1 + 11 by decide, allMating_add, mating212, step212, tail213] <;> rfl
  have tail211 : allMating 13 state211 = true := by
    rw [show 13 = 1 + 12 by decide, allMating_add, mating211, step211, tail212] <;> rfl
  have tail210 : allMating 14 state210 = true := by
    rw [show 14 = 1 + 13 by decide, allMating_add, mating210, step210, tail211] <;> rfl
  have tail209 : allMating 15 state209 = true := by
    rw [show 15 = 1 + 14 by decide, allMating_add, mating209, step209, tail210] <;> rfl
  have tail208 : allMating 16 state208 = true := by
    rw [show 16 = 1 + 15 by decide, allMating_add, mating208, step208, tail209] <;> rfl
  have tail207 : allMating 17 state207 = true := by
    rw [show 17 = 1 + 16 by decide, allMating_add, mating207, step207, tail208] <;> rfl
  have tail206 : allMating 18 state206 = true := by
    rw [show 18 = 1 + 17 by decide, allMating_add, mating206, step206, tail207] <;> rfl
  have tail205 : allMating 19 state205 = true := by
    rw [show 19 = 1 + 18 by decide, allMating_add, mating205, step205, tail206] <;> rfl
  have tail204 : allMating 20 state204 = true := by
    rw [show 20 = 1 + 19 by decide, allMating_add, mating204, step204, tail205] <;> rfl
  have tail203 : allMating 21 state203 = true := by
    rw [show 21 = 1 + 20 by decide, allMating_add, mating203, step203, tail204] <;> rfl
  have tail202 : allMating 22 state202 = true := by
    rw [show 22 = 1 + 21 by decide, allMating_add, mating202, step202, tail203] <;> rfl
  have tail201 : allMating 23 state201 = true := by
    rw [show 23 = 1 + 22 by decide, allMating_add, mating201, step201, tail202] <;> rfl
  have tail200 : allMating 24 state200 = true := by
    rw [show 24 = 1 + 23 by decide, allMating_add, mating200, step200, tail201] <;> rfl
  have tail199 : allMating 25 state199 = true := by
    rw [show 25 = 1 + 24 by decide, allMating_add, mating199, step199, tail200] <;> rfl
  have tail198 : allMating 26 state198 = true := by
    rw [show 26 = 1 + 25 by decide, allMating_add, mating198, step198, tail199] <;> rfl
  have tail195 : allMating 29 state195 = true := by
    rw [show 29 = 3 + 26 by decide, allMating_add, mating195, step195, tail198] <;> rfl
  have tail192 : allMating 32 state192 = true := by
    rw [show 32 = 3 + 29 by decide, allMating_add, mating192, step192, tail195] <;> rfl
  have tail189 : allMating 35 state189 = true := by
    rw [show 35 = 3 + 32 by decide, allMating_add, mating189, step189, tail192] <;> rfl
  have tail186 : allMating 38 state186 = true := by
    rw [show 38 = 3 + 35 by decide, allMating_add, mating186, step186, tail189] <;> rfl
  have tail183 : allMating 41 state183 = true := by
    rw [show 41 = 3 + 38 by decide, allMating_add, mating183, step183, tail186] <;> rfl
  have tail180 : allMating 44 state180 = true := by
    rw [show 44 = 3 + 41 by decide, allMating_add, mating180, step180, tail183] <;> rfl
  have tail177 : allMating 47 state177 = true := by
    rw [show 47 = 3 + 44 by decide, allMating_add, mating177, step177, tail180] <;> rfl
  have tail174 : allMating 50 state174 = true := by
    rw [show 50 = 3 + 47 by decide, allMating_add, mating174, step174, tail177] <;> rfl
  have tail171 : allMating 53 state171 = true := by
    rw [show 53 = 3 + 50 by decide, allMating_add, mating171, step171, tail174] <;> rfl
  have tail168 : allMating 56 state168 = true := by
    rw [show 56 = 3 + 53 by decide, allMating_add, mating168, step168, tail171] <;> rfl
  have tail165 : allMating 59 state165 = true := by
    rw [show 59 = 3 + 56 by decide, allMating_add, mating165, step165, tail168] <;> rfl
  have tail162 : allMating 62 state162 = true := by
    rw [show 62 = 3 + 59 by decide, allMating_add, mating162, step162, tail165] <;> rfl
  have tail159 : allMating 65 state159 = true := by
    rw [show 65 = 3 + 62 by decide, allMating_add, mating159, step159, tail162] <;> rfl
  have tail156 : allMating 68 state156 = true := by
    rw [show 68 = 3 + 65 by decide, allMating_add, mating156, step156, tail159] <;> rfl
  have entry224 : startsCycle state224 = true := by decide +kernel
  apply finish earlyCount
  · rw [checkpoint156]
    exact tail156
  · rw [reach224]
    exact entry224


end A326169

theorem OMA.solution : type_of% @OMA.S_oeis_a326169.main :=
  A326169.solution
