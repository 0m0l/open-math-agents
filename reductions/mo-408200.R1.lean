import OMAStatements.S_mo_408200

namespace OMA.R_mo_408200_R1

open OMA.S_mo_408200

/-- Every finite contact graph has an interior-disjoint realization over the
real algebraic numbers. This retains the exact adjacencies, including corners. -/
def H1 : Prop :=
  ∀ (n : ℕ) (R : Fin n → Rectangle),
    (∀ i j, i ≠ j → Disjoint (interior (R i).points) (interior (R j).points)) →
    ∃ S : Fin n → Rectangle,
      (∀ i k, IsAlgebraic ℚ ((S i).origin k) ∧
        IsAlgebraic ℚ ((S i).firstSide k) ∧ IsAlgebraic ℚ ((S i).secondSide k)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (S i).points) (interior (S j).points)) ∧
      ∀ i j, i ≠ j → (Touch (R i) (R j) ↔ Touch (S i) (S j))

/-- Four rectangles with a common point prevent the fifth from touching
all four, by the inward quadrants at that point. -/
def H2 : Prop :=
  ∀ (R : Fin 5 → Rectangle) (p : Plane) (k : Fin 5),
    (∀ i j, i ≠ j → Disjoint (interior (R i).points) (interior (R j).points)) →
    (∀ j, j ≠ k → p ∈ (R j).points) →
    ∃ j, k ≠ j ∧ ¬ Touch (R k) (R j)

/-- A clique on five vertices uses a point shared by four rectangles.
Without such a point its contact incidence drawing is planar. -/
def H3 : Prop :=
  ∀ (R : Fin 5 → Rectangle),
    (∀ i j, i ≠ j → Disjoint (interior (R i).points) (interior (R j).points)) →
    (∀ i j, i ≠ j → Touch (R i) (R j)) →
    ∃ (p : Plane) (k : Fin 5), ∀ j, j ≠ k → p ∈ (R j).points

/-- The remaining coloring problem has algebraic coordinates, excludes a
five-clique, and every vertex has five distinct neighbors. -/
def H4 : Prop :=
  ∀ (n : ℕ) (R : Fin n → Rectangle), 0 < n →
    (∀ i k, IsAlgebraic ℚ ((R i).origin k) ∧
      IsAlgebraic ℚ ((R i).firstSide k) ∧ IsAlgebraic ℚ ((R i).secondSide k)) →
    (∀ i j, i ≠ j → Disjoint (interior (R i).points) (interior (R j).points)) →
    (∀ f : Fin 5 ↪ Fin n, ∃ i j, i ≠ j ∧ ¬ Touch (R (f i)) (R (f j))) →
    (∀ i, ∃ neighbors : Fin 5 ↪ Fin n, ∀ k, neighbors k ≠ i ∧ Touch (R i) (R (neighbors k))) →
    ∃ color : Fin n → Fin 5, ∀ i j, i ≠ j → Touch (R i) (R j) → color i ≠ color j

section ColorExtension

private theorem no_clique (exclude : H2) (witness : H3) {n : ℕ} (R : Fin n → Rectangle)
    (packing : ∀ i j, i ≠ j → Disjoint (interior (R i).points) (interior (R j).points))
    (f : Fin 5 ↪ Fin n) : ∃ i j, i ≠ j ∧ ¬ Touch (R (f i)) (R (f j)) := by
  classical
  let S := R ∘ f
  have smallPacking : ∀ i j : Fin 5, i ≠ j →
      Disjoint (interior (S i).points) (interior (S j).points) :=
    fun i j h => packing _ _ (fun eq => h (f.injective eq))
  by_contra! complete
  obtain ⟨p, k, four⟩ := witness S smallPacking complete
  obtain ⟨j, neq, misses⟩ := exclude S p k smallPacking four
  exact misses (complete k j neq)

private theorem touch_symm {R S : Rectangle} (h : Touch R S) : Touch S R := by
  simpa only [Touch, Set.inter_comm] using h

private theorem extend_coloring {n : ℕ} (R : Fin (n + 1) → Rectangle)
    (pivot : Fin (n + 1)) (neighbors : Finset (Fin (n + 1)))
    (memNeighbors : ∀ j, j ∈ neighbors ↔ j ≠ pivot ∧ Touch (R pivot) (R j))
    (few : neighbors.card < 5) (color : Fin n → Fin 5)
    (proper : ∀ i j, i ≠ j → Touch (R (pivot.succAbove i)) (R (pivot.succAbove j)) →
      color i ≠ color j) :
    ∃ extended : Fin (n + 1) → Fin 5,
      ∀ i j, i ≠ j → Touch (R i) (R j) → extended i ≠ extended j := by
  classical
  let temporary := pivot.insertNth (α := fun _ => Fin 5) 0 color
  let used := neighbors.image temporary
  have room : used.card < (Finset.univ : Finset (Fin 5)).card := by
    simpa using (Finset.card_image_le (s := neighbors) (f := temporary)).trans_lt few
  obtain ⟨unused, hu⟩ := Finset.sdiff_nonempty_of_card_lt_card room
  have free : unused ∉ used := (Finset.mem_sdiff.mp hu).2
  let extended := pivot.insertNth (α := fun _ => Fin 5) unused color
  have offPivot (j : Fin (n + 1)) (h : j ≠ pivot) :
      extended j = temporary j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    simp only [extended, temporary, Fin.insertNth_apply_succAbove]
  have different (j : Fin (n + 1)) (hj : j ≠ pivot)
      (ht : Touch (R pivot) (R j)) : extended pivot ≠ extended j := by
    rw [offPivot j hj, show extended pivot = unused from Fin.insertNth_apply_same _ _ _]
    intro eq
    exact free (Finset.mem_image.mpr ⟨j, (memNeighbors j).mpr ⟨hj, ht⟩, eq.symm⟩)
  refine ⟨extended, ?_⟩
  intro i j hij touch
  by_cases hi : i = pivot
  · subst i
    exact different j hij.symm touch
  by_cases hj : j = pivot
  · subst j
    exact (different i hi (touch_symm touch)).symm
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj
  simpa only [extended, Fin.insertNth_apply_succAbove] using
    proper a b (fun eq => hij (congrArg pivot.succAbove eq)) touch

private theorem color_algebraic (exclude : H2) (witness : H3) (colorCore : H4) (n : ℕ)
    (R : Fin n → Rectangle)
    (coords : ∀ i k, IsAlgebraic ℚ ((R i).origin k) ∧
      IsAlgebraic ℚ ((R i).firstSide k) ∧ IsAlgebraic ℚ ((R i).secondSide k))
    (packing : ∀ i j, i ≠ j → Disjoint (interior (R i).points) (interior (R j).points)) :
    ∃ color : Fin n → Fin 5, ∀ i j, i ≠ j → Touch (R i) (R j) → color i ≠ color j := by
  classical
  induction n with
  | zero =>
      refine ⟨Fin.elim0, ?_⟩
      exact fun i => Fin.elim0 i
  | succ n ih =>
      let neighbors (i : Fin (n + 1)) :=
        Finset.univ.filter fun j => j ≠ i ∧ Touch (R i) (R j)
      have memNeighbors (i j : Fin (n + 1)) :
          j ∈ neighbors i ↔ j ≠ i ∧ Touch (R i) (R j) := by
        simp [neighbors]
      by_cases core : ∀ i, 5 ≤ (neighbors i).card
      · refine colorCore (n + 1) R (Nat.succ_pos n) coords packing (no_clique exclude witness R packing) ?_
        intro i
        let e := Fin.castLEEmb (core i)
        let listed := e.trans ((neighbors i).orderEmbOfFin rfl).toEmbedding
        exact ⟨listed, fun k => (memNeighbors i _).mp ((neighbors i).orderEmbOfFin_mem rfl (e k))⟩
      · push Not at core
        obtain ⟨pivot, few⟩ := core
        obtain ⟨color, proper⟩ := ih (R ∘ pivot.succAbove)
          (fun i k => coords (pivot.succAbove i) k)
          (fun i j hij => packing _ _ (fun eq => hij (Fin.succAbove_right_injective eq)))
        exact extend_coloring R pivot (neighbors pivot) (memNeighbors pivot) few color proper

end ColorExtension

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_408200.main := by
  intro realize exclude witness colorCore n R packing
  obtain ⟨S, coords, disjoint, sameContacts⟩ := realize n R packing
  obtain ⟨color, proper⟩ := color_algebraic exclude witness colorCore n S coords disjoint
  exact ⟨color, fun i j h touch => proper i j h ((sameContacts i j h).mp touch)⟩

end OMA.R_mo_408200_R1
