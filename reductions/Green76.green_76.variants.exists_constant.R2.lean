import FormalConjectures.GreensOpenProblems.«76»
import Mathlib.Data.Finset.Sort

-- Credit: @bigdegenenergy
namespace OMA.R_Green76_green_76_variants_exists_constant_R2

open Green76

/-- On a single horizontal line, a subset of half the points hits all 2-rich rectangles. -/
def H1 : Prop :=
  ∀ (A : Finset (ℝ × ℝ)) (y : ℝ), (∀ p ∈ A, p.2 = y) →
    ∃ B : Finset (ℝ × ℝ), B ⊆ A ∧ B.card ≤ A.card / 2 ∧ HitsRichRectangles 2 A B

/-- The open remainder: one uniform threshold for sets with at least two different heights.
The hitting set in this branch is not required to be a subset of the input. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ A : Finset (ℝ × ℝ), (∃ p ∈ A, ∃ q ∈ A, p.2 ≠ q.2) →
    ∃ B : Finset (ℝ × ℝ), B.card ≤ A.card / 2 ∧ HitsRichRectangles K A B

/-- In order of increasing first coordinate, select the second, fourth, and so on.
Between any two distinct indices, inclusively, there is a selected index. -/
theorem horizontal_case : H1 := by
  classical
  intro A y hA
  let X := A.image Prod.fst
  let e : Fin X.card ≃o X := X.orderIsoOfFin rfl
  let f : Fin X.card → ℝ × ℝ := fun i => (↑(e i), y)
  have hf : ∀ i, f i ∈ A := by
    intro i
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp (e i).property
    have hpf : p = f i := Prod.ext heq (hA p hp)
    exact hpf ▸ hp
  have hsurj : ∀ p ∈ A, ∃ i, f i = p := by
    intro p hp
    let x : X := ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    refine ⟨e.symm x, Prod.ext ?_ (hA p hp).symm⟩
    exact congrArg Subtype.val (e.apply_symm_apply x)
  have hfmono : Monotone f := by
    intro i j hij
    exact ⟨e.monotone hij, le_rfl⟩
  let g (t : Fin (X.card / 2)) : Fin X.card := ⟨2 * t.val + 1, by
    have ht := t.isLt
    omega⟩
  let T : Finset (Fin (X.card / 2)) := Finset.univ
  let B := T.image (fun t => f (g t))
  refine ⟨B, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp
    exact hf (g t)
  · calc
      B.card ≤ T.card := Finset.card_image_le
      _ = X.card / 2 := by simp [T]
      _ ≤ A.card / 2 := Nat.div_le_div_right Finset.card_image_le
  · intro a b hab
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hab
    obtain ⟨hpA, hpR⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqA, hqR⟩ := Finset.mem_filter.mp hq
    obtain ⟨i, rfl⟩ := hsurj p hpA
    obtain ⟨j, rfl⟩ := hsurj q hqA
    have hit {u v : Fin X.card} (huv : u < v)
        (hu : f u ∈ Set.Icc a b) (hv : f v ∈ Set.Icc a b) :
        ∃ p ∈ B, p ∈ Set.Icc a b := by
      have huv' : u.val < v.val := huv
      have hv' := v.isLt
      let t : Fin (X.card / 2) := ⟨u.val / 2, by omega⟩
      have hut : u ≤ g t := by
        change u.val ≤ 2 * (u.val / 2) + 1
        omega
      have htv : g t ≤ v := by
        change 2 * (u.val / 2) + 1 ≤ v.val
        omega
      exact ⟨f (g t), Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩,
        hu.1.trans (hfmono hut), (hfmono htv).trans hv.2⟩
    rcases lt_or_gt_of_ne (fun h : i = j => hpq (congrArg f h)) with hij | hji
    · exact hit hij hpR hqR
    · exact hit hji hqR hpR

/-- Use the larger threshold, and split according to whether all heights agree. -/
theorem main : H1 → H2 → type_of% @Green76.green_76.variants.exists_constant := by
  classical
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  refine ⟨max 2 K, fun A => ?_⟩
  by_cases h : ∃ y : ℝ, ∀ p ∈ A, p.2 = y
  · obtain ⟨y, hy⟩ := h
    obtain ⟨B, -, hB, hhit⟩ := h1 A y hy
    exact ⟨B, hB, hhit.mono (le_max_left _ _) (fun _ hp => hp)⟩
  · have hdiff : ∃ p ∈ A, ∃ q ∈ A, p.2 ≠ q.2 := by
      by_contra! heq
      apply h
      by_cases hne : A.Nonempty
      · obtain ⟨q, hq⟩ := hne
        exact ⟨q.2, fun p hp => heq p hp q hq⟩
      · exact ⟨0, fun p hp => (hne ⟨p, hp⟩).elim⟩
    obtain ⟨B, hB, hhit⟩ := hK A hdiff
    exact ⟨B, hB, hhit.mono (le_max_right _ _) (fun _ hp => hp)⟩

end OMA.R_Green76_green_76_variants_exists_constant_R2
