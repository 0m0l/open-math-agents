import FormalConjectures.GreensOpenProblems.«68»
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Reduce the four-dimensional problem to caps using more than ten first-coordinate values.
Credit: @bigdegenenergy
-/

namespace OMA.R_Green68_green_68_variants_f_four_little_o_R2

open Green68

/-- The structured case: the first coordinate takes at most ten values. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ (A : Finset (Fin 4 → ZMod p)),
    MeetsLinesInAtMost 2 A → ∀ (C : Finset (ZMod p)),
    C.card ≤ 10 → (∀ x ∈ A, x 0 ∈ C) → A.card ≤ 20 * p ^ 2

/-- The open remainder: a uniform bound for sets not covered by ten such hyperplanes. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ (A : Finset (Fin 4 → ZMod p)), MeetsLinesInAtMost 2 A →
    (¬ ∃ C : Finset (ZMod p), C.card ≤ 10 ∧ ∀ x ∈ A, x 0 ∈ C) →
    (A.card : ℝ) ≤ ε * (p : ℝ) ^ 3

/-- Partition the covering hyperplanes into lines parallel to the fourth coordinate axis. -/
theorem h1_proved : H1 := by
  classical
  intro p hp A hA C hC hcover
  let f (x : Fin 4 → ZMod p) : ZMod p × (ZMod p × ZMod p) := (x 0, x 1, x 2)
  let T : Finset (ZMod p × (ZMod p × ZMod p)) := C ×ˢ Finset.univ
  have hmaps : ∀ x ∈ A, f x ∈ T := by
    intro x hx
    exact Finset.mem_product.mpr ⟨hcover x hx, Finset.mem_univ _⟩
  have hfiber : ∀ b ∈ T, (A.filter (fun x ↦ f x = b)).card ≤ 2 := by
    intro b _
    by_contra! hbig
    obtain ⟨S, hsub, hS⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from hbig)
    apply hA S (fun x hx ↦ (Finset.mem_filter.mp (hsub hx)).1) hS
    apply (collinear_iff_exists_forall_eq_smul_vadd (k := ZMod p) _).2
    let base : Fin 4 → ZMod p := fun i ↦ if i = 0 then b.1 else if i = 1 then b.2.1
      else if i = 2 then b.2.2 else 0
    let dir : Fin 4 → ZMod p := Pi.single 3 1
    refine ⟨base, dir, ?_⟩
    intro x hx
    have heq : f x = b := (Finset.mem_filter.mp (hsub (Finset.mem_coe.mp hx))).2
    have hx0 : x 0 = b.1 := congrArg Prod.fst heq
    have hx1 : x 1 = b.2.1 := congrArg (fun a ↦ a.2.1) heq
    have hx2 : x 2 = b.2.2 := congrArg (fun a ↦ a.2.2) heq
    refine ⟨x 3, funext fun i ↦ ?_⟩
    change x i = x 3 * dir i + base i
    fin_cases i <;> simp [base, dir, Pi.single_apply, hx0, hx1, hx2]
  calc
    A.card ≤ 2 * T.card := Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfiber
    _ = 2 * (C.card * p ^ 2) := by
      simp [T, Finset.card_product, Fintype.card_prod, ZMod.card, pow_two]
    _ ≤ 2 * (10 * p ^ 2) := by gcongr
    _ = 20 * p ^ 2 := by ring

lemma exists_maximizer (p : ℕ) [Fact p.Prime] :
    ∃ A : Finset (Fin 4 → ZMod p), A.card = maxNoThreeCollinear 4 p ∧
      MeetsLinesInAtMost 2 A := by
  let sizes : Set ℕ := {k | ∃ A : Finset (Fin 4 → ZMod p),
    A.card = k ∧ MeetsLinesInAtMost 2 A}
  have hne : sizes.Nonempty := by
    refine ⟨0, ∅, rfl, meetsLinesInAtMost_of_card_le ?_⟩
    simp
  have hbdd : BddAbove sizes := by
    refine ⟨Fintype.card (Fin 4 → ZMod p), ?_⟩
    rintro k ⟨A, rfl, _⟩
    exact Finset.card_le_univ A
  exact Nat.sSup_mem hne hbdd

theorem main : H1 → H2 → type_of% @Green68.green_68.variants.f_four_little_o := by
  classical
  intro h1 h2 ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (20 / ε)
  obtain ⟨M, hM⟩ := h2 ε hε
  refine ⟨max N M, ?_⟩
  intro p hp hp₀
  obtain ⟨A, hcard, hA⟩ := exists_maximizer p
  rw [← hcard]
  by_cases hcover : ∃ C : Finset (ZMod p), C.card ≤ 10 ∧ ∀ x ∈ A, x 0 ∈ C
  · obtain ⟨C, hC, hmem⟩ := hcover
    have hAreal : (A.card : ℝ) ≤ 20 * (p : ℝ) ^ 2 := by
      exact_mod_cast h1 p A hA C hC hmem
    have hNp : (N : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (le_max_left N M).trans hp₀
    have h20 : (20 : ℝ) ≤ ε * p := by
      simpa [mul_comm] using (div_le_iff₀ hε).mp (hN.trans hNp)
    calc
      (A.card : ℝ) ≤ 20 * (p : ℝ) ^ 2 := hAreal
      _ ≤ (ε * p) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h20 (sq_nonneg _)
      _ = ε * (p : ℝ) ^ 3 := by ring
  · exact hM p ((le_max_right N M).trans hp₀) A hA hcover

end OMA.R_Green68_green_68_variants_f_four_little_o_R2
