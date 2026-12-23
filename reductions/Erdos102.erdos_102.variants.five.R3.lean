import FormalConjectures.ErdosProblems.«102»
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OMA.R_Erdos102_erdos_102_variants_five_R3

open EuclideanGeometry Filter Erdos102

/- Credit: @bigdegenenergy.
   The bounded-cover case does not need the richness assumption. It nevertheless
   includes admissible families: in an m-by-four grid, the lines through (a, 0)
   with horizontal increment d per row, for 0 ≤ a < m/2 and 0 ≤ d ≤ m/6,
   give quadratically many lines meeting all four rows. -/

/-- Above `4 * k` points, any cover by at most `k` lines has a five-point member. -/
def H1 : Prop :=
  ∀ (k : ℕ) (P : Finset ℝ²) (S : Finset (AffineSubspace ℝ ℝ²)),
    S.card ≤ k → (∀ L ∈ S, IsLine L) →
    (∀ p ∈ P, ∃ L ∈ S, p ∈ L) → 4 * k < P.card →
    ∃ L ∈ S, 5 ≤ pointsOn P L

/-- The open remainder: large admissible sets that cannot be covered by four lines. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset ℝ², Admissible c n P →
      (¬ ∃ S : Finset (AffineSubspace ℝ ℝ²),
        S.card ≤ 4 ∧ (∀ L ∈ S, IsLine L) ∧ (∀ p ∈ P, ∃ L ∈ S, p ∈ L)) →
      ∃ L : AffineSubspace ℝ ℝ², IsLine L ∧ 5 ≤ pointsOn P L

/-- Count the union of the slices of `P` cut out by the covering lines. -/
theorem h1_proved : H1 := by
  classical
  intro k P S hS _ hcover hlarge
  by_contra! hnone
  let slice (L : AffineSubspace ℝ ℝ²) := P.filter (· ∈ L)
  have hsub : P ⊆ S.biUnion slice := by
    intro p hp
    obtain ⟨L, hLS, hpL⟩ := hcover p hp
    exact Finset.mem_biUnion.mpr ⟨L, hLS, Finset.mem_filter.mpr ⟨hp, hpL⟩⟩
  have hslice (L : AffineSubspace ℝ ℝ²) (hLS : L ∈ S) : (slice L).card ≤ 4 := by
    have hlt : pointsOn P L < 5 := hnone L hLS
    change (slice L).card < 5 at hlt
    exact Nat.le_of_lt_succ hlt
  have hbound : P.card ≤ 4 * k := calc
    P.card ≤ (S.biUnion slice).card := Finset.card_le_card hsub
    _ ≤ S.card * 4 := Finset.card_biUnion_le_card_mul S slice 4 hslice
    _ ≤ k * 4 := Nat.mul_le_mul_right 4 hS
    _ = 4 * k := Nat.mul_comm k 4
  exact (Nat.not_lt_of_ge hbound) hlarge

theorem main : H1 → H2 → type_of% @Erdos102.erdos_102.variants.five := by
  classical
  intro h1 h2 c hc
  filter_upwards [h2 c hc, eventually_ge_atTop (17 : ℕ)] with n hn hnlarge
  apply (le_h_iff c n 5).mpr
  intro P hP
  by_cases hcover : ∃ S : Finset (AffineSubspace ℝ ℝ²),
      S.card ≤ 4 ∧ (∀ L ∈ S, IsLine L) ∧ (∀ p ∈ P, ∃ L ∈ S, p ∈ L)
  · obtain ⟨S, hS, hlines, hpoints⟩ := hcover
    have hlarge : 4 * 4 < P.card := by
      rw [hP.1]
      exact hnlarge
    obtain ⟨L, hLS, h5⟩ := h1 4 P S hS hlines hpoints hlarge
    exact ⟨L, hlines L hLS, h5⟩
  · exact hn P hP hcover

end OMA.R_Erdos102_erdos_102_variants_five_R3
