import FormalConjectures.GreensOpenProblems.«17»

-- Reduction Green17.green_17.parts.ii.R1 of Green Problem 17 (ii)
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Green Problem 17 (ii): symmetric sets are known, the rest is open

* `H1` is Hązła's theorem (2020) for sets invariant under permuting coordinates: every symmetric
  set of density at least `μ` has at least `δ 6 ^ n` restricted progressions, counting the `|A|`
  trivial pairs with `d = 0`. It is the sibling row `Green17.green_17.variants.symmetric` word
  for word and has a merged proof (`proofs/Green17.green_17.variants.symmetric.lean`, PR 4587
  by @draonbioetl).
* `H2` is the conjecture for sets that are not symmetric. This is the open part: the problem
  asks for every dense set.

`main` absorbs the `|A| ≤ 3 ^ n` trivial pairs of `H1` for large `n`, as the docstring of the
sibling row explains.
-/

namespace OMA.R_Green17_green_17_parts_ii_R1

open Filter Green17

/-- Hązła: symmetric dense sets have many restricted progressions. -/
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ A : Finset (𝔽₃ n), IsSymmetric A →
    μ * 3 ^ n ≤ (A.card : ℝ) → δ * 6 ^ n ≤ (numRestrictedAPs A + A.card : ℝ)

/-- The open part: dense sets that are not symmetric. -/
def H2 : Prop :=
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset (𝔽₃ n),
    ¬ IsSymmetric A → α * 3 ^ n ≤ (A.card : ℝ) → c * 6 ^ n ≤ (numRestrictedAPs A : ℝ)

lemma card_le {n : ℕ} (A : Finset (𝔽₃ n)) : (A.card : ℝ) ≤ 3 ^ n := by
  have h := A.card_le_univ
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  exact_mod_cast h

lemma eventually_three_le (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (3 : ℝ) ^ n ≤ δ / 2 * 6 ^ n := by
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually_ge_atTop (2 / δ)] with n hn
  have h6 : (6 : ℝ) ^ n = 2 ^ n * 3 ^ n := by
    rw [← mul_pow]; norm_num
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  rw [h6]
  have : 1 ≤ δ / 2 * 2 ^ n := by
    rw [div_le_iff₀ hδ] at hn
    linarith
  nlinarith

theorem main : H1 → H2 → type_of% @Green17.green_17.parts.ii := by
  intro h1 h2 α hα
  obtain ⟨δ, hδ, hsym⟩ := h1 α hα
  obtain ⟨c, hc, hrest⟩ := h2 α hα
  refine ⟨min c (δ / 2), lt_min hc (by positivity), ?_⟩
  filter_upwards [hrest, eventually_three_le δ hδ] with n hn h3 A hA
  have h6 : (0 : ℝ) ≤ 6 ^ n := by positivity
  by_cases hs : IsSymmetric A
  · have hN := hsym n A hs hA
    have hcard := card_le A
    have : δ / 2 * 6 ^ n ≤ (numRestrictedAPs A : ℝ) := by nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h6) this
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h6) (hn A hs hA)

end OMA.R_Green17_green_17_parts_ii_R1
