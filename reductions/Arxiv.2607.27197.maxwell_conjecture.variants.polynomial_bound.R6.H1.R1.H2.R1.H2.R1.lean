import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1

/-!
Separate grouping identical kernels from the interpolation statement for
the remaining columns.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1

open scoped BigOperators

/-- Combine terms with the same center and offset. -/
def H1 : Prop :=
  ∀ (n : ℕ) (c p b : Fin n → ℝ), (∀ j, 0 < b j) →
    ∃ (m : ℕ) (c' p' b' : Fin m → ℝ),
      m ≤ n ∧ (∀ j, 0 < b' j) ∧ Function.Injective (fun j => (p' j, b' j)) ∧
      ∀ s : ℝ,
        (∑ j, c j * (s - p j) / (Real.sqrt ((s - p j) ^ 2 + b j)) ^ 3) =
          ∑ j, c' j * (s - p' j) / (Real.sqrt ((s - p' j) ^ 2 + b' j)) ^ 3

/-- Distinct kernel columns have trivial kernel on any twice as many distinct nodes. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (p b : Fin m → ℝ), (∀ j, 0 < b j) →
    Function.Injective (fun j => (p j, b j)) →
    ∀ t : Fin (2 * m) → ℝ, Function.Injective t →
    ∀ c : Fin m → ℝ,
      (∀ k, (∑ j, c j * (t k - p j) / (Real.sqrt ((t k - p j) ^ 2 + b j)) ^ 3) = 0) →
      ∀ j, c j = 0

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1.H2 := by
  classical
  intro hGroup hColumns n hn c p b hb hNonzero
  obtain ⟨m, c', p', b', hmn, hb', hdistinct, hEq⟩ := hGroup n c p b hb
  obtain ⟨s, hs⟩ := hNonzero
  have hs' : (∑ j, c' j * (s - p' j) / (Real.sqrt ((s - p' j) ^ 2 + b' j)) ^ 3) ≠ 0 := by
    rw [← hEq]
    exact hs
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
    subst m
    simp at hs'
  by_contra! hlarge
  have hnsize : ((2 * n : ℕ) : ℕ∞) ≤
      ({s : ℝ | (∑ j, c j * (s - p j) / (Real.sqrt ((s - p j) ^ 2 + b j)) ^ 3) = 0}).encard := by
    rw [show 2 * n = 2 * n - 1 + 1 by omega]
    exact ENat.natCast_add_one_le_iff.mpr hlarge
  have hmle : ((2 * m : ℕ) : ℕ∞) ≤ ((2 * n : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.mul_le_mul_left 2 hmn
  obtain ⟨Z, hZ, hcard⟩ := Set.exists_subset_encard_eq (hmle.trans hnsize)
  let hfinite := Set.finite_of_encard_eq_coe hcard
  let _ : Fintype Z := hfinite.fintype
  have hZcard : Fintype.card Z = 2 * m := by
    exact_mod_cast ((Set.coe_fintypeCard Z).trans hcard)
  let e := (Fintype.equivFinOfCardEq hZcard).symm
  let t (k : Fin (2 * m)) : ℝ := (e k : ℝ)
  have ht : Function.Injective t := fun _ _ h => e.injective (Subtype.ext h)
  have hEval (k : Fin (2 * m)) :
      (∑ j, c' j * (t k - p' j) / (Real.sqrt ((t k - p' j) ^ 2 + b' j)) ^ 3) = 0 := by
    rw [← hEq]
    exact hZ (e k).property
  have hc := hColumns m hm p' b' hb' hdistinct t ht c' hEval
  exact hs' (by simp [hc])

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1
