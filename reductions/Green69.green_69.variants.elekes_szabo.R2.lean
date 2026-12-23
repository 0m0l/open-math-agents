import FormalConjectures.GreensOpenProblems.«69»

/-! The Elekes–Szabó conjecture reduces to point sets that are not Cartesian grids. -/

namespace OMA.R_Green69_green_69_variants_elekes_szabo_R2

open Green69
open scoped Finset

-- Credit: @bigdegenenergy.
-- A product of at most three coordinate-linear factors cuts out the chosen fibers.
private lemma onCubic_of_coordinate (T : Finset (ℝ × ℝ)) (D : Finset ℝ)
    (i : Fin 2) (hD : #D ≤ 3) (hT : ∀ p ∈ T, (![p.1, p.2] : Fin 2 → ℝ) i ∈ D) :
    OnCubic T := by
  classical
  let f (r : ℝ) : MvPolynomial (Fin 2) ℝ := MvPolynomial.X i - MvPolynomial.C r
  refine ⟨∏ r ∈ D, f r, ?_, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro r _ hr
    have he := congrArg (MvPolynomial.eval (fun _ : Fin 2 => r + 1)) hr
    simp [f] at he
  · calc
      (∏ r ∈ D, f r).totalDegree ≤ ∑ r ∈ D, (f r).totalDegree :=
        MvPolynomial.totalDegree_finsetProd D f
      _ ≤ ∑ _r ∈ D, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro r _
        exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp)
      _ = #D := by simp
      _ ≤ 3 := hD
  · intro p hp
    rw [map_prod]
    apply Finset.prod_eq_zero (hT p hp)
    simp [f]

/-- The grid case does not need any incidence hypothesis. -/
def H1 : Prop :=
  ∀ B C : Finset ℝ, 10 ≤ #(B ×ˢ C) →
    ∃ S ⊆ B ×ˢ C, #S = 10 ∧ OnCubic S

lemma grid_case : H1 := by
  classical
  intro B C hsize
  suffices h : ∃ T ⊆ B ×ˢ C, 10 ≤ #T ∧ OnCubic T by
    obtain ⟨T, hsub, hcard, hcub⟩ := h
    obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨S, hST.trans hsub, hS, OnCubic.mono hST hcub⟩
  by_cases hC : #C ≤ 3
  · refine ⟨B ×ˢ C, Finset.Subset.rfl, hsize, ?_⟩
    apply onCubic_of_coordinate _ C 1 hC
    intro p hp
    exact (Finset.mem_product.mp hp).2
  by_cases hB : #B ≤ 3
  · refine ⟨B ×ˢ C, Finset.Subset.rfl, hsize, ?_⟩
    apply onCubic_of_coordinate _ B 0 hB
    intro p hp
    exact (Finset.mem_product.mp hp).1
  · obtain ⟨D, hDB, hD⟩ := Finset.exists_subset_card_eq (show 3 ≤ #B by omega)
    refine ⟨D ×ˢ C, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hpD, hpC⟩ := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr ⟨hDB hpD, hpC⟩
    · rw [Finset.card_product, hD]
      omega
    · apply onCubic_of_coordinate _ D 0 hD.le
      intro p hp
      exact (Finset.mem_product.mp hp).1

/-- The remaining incidence conjecture, restricted to non-grids. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ A : Finset (ℝ × ℝ), n₀ < #A →
    (¬ ∃ B C : Finset ℝ, A = B ×ˢ C) →
    c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard → ∃ S ⊆ A, #S = 10 ∧ OnCubic S

theorem main : H1 → H2 → type_of% @Green69.green_69.variants.elekes_szabo := by
  intro hgrid hrest c hc
  obtain ⟨n₀, hn₀⟩ := hrest c hc
  refine ⟨max n₀ 9, ?_⟩
  intro A hA hlines
  by_cases hg : ∃ B C : Finset ℝ, A = B ×ˢ C
  · obtain ⟨B, C, rfl⟩ := hg
    exact hgrid B C (by have h := (le_max_right n₀ 9).trans_lt hA; omega)
  · exact hn₀ A ((le_max_left n₀ 9).trans_lt hA) hg hlines

end OMA.R_Green69_green_69_variants_elekes_szabo_R2
