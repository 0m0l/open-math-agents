import OMAReductions.R_Green69_green_69_R3
import Mathlib

-- Nine points on a cubic: the evaluation map from the ten coefficients of a cubic to the values at
-- the points has a nonzero kernel vector (rank count); its polynomial is nonzero by a coefficient.

namespace OMA.P_G69R3H1

open MvPolynomial Green69

/-- Exponent pairs of the ten monomials of degree at most three. -/
def ex : Fin 10 → ℕ × ℕ :=
  ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)]

theorem ex_inj : Function.Injective ex := by decide

theorem ex_deg : ∀ k : Fin 10, (ex k).1 + (ex k).2 ≤ 3 := by decide

theorem term_eq (c : ℝ) (i j : ℕ) :
    C c * (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℝ) =
      monomial (Finsupp.single 0 i + Finsupp.single 1 j) c := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one, mul_one]

theorem single_inj {i j i' j' : ℕ}
    (h : (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) =
      Finsupp.single (0 : Fin 2) i' + Finsupp.single 1 j') : i = i' ∧ j = j' := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp at h0 h1
  exact ⟨h0, h1⟩

theorem h1 : OMA.R_Green69_green_69_R3.H1 := by
  intro S hS
  let M : Matrix S (Fin 10) ℝ := fun a k => a.1.1 ^ (ex k).1 * a.1.2 ^ (ex k).2
  have hrank : Module.finrank ℝ (S → ℝ) < Module.finrank ℝ (Fin 10 → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨c, hc, hc0⟩ :=
    (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) hrank)
  have hMc : M.mulVec c = 0 := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    exact hc
  refine ⟨∑ k, C (c k) * (X 0 ^ (ex k).1 * X 1 ^ (ex k).2), ?_, ?_, ?_⟩
  · obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hc0
    intro hF
    have hco := congrArg (coeff (Finsupp.single 0 (ex k0).1 + Finsupp.single 1 (ex k0).2)) hF
    rw [coeff_sum, coeff_zero, Finset.sum_eq_single k0] at hco
    · rw [term_eq, coeff_monomial, if_pos rfl] at hco
      exact hk0 hco
    · intro k _ hk
      rw [term_eq, coeff_monomial, if_neg]
      intro h
      obtain ⟨e1, e2⟩ := single_inj h
      exact hk (ex_inj (Prod.ext e1 e2))
    · intro h
      exact absurd (Finset.mem_univ k0) h
  · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow, totalDegree_X_pow]
    exact ex_deg k
  · intro a ha
    have h : ∑ k, (a.1 ^ (ex k).1 * a.2 ^ (ex k).2) * c k = 0 := by
      have h0 := congrFun hMc ⟨a, ha⟩
      simpa [Matrix.mulVec, dotProduct, M] using h0
    simp only [map_sum, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← h]
    apply Finset.sum_congr rfl
    intro k _
    ring

end OMA.P_G69R3H1

theorem OMA.solution : OMA.R_Green69_green_69_R3.H1 := OMA.P_G69R3H1.h1
