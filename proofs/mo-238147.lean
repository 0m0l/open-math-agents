import OMAStatements.S_mo_238147
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open OMA.S_mo_238147

namespace OMA.P_mo_238147

lemma coeff_neg_iff (g : ℕ) (d : ℤ) : coeff g d < 0 ↔ d = -1 := by
  have hp : 0 < (2 : ℤ) ^ (2 * g - 3) := by positivity
  constructor
  · intro h
    by_contra hd
    have hn : 0 ≤ d * (d + 2) := by
      by_cases h0 : 0 ≤ d
      · exact mul_nonneg h0 (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact (not_lt_of_ge (mul_nonneg hp.le hn)) h
  · rintro rfl
    unfold coeff
    exact mul_neg_of_pos_of_neg hp (by norm_num)

end OMA.P_mo_238147

open OMA.P_mo_238147

theorem OMA.solution : type_of% @OMA.S_mo_238147.main := by
  classical
  intro g n hg s hs
  have hg' : (3 : ℤ) ≤ g := by exact_mod_cast hg
  constructor
  · rintro ⟨d, hsum, _, _, _, hcoeff⟩
    by_contra h
    have hsum' : (∑ i, d i) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      have hi : i ∈ s := by
        by_contra hi
        exact h ⟨i, hi⟩
      have hd := (coeff_neg_iff g (d i)).mp ((hcoeff i).mpr hi)
      omega
    omega
  · rintro ⟨j, hj⟩
    let a : ℤ := 2 * (g : ℤ) - 2 + (s.card : ℤ)
    let d : Fin n → ℤ := fun i => (if i = j then a else 0) - (if i ∈ s then 1 else 0)
    have hcard : 0 ≤ (s.card : ℤ) := by positivity
    have ha : 0 ≤ a := by dsimp [a]; omega
    have hsum : (∑ i, d i) = 2 * (g : ℤ) - 2 := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_boole]
      have hf : (Finset.univ.filter fun i : Fin n => i ∈ s) = s := by
        ext i
        simp
      rw [hf]
      simp [a]
    have hd (i : Fin n) : d i = -1 ↔ i ∈ s := by
      by_cases hij : i = j
      · subst i
        simp [d, hj, show a ≠ -1 by omega]
      · by_cases hi : i ∈ s <;> simp [d, hij, hi]
    obtain ⟨i, hi⟩ := hs
    have hdi := (hd i).mpr hi
    refine ⟨d, hsum, by rw [hsum]; omega, ⟨i, hdi⟩, ?_, ?_⟩
    · intro h
      have := h i
      rw [hdi] at this
      omega
    · intro k
      rw [coeff_neg_iff, hd]
