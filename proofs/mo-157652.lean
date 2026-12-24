import OMAStatements.S_mo_157652
import Mathlib

namespace OMA_H_S

open OMA.S_mo_157652

lemma p1 (n : ℕ) (r θ : Fin n → ℝ) (j k : Fin n) : (∀ i, deriv (fun s : ℝ => clifford n r (Function.update θ k s) i) (θ k) = cliffordTan n r θ k i) ∧ sympC n (cliffordTan n r θ j) (cliffordTan n r θ k) = 0 ∧ (∑ i : Fin n, Complex.normSq (clifford n r θ i) = ∑ i : Fin n, (r i) ^ 2) ∧ clifford n r (Function.update θ k (θ k + 2 * Real.pi)) = clifford n r θ ∧ (0 < r k → cliffordTan n r θ k k ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = k
    · subst h
      simp only [clifford, cliffordTan, Function.update_self, if_true]
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I (θ i) := by
        simpa using (hasDerivAt_id (θ i)).ofReal_comp.mul_const Complex.I
      have h2 := (h1.cexp.const_mul (r i : ℂ)).deriv
      rw [h2]; ring
    · simp [clifford, cliffordTan, Function.update_of_ne h, h]
  · unfold sympC
    apply Finset.sum_eq_zero
    intro i _
    unfold cliffordTan
    by_cases h1 : i = j
    · by_cases h2 : i = k
      · have : j = k := h1.symm.trans h2
        subst this
        ring
      · simp [h2]
    · simp [h1]
  · apply Finset.sum_congr rfl
    intro i _
    rw [clifford, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    ring
  · funext i
    unfold clifford
    by_cases h : i = k
    · subst h
      rw [Function.update_self]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · rw [Function.update_of_ne h]
  · intro h
    simp [cliffordTan, h.ne', Complex.exp_ne_zero]

lemma p3 (n : ℕ) (y : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (hy : ∀ j, y j ≠ 0) :
    deriv (fun s : ℂ => foooW (n + 1) (Function.update y k s)) (y k) = 1 - (y k * ∏ j : Fin (n + 1), y j)⁻¹ := by
  have hP : ∏ j ∈ Finset.univ \ {k}, y j ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => hy j)
  set P := ∏ j ∈ Finset.univ \ {k}, y j with hPd
  set S := ∑ j ∈ Finset.univ \ {k}, y j with hSd
  have e : (fun s : ℂ => foooW (n + 1) (Function.update y k s)) = fun s => (s + S) + (s * P)⁻¹ := by
    funext s
    unfold foooW
    rw [Finset.sum_update_of_mem (Finset.mem_univ k), Finset.prod_update_of_mem (Finset.mem_univ k)]
  have hprod : ∏ j : Fin (n + 1), y j = y k * P := by
    rw [hPd, Finset.sdiff_singleton_eq_erase, Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have h1 : HasDerivAt (fun s : ℂ => (s + S) + (s * P)⁻¹) (1 + -(1 * P) / (y k * P) ^ 2) (y k) :=
    ((hasDerivAt_id (y k)).add_const S).add (((hasDerivAt_id (y k)).mul_const P).inv (mul_ne_zero (hy k) hP))
  rw [e, h1.deriv, hprod]
  have := hy k
  field_simp
  ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_157652.main := by
  refine ⟨OMA_H_S.p1, ?_, ?_⟩
  · intro r hr
    refine ⟨?_, by positivity⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  · intro n y k hy
    have val : (∀ i, y i = y 0) → (y 0) ^ (n + 2) = 1 → OMA.S_mo_157652.foooW (n + 1) y = ((n + 2 : ℕ) : ℂ) * y 0 := by
      intro h h1
      have e : y = fun _ => y 0 := funext h
      have hs : ∑ j : Fin (n+1), y j = ((n+1 : ℕ) : ℂ) * y 0 := by
        rw [Finset.sum_congr rfl (fun i _ => h i)]; simp
      have hp : ∏ j : Fin (n+1), y j = (y 0) ^ (n+1) := by
        rw [Finset.prod_congr rfl (fun i _ => h i)]; simp
      have hi : ((y 0) ^ (n+1))⁻¹ = y 0 :=
        inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact h1)
      unfold OMA.S_mo_157652.foooW
      rw [hs, hp, hi]
      push_cast; ring
    refine ⟨OMA_H_S.p3 n y k hy, ?_, val⟩
    constructor
    · intro h
      have hk : ∀ i, y i * ∏ j : Fin (n+1), y j = 1 := by
        intro i
        have := h i
        rw [OMA_H_S.p3 n y i hy, sub_eq_zero] at this
        exact inv_eq_one.1 this.symm
      have hP : ∏ j : Fin (n+1), y j ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => hy j)
      have heq : ∀ i, y i = y 0 := fun i => mul_right_cancel₀ hP ((hk i).trans (hk 0).symm)
      refine ⟨heq, ?_⟩
      have hp : ∏ j : Fin (n+1), y j = (y 0) ^ (n+1) := by
        rw [Finset.prod_congr rfl (fun i _ => heq i)]; simp
      have := hk 0
      rw [hp, ← pow_succ'] at this
      exact this
    · rintro ⟨heq, h1⟩ i
      rw [OMA_H_S.p3 n y i hy, sub_eq_zero]
      have hp : ∏ j : Fin (n+1), y j = (y 0) ^ (n+1) := by
        rw [Finset.prod_congr rfl (fun i _ => heq i)]; simp
      rw [hp, heq i, ← pow_succ', h1, inv_one]
