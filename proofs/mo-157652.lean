import OMAStatements.S_mo_157652
import Mathlib

open MeasureTheory OMA.S_mo_157652

theorem OMA.solution : type_of% @OMA.S_mo_157652.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Clifford torus Lagrangian condition, Darboux ball, periodicity, immersion
    intro n r θ j k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      unfold clifford cliffordTan
      by_cases hik : i = k
      · subst hik
        simp only [Function.update_self, ↓reduceIte]
        have h1 : HasDerivAt (fun s : ℝ => ((s : ℂ) * Complex.I)) Complex.I (θ i) := by
          have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 (θ i) :=
            Complex.ofRealCLM.hasDerivAt
          simpa using hc.mul_const Complex.I
        have h2 := (h1.cexp).const_mul (r i : ℂ)
        exact h2.deriv.trans (by ring)
      · simp only [Function.update_of_ne hik, hik, ↓reduceIte, deriv_const]
    · unfold sympC cliffordTan
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hij : i = j
      · by_cases hik : i = k
        · subst hij; simp [hik]; ring
        · rw [if_neg hik]; simp
      · simp [hij]
    · refine Finset.sum_congr rfl fun i _ => ?_
      unfold clifford
      rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.exp_mul_I]
      have hunit : Complex.normSq (Complex.cos (θ i) + Complex.sin (θ i) * Complex.I) = 1 := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_add_mul_I]
        exact Real.cos_sq_add_sin_sq (θ i)
      rw [hunit, mul_one, sq]
    · ext i
      unfold clifford
      by_cases hik : i = k
      · subst hik
        simp only [Function.update_self]
        rw [show ((θ i + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
            (θ i : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      · simp only [Function.update_of_ne hik]
    · intro hrk
      unfold cliffordTan; simp only [↓reduceIte]
      exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hrk.ne') Complex.I_ne_zero)
        (Complex.exp_ne_zero _)
  · -- (2) Holomorphic coordinate disk symplectic area pi * r^2
    intro r hr
    have harea : ∫ ρ in (0 : ℝ)..r, (∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ) = Real.pi * r ^ 2 := by
      simp_rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    exact ⟨harea, by positivity⟩
  · -- (3) FOOO superpotential on CP^{n+1}
    intro n y k hy
    have hprod_ne : (∏ j : Fin (n + 1), y j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hy j
    have hd_all : ∀ i : Fin (n + 1),
        deriv (fun s : ℂ => foooW (n + 1) (Function.update y i s)) (y i) =
          1 - (y i * ∏ j : Fin (n + 1), y j)⁻¹ := fun i => by
      set S_rest : ℂ := ∑ j ∈ Finset.univ.erase i, y j
      set P_rest : ℂ := ∏ j ∈ Finset.univ.erase i, y j
      have hP_split : ∏ j : Fin (n + 1), y j = y i * P_rest :=
        (Finset.mul_prod_erase Finset.univ y (Finset.mem_univ i)).symm
      have hP_rest_ne : P_rest ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => hy j
      have hfn : (fun s : ℂ => foooW (n + 1) (Function.update y i s)) =
          fun s => (s + S_rest) + (s * P_rest)⁻¹ := by
        ext s; unfold foooW
        congr 1
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
          congr 1
          exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
          congr 2
          exact Finset.prod_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [hfn]
      have hlin : HasDerivAt (fun s : ℂ => s + S_rest) 1 (y i) :=
        (hasDerivAt_id' (y i)).add_const S_rest
      have hmul : HasDerivAt (fun s : ℂ => s * P_rest) P_rest (y i) :=
        ((hasDerivAt_id' (y i)).mul_const P_rest).congr_deriv (by ring)
      have hinv : HasDerivAt (fun s : ℂ => (s * P_rest)⁻¹) (-P_rest / (y i * P_rest) ^ 2) (y i) :=
        hmul.inv (mul_ne_zero (hy i) hP_rest_ne)
      have hd := (hlin.add hinv).deriv
      change deriv (fun s : ℂ => s + S_rest + (s * P_rest)⁻¹) _ = _ at hd
      rw [hd, hP_split]
      have hyi : y i ≠ 0 := hy i
      field_simp [hyi, hP_rest_ne]; ring
    refine ⟨hd_all k, ?_, ?_⟩
    · constructor
      · intro hcrit
        have hmul_one : ∀ i : Fin (n + 1), y i * ∏ j : Fin (n + 1), y j = 1 := fun i => by
          have hi := hcrit i; rw [hd_all i] at hi
          have hinv : (y i * ∏ j : Fin (n + 1), y j)⁻¹ = 1 := by linear_combination -hi
          exact inv_eq_one.mp hinv
        have heq : ∀ i : Fin (n + 1), y i = y 0 := fun i =>
          mul_right_cancel₀ hprod_ne ((hmul_one i).trans (hmul_one 0).symm)
        refine ⟨heq, ?_⟩
        have h0 := hmul_one 0
        have hprod_eq : ∏ j : Fin (n + 1), y j = (y 0) ^ (n + 1) := by
          simp_rw [heq]; simp [Finset.prod_const]
        rw [hprod_eq] at h0
        simpa [pow_succ'] using h0
      · rintro ⟨heq, hpow⟩ i
        rw [hd_all i, heq i]
        have hprod_eq : ∏ j : Fin (n + 1), y j = (y 0) ^ (n + 1) := by
          simp_rw [heq]; simp [Finset.prod_const]
        rw [hprod_eq, show y 0 * (y 0) ^ (n + 1) = (y 0) ^ (n + 2) by rw [← pow_succ'], hpow]
        simp
    · intro heq hpow
      unfold foooW
      have hsum : ∑ j : Fin (n + 1), y j = ((n + 1 : ℕ) : ℂ) * y 0 := by
        simp_rw [heq]; simp [Finset.sum_const, nsmul_eq_mul]
      have hprod : ∏ j : Fin (n + 1), y j = (y 0) ^ (n + 1) := by
        simp_rw [heq]; simp [Finset.prod_const]
      rw [hsum, hprod]
      have hinv : ((y 0) ^ (n + 1))⁻¹ = y 0 := by
        have hne : (y 0) ^ (n + 1) ≠ 0 := pow_ne_zero _ (hy 0)
        apply mul_left_cancel₀ hne
        rw [mul_inv_cancel₀ hne, ← pow_succ, hpow]
      rw [hinv]; push_cast; ring
