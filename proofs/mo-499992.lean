import OMAStatements.S_mo_499992
import Mathlib

open OMA.S_mo_499992

theorem OMA.solution : type_of% @OMA.S_mo_499992.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. CM type 2g distinct embeddings and equivariant injective map phi
    intro g E _ _ ι Φ _ hinj hconj hdisj
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | i) (j | j) heq
      · exact congrArg Sum.inl (hinj heq)
      · exact (hdisj i j heq).elim
      · exact (hdisj j i heq.symm).elim
      · have : Φ i = Φ j := by
          ext x
          have hx := congrArg (fun f : E →ₐ[ℚ] ℂ ↦ f x) heq
          dsimp [Complex.conjAe] at hx
          exact (starRingEnd ℂ).injective hx
        exact congrArg Sum.inr (hinj this)
    · intro x
      funext i
      exact hconj i x
    · intro hg x y hxy
      let i0 : Fin g := ⟨0, hg⟩
      exact (Φ i0).injective (congrFun hxy i0)
  · -- 2. Weight-k quotient invariance and single-form basis scaling
    intro g k M₁ M₂ τI τJ f h hJ1 hJ2 hf1 hh1 hf2
    refine ⟨fun hne ↦ ?_, fun hfJ ↦ ?_⟩
    · have hp1 : (siegelJ M₁ τI) ^ k ≠ 0 := pow_ne_zero k hJ1
      refine ⟨by rw [hh1]; exact mul_ne_zero hp1 hne, ?_⟩
      rw [hf1, hh1]
      exact mul_div_mul_left _ _ hp1
    · have hp2 : (siegelJ M₂ τJ) ^ k ≠ 0 := pow_ne_zero k hJ2
      rw [hf1, hf2, div_pow]
      field_simp [hp2, hfJ]
  · -- 3. Rational Fourier expansion Galois equivariance and algebraicity
    intro ι S a b q
    have hact : ∀ (σ : ℂ ≃+* ℂ) (c : ι → ℚ),
        σ (qEval S c q) = qEval S c (fun T ↦ σ (q T)) := by
      intro σ c
      unfold qEval
      rw [map_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [map_mul, map_ratCast]
    refine ⟨fun σ ↦ ⟨hact σ a, fun _ ↦ by rw [map_div₀, hact σ a, hact σ b]⟩, fun halg ↦ ?_⟩
    have halg_eval : ∀ c : ι → ℚ, IsAlgebraic ℚ (qEval S c q) := by
      intro c
      have hmem : qEval S c q ∈ algebraicClosure ℚ ℂ := by
        unfold qEval
        refine sum_mem fun T hT ↦ ?_
        exact mul_mem (algebraMap_mem (algebraicClosure ℚ ℂ) (c T)) (mem_algebraicClosure_iff.mpr (halg T hT))
      exact mem_algebraicClosure_iff.mp hmem
    refine ⟨halg_eval a, fun _ ↦ ?_⟩
    have ha_m : qEval S a q ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff.mpr (halg_eval a)
    have hb_m : qEval S b q ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff.mpr (halg_eval b)
    exact mem_algebraicClosure_iff.mp (div_mem ha_m hb_m)
  · -- 4. Genus-1 CM point tau = i
    intro k f
    let S1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks 0 (-1) 1 0
    let τ0 : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ Complex.I
    have hA : blkA S1 = 0 := by ext i j; rfl
    have hB : blkB S1 = -1 := by ext i j; rfl
    have hC : blkC S1 = 1 := by ext i j; rfl
    have hD : blkD S1 = 0 := by ext i j; rfl
    have hJ : siegelJ S1 τ0 = Complex.I := by
      unfold siegelJ
      rw [hC, hD, one_mul, add_zero, Matrix.det_fin_one]
    have hact : siegelAct S1 τ0 = τ0 := by
      unfold siegelAct
      rw [hA, hB, hC, hD, zero_mul, zero_add, one_mul, add_zero]
      let τinv : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ -Complex.I
      have hinv : τ0⁻¹ = τinv := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j; fin_cases i; fin_cases j
        rw [Matrix.mul_apply, Fin.sum_univ_one]; simp [τ0, τinv, Complex.I_sq]
      rw [hinv]
      ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Fin.sum_univ_one]; simp [τinv, τ0, Matrix.neg_apply, Matrix.one_apply]
    refine ⟨hact, hJ, fun hndvd hf ↦ ?_⟩
    rw [hact, hJ] at hf
    have hIk_ne1 : Complex.I ^ k ≠ 1 := by
      intro h1
      have hmod : Complex.I ^ (k % 4) = 1 := by
        rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul] at h1
        exact h1
      have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
      have hne0 : k % 4 ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
      interval_cases h : k % 4
      · exact hne0 rfl
      · have := congrArg Complex.im hmod; norm_num at this
      · rw [Complex.I_sq] at hmod; norm_num at hmod
      · rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring] at hmod
        have := congrArg Complex.im hmod; norm_num at this
    have hmul : (1 - Complex.I ^ k) * f τ0 = 0 := by linear_combination hf
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hIk_ne1.symm)
