import OMAStatements.S_mo_366820
import Mathlib

open OMA.S_mo_366820 in
theorem OMA.solution : type_of% @OMA.S_mo_366820.main := by
  refine ⟨?_, ?_⟩
  · intro K _ n ζ f hn hnK hζ
    have : NeZero n := ⟨by omega⟩
    have h1 : ζ ^ n = 1 := hζ.pow_eq_one
    have hk : ∀ k : ZMod n, (ζ ^ k.val) ^ n = 1 := by
      intro k
      rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
    refine ⟨?_, ?_, ?_⟩
    · intro p
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [superAct]
      · intro a b
        have : ζ ^ (a+b).val = ζ ^ a.val * ζ ^ b.val := by
          rw [← pow_add, ZMod.val_add]
          exact (pow_eq_pow_mod _ h1).symm
        simp [superAct, this, mul_assoc]
      · intro k
        refine ⟨rfl, ?_⟩
        simp [onSuper, superAct, mul_pow, hk k]
      · intro hy k h
        have h2 : ζ ^ k.val * p.2 = p.2 := congrArg Prod.snd h
        have h3 : ζ ^ k.val = 1 := mul_right_cancel₀ hy (h2.trans (one_mul _).symm)
        have h4 := (hζ.pow_eq_one_iff_dvd _).1 h3
        have h5 := Nat.eq_zero_of_dvd_of_lt h4 (ZMod.val_lt k)
        exact (ZMod.val_eq_zero k).1 h5
      · intro hy k
        apply Prod.ext
        · rfl
        · simp [superAct, hy]
    · intro p q hp hq
      constructor
      · intro h
        unfold onSuper at hp hq
        rw [← h, ← hp] at hq
        by_cases hy : p.2 = 0
        · rw [hy, zero_pow (by omega : n ≠ 0)] at hq
          have hq0 : q.2 = 0 := pow_eq_zero_iff (by omega : n ≠ 0) |>.1 hq
          refine ⟨0, ?_⟩
          apply Prod.ext
          · exact h.symm
          · simp [superAct, hy, hq0]
        · have h2 : (q.2 / p.2) ^ n = 1 := by
            rw [div_pow, hq, div_self (pow_ne_zero _ hy)]
          obtain ⟨i, hi, h3⟩ := hζ.eq_pow_of_pow_eq_one h2
          refine ⟨(i : ZMod n), ?_⟩
          apply Prod.ext
          · exact h.symm
          · simp only [superAct]
            rw [ZMod.val_natCast_of_lt hi, h3, div_mul_cancel₀ _ hy]
      · rintro ⟨k, rfl⟩
        rfl
    · intro hf p hp
      unfold isSmoothPt
      by_cases hy : p.2 = 0
      · left
        unfold onSuper at hp
        rw [hy, zero_pow (by omega : n ≠ 0)] at hp
        exact neg_ne_zero.2 (hf _ hp.symm)
      · right
        exact mul_ne_zero hnK (pow_ne_zero _ hy)
  · intro K _ g hg f h2
    refine ⟨fun p => rfl, ?_, ?_, ?_, ?_, by omega⟩
    · rintro ⟨p, hp, hy⟩ hinj
      have hp' : onSuper 2 f (p.1, -p.2) := by
        unfold onSuper at hp ⊢
        simpa using hp
      have := @hinj ⟨(p.1, -p.2), hp'⟩ ⟨p, hp⟩ rfl
      have h3 : -p.2 = p.2 := congrArg (fun q => q.1.2) this
      have h4 : (2:K) * p.2 = 0 := by linear_combination -h3
      exact (mul_ne_zero h2 hy) h4
    · have := (Polynomial.basisMonomials K).linearIndependent.comp (Fin.val : Fin g → ℕ) Fin.val_injective
      simpa [Function.comp_def, Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow] using this
    · intro x hx
      have := Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.2 hx)
      exact this
    · intro p i j k l h
      simp only [canonVec, ← pow_add, h]
