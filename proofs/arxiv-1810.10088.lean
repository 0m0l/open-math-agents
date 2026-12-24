import OMAStatements.S_arxiv_1810_10088
import Mathlib

open OMA.S_arxiv_1810_10088 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_10088.main := by
  refine ⟨?_, ?_⟩
  · intro p hp R _ _ d a m s l hX hm hs hl hal
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
    have key : ∀ y : R, d (Polynomial.X * Polynomial.C y) = 0 →
        d (Polynomial.C y) = - Polynomial.X ^ q * Polynomial.C (a * y) := by
      intro y hy
      rw [Derivation.leibniz, hX, smul_eq_mul, smul_eq_mul] at hy
      apply Polynomial.isRegular_X.left
      change Polynomial.X * _ = Polynomial.X * _
      rw [Polynomial.C_mul]
      linear_combination hy
    have pw : ∀ k : ℕ, d (Polynomial.X ^ k) =
      (k : ZMod (q+1)) • (Polynomial.X ^ (k + (q + 1) - 1) * Polynomial.C a) := by
      intro k
      rw [Derivation.leibniz_pow, hX, Nat.cast_smul_eq_nsmul]
      rcases k with _ | k
      · simp
      · congr 1
        rw [smul_eq_mul, show k + 1 + (q + 1) - 1 = k + (q + 1) by omega,
          Nat.add_sub_cancel]
        ring
    refine ⟨key m hm, key s hs, ?_, pw, ?_⟩
    · rw [key l hl, hal]; simp
    · rw [pw, ZMod.natCast_self, zero_smul]
  · intro p hp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
    have haa : eAlpha1 (q+1) * eAlpha1 (q+1) = 0 := by
      change mulB _ _ = zeroB _
      simp [mulB, eAlpha1, zeroB]
    have hal : eAlpha1 (q+1) * eLam1 (q+1) = 0 := by
      change mulB _ _ = zeroB _
      simp [mulB, eAlpha1, eLam1, zeroB]
    refine ⟨?_, ?_, haa, hal, ?_⟩
    · change mulB _ _ = _
      simp [mulB, eAlpha1, eLam2Lam1, eLam2Lam1Alpha1]
    · change mulB _ _ = _
      simp [mulB, eLam1, eLam2Alpha1, eLam2Lam1Alpha1]
    intro t m s
    have hCC : (MvPolynomial.C (eAlpha1 (q+1)) : MvPolynomial (Fin 3) (B (q+1))) *
        MvPolynomial.C (eAlpha1 (q+1)) = 0 := by rw [← MvPolynomial.C_mul, haa, MvPolynomial.C_0]
    have hCl : (MvPolynomial.C (eAlpha1 (q+1)) : MvPolynomial (Fin 3) (B (q+1))) *
        MvPolynomial.C (eLam1 (q+1)) = 0 := by rw [← MvPolynomial.C_mul, hal, MvPolynomial.C_0]
    let D0 : Derivation (B (q+1)) (MvPolynomial (Fin 3) (B (q+1))) (MvPolynomial (Fin 3) (B (q+1))) :=
      MvPolynomial.mkDerivation _ ![t ^ (q+1), - t ^ q * m, - t ^ q * s]
    let D := (MvPolynomial.C (eAlpha1 (q+1)) : MvPolynomial (Fin 3) (B (q+1))) • D0
    have hD : ∀ f, D f = MvPolynomial.C (eAlpha1 (q+1)) * D0 f := fun f => rfl
    have h0 : D0 t = t ^ (q+1) := MvPolynomial.mkDerivation_X _ _ _
    have h1 : D0 m = - t ^ q * m := MvPolynomial.mkDerivation_X _ _ _
    have h2 : D0 s = - t ^ q * s := MvPolynomial.mkDerivation_X _ _ _
    have hC : ∀ c, D0 (MvPolynomial.C c) = 0 := fun c => MvPolynomial.derivation_C D0 c
    have htm : D (t * m) = 0 := by
      rw [hD, Derivation.leibniz, h0, h1, smul_eq_mul, smul_eq_mul]; ring
    refine ⟨D, ?_, ?_, ?_, ?_, htm, ?_, ?_, ?_, ?_⟩
    · rw [hD, h0]; ring
    · rw [hD, h1, Nat.add_sub_cancel]; ring
    · rw [hD, h2, Nat.add_sub_cancel]; ring
    · rw [hD, hC, mul_zero]
    · rw [hD, Derivation.leibniz, h0, h2, smul_eq_mul, smul_eq_mul]; ring
    · rw [hD, Derivation.leibniz, h0, hC, smul_eq_mul, smul_eq_mul]
      linear_combination t ^ (q+1) * hCl
    · intro f
      rw [hD, hD, Derivation.leibniz, hC, smul_eq_mul, smul_zero, add_zero, ← mul_assoc, hCC,
        zero_mul]
    · intro n hn
      refine ⟨by rw [Derivation.leibniz_pow, htm, smul_zero, smul_zero], ?_⟩
      intro hpn h
      apply hpn
      rw [← ZMod.natCast_eq_zero_iff]
      have h' := congrArg (MvPolynomial.eval (fun _ => (1 : B (q+1)))) h
      have e : ∀ x y : B (q+1), x * y = mulB x y := fun _ _ => rfl
      have e' : ∀ x y : B (q+1), x + y = addB x y := fun _ _ => rfl
      have e0 : (0 : B (q+1)) = zeroB _ := rfl
      split_ifs at h' with h2
      · simp only [t, m, s, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
          one_pow, mul_one, one_mul, map_zero] at h'
        rw [e, e', e0] at h'
        have := congrArg B.c0 h'
        simpa [mulB, addB, zeroB, eLam2Lam1] using this
      · simp only [t, m, s, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
          one_pow, mul_one, one_mul, map_zero, zero_add] at h'
        exact congrArg B.c0 h'
