import OMAStatements.S_mo_467827
import Mathlib

open MvPolynomial OMA.S_mo_467827 in
theorem OMA.solution : type_of% @OMA.S_mo_467827.main := by
  let V : Bool → MvPolynomial Bool ℤ := fun b => if b then X false else 1
  refine ⟨Bool, inferInstance, V, 2, ?_, ?_⟩
  · intro p hp hp2
    let : Fact p.Prime := ⟨hp⟩
    have hred : reduce p V = fun b : Bool => if b then X false else 1 := funext fun b => by cases b <;> simp [reduce, V]
    rw [hred]
    have h2 : (2 : ZMod p) ≠ 0 := fun h => by
      have := congrArg ZMod.val h; simp [ZMod.val_ofNat, Nat.mod_eq_of_lt hp2] at this
    let a : ZMod p := (2 : ZMod p)⁻¹
    have ha : a * 2 = 1 := inv_mul_cancel₀ h2
    refine ⟨⟨fun b => if b then Polynomial.C a * Polynomial.X ^ 2 else Polynomial.X,
      fun b => by cases b <;> simp [← two_mul, ← mul_assoc, ← map_mul, ha]⟩, ?_⟩
    let P := MvPolynomial Bool (ZMod p)
    let D : Derivation (ZMod p) P P := mkDerivation (ZMod p) (fun b : Bool => if b then X false else 1)
    let T : P →ₐ[ZMod p] P := aeval (fun b : Bool => if b then X true + C a * X false ^ 2 else X false)
    let S : P →ₐ[ZMod p] P := aeval (fun b : Bool => if b then X true - C a * X false ^ 2 else X false)
    have hT : Function.Injective T := by
      have hST : S.comp T = AlgHom.id (ZMod p) P := MvPolynomial.algHom_ext fun b => by
        change S (T (X b)) = X b
        have hTX (c : Bool) : T (X c) = if c then X true + C a * X false ^ 2 else X false := aeval_X _ _
        have hSX (c : Bool) : S (X c) = if c then X true - C a * X false ^ 2 else X false := aeval_X _ _
        have hSC (r : ZMod p) : S (C r) = C r := aeval_C _ _
        cases b <;> simp [hTX, hSX, hSC]
      have hleft : Function.LeftInverse S T := fun f => congrArg (fun A : P →ₐ[ZMod p] P => A f) hST
      exact hleft.injective
    have haC : (C a : P) * 2 = 1 := by simpa [map_mul, map_ofNat] using congrArg (C (σ := Bool)) ha
    have hgen (b : Bool) : T (D (X b)) = pderiv false (T (X b)) := by
      cases b
      · rw [show D (X false) = 1 from mkDerivation_X _ _ _, show T (X false) = X false from aeval_X _ _]; simp
      · rw [show D (X true) = X false from mkDerivation_X _ _ _,
          show T (X true) = X true + C a * X false ^ 2 from aeval_X _ _,
          show T (X false) = X false from aeval_X _ _]
        simp [pderiv_X_of_ne (by decide : true ≠ false), ← mul_assoc, haC]
    have hcomm (f : P) : T (D f) = pderiv false (T f) := by
      induction f using MvPolynomial.induction_on with
      | C r => rw [MvPolynomial.derivation_C, map_zero, show T (C r) = C r from MvPolynomial.aeval_C _ _, MvPolynomial.pderiv_C]
      | add f g hf hg => simp [hf, hg]
      | mul_X f b hf => simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hgen, hf]
    have hit (k : ℕ) (f : P) : T (D^[k] f) = (pderiv false)^[k] (T f) := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply', hcomm, ih]
    have pzero (f : P) : (pderiv false)^[p] f = 0 := by
      have form (k : ℕ) (m : Bool →₀ ℕ) : coeff m ((pderiv false)^[k] f) =
          coeff (m + Finsupp.single false k) f * ((m false + k).descFactorial k : ZMod p) := by
        induction k generalizing m with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', coeff_pderiv, ih, add_assoc, ← Finsupp.single_add, add_comm 1 k]
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          rw [show m false + 1 + k = m false + (k + 1) by omega, Nat.descFactorial_succ,
            show m false + (k + 1) - k = m false + 1 by omega, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
      ext m
      rw [form, coeff_zero, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      obtain ⟨k, hk⟩ := hp.dvd_factorial.2 le_rfl
      simp [show (p.factorial : ZMod p) = 0 by rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]]
    intro f; apply hT; change T (D^[p] f) = T 0; rw [hit, pzero, map_zero]
  · rintro ⟨u, hu⟩
    have h0 := congrArg (·.coeff 0) (hu false).2
    have h1 := congrArg (·.coeff 1) (hu true).2
    simp [V, Polynomial.coeff_derivative] at h0 h1; omega
