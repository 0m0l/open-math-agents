import OMAStatements.S_mo_310397
import Mathlib

open OMA.S_mo_310397

namespace OMA.P_mo_310397

lemma theta_theta (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    unitaryTheta n (unitaryTheta n g) = g := by
  have h1 : unitaryLAction n (Multiplicative.ofAdd (1 : ZMod 2)) = unitaryTheta n := by
    change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then 1
      else unitaryTheta n) = _
    rw [toAdd_ofAdd, if_neg (by decide)]
  have hmul := map_mul (unitaryLAction n) (Multiplicative.ofAdd (1 : ZMod 2))
    (Multiplicative.ofAdd (1 : ZMod 2))
  have h0 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
    decide
  rw [h0, map_one, h1] at hmul
  have hg := congr_arg (fun e : MulAut _ => e g) hmul.symm
  simpa using hg

lemma theta_val (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (unitaryTheta n g).val = Phi n * g.inv.transpose * ((PhiGL n)⁻¹).val := rfl

lemma phi_diag (n : ℕ) (β : Fin n → ℂ) :
    Phi n * Matrix.diagonal β = Matrix.diagonal (fun i => β i.rev) * Phi n := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Phi, Matrix.of_apply]
  split_ifs with h
  · have hj : j = i.rev := Fin.ext (by rw [Fin.val_rev]; omega)
    subst hj
    ring
  · simp

lemma theta_diag (n : ℕ) (α : Fin n → ℂ) (hα : ∀ i, α i ≠ 0) :
    unitaryTheta n (diagGL α hα) =
      diagGL (fun i => (α i.rev)⁻¹) (fun i => inv_ne_zero (hα i.rev)) := by
  apply Units.ext
  rw [theta_val]
  change Phi n * (Matrix.diagonal (fun i => (α i)⁻¹)).transpose * ((PhiGL n)⁻¹).val =
    Matrix.diagonal (fun i => (α i.rev)⁻¹)
  rw [Matrix.diagonal_transpose, phi_diag, Matrix.mul_assoc]
  have := Units.mul_inv (PhiGL n)
  change Matrix.diagonal (fun i => (α i.rev)⁻¹) * ((PhiGL n).val * ((PhiGL n)⁻¹).val) = _
  rw [this, Matrix.mul_one]

lemma det_theta (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Matrix.det (g * unitaryTheta n g).val = 1 := by
  rw [Units.val_mul, theta_val, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  have h1 : g.val.det * g.inv.det = 1 := by rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
  have h2 : (Phi n).det * ((PhiGL n)⁻¹).val.det = 1 := by
    have := Units.mul_inv (PhiGL n)
    rw [← Matrix.det_mul]
    change ((PhiGL n).val * ((PhiGL n)⁻¹).val).det = 1
    rw [this, Matrix.det_one]
  linear_combination ((Phi n).det * ((PhiGL n)⁻¹).val.det) * h1 + h2

end OMA.P_mo_310397

open OMA.P_mo_310397 in
theorem OMA.solution : type_of% @OMA.S_mo_310397.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨fun p q h => ?_, MonoidHom.ext fun p => rfl⟩
    have h1 : p.left = q.left := congrArg (fun x => x.left.1) h
    have h2 : p.right = q.right := congrArg (fun x => x.right) h
    exact SemidirectProduct.ext h1 h2
  · intro n α hα
    show (diagGL α hα, unitaryTheta n (diagGL α hα)) = _
    rw [theta_diag]
  · intro n g
    have hact : resGL2LAction n (Multiplicative.ofAdd (1 : ZMod 2)) = MulEquiv.prodComm := by
      change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then 1
        else MulEquiv.prodComm) = _
      rw [toAdd_ofAdd, if_neg (by decide)]
    refine ⟨?_, ?_⟩
    · rw [pow_two]
      apply SemidirectProduct.ext
      · rw [SemidirectProduct.mul_left]
        change (g, unitaryTheta n g) * resGL2LAction n (Multiplicative.ofAdd (1 : ZMod 2))
          (g, unitaryTheta n g) = (g * unitaryTheta n g, unitaryTheta n g * g)
        rw [hact]
        rfl
      · rw [SemidirectProduct.mul_right]
        exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1)
    · rw [map_mul, theta_theta]
      group
  · intro n α hα
    exact det_theta n _
  · intro n d hd
    refine ⟨fun p q h => ?_, fun g x => rfl, fun g => ?_, fun X α => ?_⟩
    · have h1 : p.1 = q.1 := congrArg (fun x => x.left 0) h
      have h2 : p.2 = q.2 := congrArg (fun x => x.right) h
      exact Prod.ext h1 h2
    · have key : ∀ k : ℕ, (baseChangeGL n d (g, Multiplicative.ofAdd (1 : ZMod d))) ^ k =
          ⟨fun _ => g ^ k, Multiplicative.ofAdd (1 : ZMod d) ^ k⟩ := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero]
          apply SemidirectProduct.ext
          · funext j
            simp
          · simp
        | succ k ih =>
          rw [pow_succ, ih]
          apply SemidirectProduct.ext
          · funext j
            rw [pow_succ]
            rfl
          · exact (pow_succ _ k).symm
      rw [key]
      apply SemidirectProduct.ext
      · rfl
      · show Multiplicative.ofAdd (1 : ZMod d) ^ d = 1
        rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]
        rfl
    · have hζ := Complex.isPrimitiveRoot_exp d (by omega)
      have hne : NeZero d := ⟨by omega⟩
      have key : ∀ y : ℂ, 1 - y ^ d = ∏ k : Fin d,
          (1 - (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) ^ k.val * y) := by
        intro y
        rw [show (1 : ℂ) - y ^ d = 1 ^ d - y ^ d by rw [one_pow],
          hζ.pow_sub_pow_eq_prod_sub_mul 1 y hd]
        symm
        apply Finset.prod_bij (fun k _ => (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) ^ k.val)
        · intro k _
          rw [Polynomial.mem_nthRootsFinset hd]
          rw [← pow_mul, mul_comm k.val d, pow_mul, hζ.pow_eq_one, one_pow]
        · intro a _ b _ h
          exact Fin.ext (hζ.pow_inj a.isLt b.isLt h)
        · intro ξ hξ
          obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hd 1).1 hξ)
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, e⟩
        · intro k _
          rfl
      simp only [Matrix.diagonal_pow, ← Matrix.diagonal_smul, ← Matrix.diagonal_one,
        Matrix.diagonal_sub, Matrix.det_diagonal]
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro i _
      simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
      rw [← mul_pow, key]
      apply Finset.prod_congr rfl
      intro k _
      ring
