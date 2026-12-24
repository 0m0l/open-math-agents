import OMAStatements.S_mo_310397
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_310397

namespace BaseChangeProof

lemma factor {d : ℕ} (hd : 0 < d) (z : ℂ) :
    1 - z ^ d = ∏ k : Fin d, (1 - Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) ^ k.val * z) := by
  classical
  by_cases hz : z = 0
  · simp [hz, zero_pow hd.ne']
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have : NeZero d := ⟨hd.ne'⟩
  have he := congrArg (Polynomial.eval z⁻¹) (Polynomial.X_pow_sub_one_eq_prod hd hζ)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at he
  calc
    1 - z ^ d = ((z⁻¹) ^ d - 1) * z ^ d := by
      rw [sub_mul, ← mul_pow, inv_mul_cancel₀ hz, one_pow, one_mul]
    _ = (∏ k : Fin d, (z⁻¹ - ζ ^ k.val)) * z ^ d := by
      rw [he]
      congr 1
      symm
      refine Finset.prod_bij (fun k _ => ζ ^ k.val) ?_ ?_ ?_ (by intros; rfl)
      · intro k _
        rw [Polynomial.mem_nthRootsFinset hd, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      · intro i _ j _ hij
        exact Fin.ext (hζ.pow_inj i.isLt j.isLt hij)
      · intro x hx
        rw [Polynomial.mem_nthRootsFinset hd] at hx
        obtain ⟨m, hm, heq⟩ := hζ.eq_pow_of_pow_eq_one hx
        exact ⟨⟨m, hm⟩, Finset.mem_univ _, heq⟩
    _ = _ := by
      have hp : (∏ _k : Fin d, z) = z ^ d := by simp
      rw [← hp, ← Finset.prod_mul_distrib]
      simp only [sub_mul, inv_mul_cancel₀ hz, ζ]

lemma theta {n : ℕ} (α : Fin n → ℂ) (ha : ∀ i, α i ≠ 0) :
    unitaryTheta n (diagGL α ha) =
      diagGL (fun i => (α i.rev)⁻¹) (fun i => inv_ne_zero (ha i.rev)) := by
  change PhiGL n * invTransposeAut n (diagGL α ha) * (PhiGL n)⁻¹ = _
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  change Phi n * (Matrix.diagonal (fun i => (α i)⁻¹)).transpose =
    Matrix.diagonal (fun i => (α i.rev)⁻¹) * Phi n
  ext i j
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Phi, Matrix.of_apply]
  split
  · have hj : j = i.rev := by apply Fin.ext; rw [Fin.val_rev]; omega
    rw [hj, mul_comm]
  · simp

end BaseChangeProof

open BaseChangeProof

theorem OMA.solution : type_of% @OMA.S_mo_310397.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, rfl⟩
    intro p q h
    exact SemidirectProduct.ext
      (congrArg (fun x : LGroupResGL2 n => x.left.1) h)
      (congrArg (fun x : LGroupResGL2 n => x.right) h)
  · intro n α ha
    exact congrArg (Prod.mk (diagGL α ha)) (theta α ha)
  · intro n g
    constructor
    · rw [pow_two]
      apply SemidirectProduct.ext
      · rfl
      · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1
        decide
    · let s := Multiplicative.ofAdd (1 : ZMod 2)
      have hs : s * s = 1 := by decide
      have ht : unitaryTheta n (unitaryTheta n g) = g := by
        have h := map_mul (unitaryLAction n) s s
        rw [hs, map_one] at h
        exact congrArg (fun e : MulAut _ => e g) h.symm
      rw [map_mul, ht, inv_mul_cancel_left]
  · intro n α ha
    let c := diagGL α ha
    change Matrix.det (c.val * ((PhiGL n).val * c.inv.transpose * (PhiGL n).inv)) = 1
    have hc := congrArg Matrix.det c.val_inv
    have hp := congrArg Matrix.det (PhiGL n).val_inv
    simp only [Matrix.det_mul, Matrix.det_one] at hc hp
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc
      _ = (c.val.det * c.inv.det) * ((PhiGL n).val.det * (PhiGL n).inv.det) := by ring
      _ = 1 := by rw [hc, hp, one_mul]
  · intro n d hd
    refine ⟨?_, fun _ _ => rfl, ?_, ?_⟩
    · intro p q h
      exact Prod.ext (congrArg (fun x : LGroupResGL n d => x.left 0) h)
        (congrArg (fun x : LGroupResGL n d => x.right) h)
    · intro g
      rw [← map_pow]
      apply SemidirectProduct.ext
      · rfl
      · change (Multiplicative.ofAdd (1 : ZMod d)) ^ d = 1
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
        rfl
    · intro X α
      simp only [Matrix.diagonal_pow, ← Matrix.diagonal_smul, ← Matrix.diagonal_one,
        Matrix.diagonal_sub, Matrix.det_diagonal, Pi.sub_apply, Pi.smul_apply,
        Pi.pow_apply, smul_eq_mul]
      rw [Finset.prod_comm (s := Finset.univ (α := Fin d))]
      apply Finset.prod_congr rfl
      intro i _
      simpa only [mul_pow, mul_assoc] using factor hd (X * α i)
