import OMAStatements.S_mo_384481

open Polynomial Matrix

theorem OMA.solution : type_of% @OMA.S_mo_384481.main := by
  intro k _ n _ A B R _ _ _ C ⟨a, b, hab⟩
  have hR : C.mR (C.left (C.t * a)) + C.mR (C.right (C.u * b)) = 1 := by
    rw [← map_add, hab, map_one]
  have hRU : C.mR (C.left (C.t * a)) * C.U + C.mR (C.right (C.u * b)) * C.U = C.U := by
    rw [← add_mul, hR, one_mul]
  have hL : C.mR (C.left (C.t * a)) =
      Polynomial.toLaurent.mapMatrix ((X : Polynomial k) • C.mA a) := by
    rw [C.glueLeft, map_mul, C.coordA, smul_mul_assoc, one_mul]
  have hRt : C.mR (C.right (C.u * b)) * C.U =
      C.U * (OMA.S_mo_384481.atInfinity k).mapMatrix ((X : Polynomial k) • C.mB b) := by
    rw [C.glueRight, map_mul, C.coordB, smul_mul_assoc, one_mul]
  rw [hL, hRt] at hRU
  have hEq : Polynomial.toLaurent.mapMatrix (1 - (X : Polynomial k) • C.mA a) =
      C.U * (OMA.S_mo_384481.atInfinity k).mapMatrix ((X : Polynomial k) • C.mB b) * C.V := by
    have h1 : (1 - Polynomial.toLaurent.mapMatrix ((X : Polynomial k) • C.mA a)) * C.U =
        C.U * (OMA.S_mo_384481.atInfinity k).mapMatrix ((X : Polynomial k) • C.mB b) := by
      rw [sub_mul, one_mul]
      exact (eq_sub_of_add_eq' hRU).symm
    have h2 := congrArg (· * C.V) h1
    simp only [mul_assoc, C.inv, mul_one] at h2
    rw [map_sub, map_one, mul_assoc]
    exact h2
  have hdet := congrArg Matrix.det hEq
  rw [← RingHom.map_det, Matrix.det_mul, Matrix.det_mul, mul_comm C.U.det, mul_assoc,
      ← Matrix.det_mul, C.inv, Matrix.det_one, mul_one,
      ← RingHom.map_det] at hdet
  have hcoeff := congrArg (fun f : LaurentPolynomial k => f.coeff 0) hdet
  have htoL : ∀ p : Polynomial k, (Polynomial.toLaurent p).coeff 0 = p.coeff 0 := fun p => by
    change (Finsupp.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ) p.toFinsupp.coeff) ((Nat.castEmbedding : ℕ ↪ ℤ) 0) = p.coeff 0
    rw [Finsupp.mapDomain_apply (Nat.castEmbedding : ℕ ↪ ℤ).injective]
    rfl
  have hlhs : (Polynomial.toLaurent (1 - (X : Polynomial k) • C.mA a).det).coeff 0 = 1 := by
    have hmat : (Polynomial.evalRingHom (0 : k)).mapMatrix (1 - (X : Polynomial k) • C.mA a) = 1 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, map_sub, smul_eq_mul, Polynomial.coe_evalRingHom]
      split_ifs <;> simp
    have h0 : ((1 - (X : Polynomial k) • C.mA a).det).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      change (Polynomial.evalRingHom (0 : k)) (1 - (X : Polynomial k) • C.mA a).det = 1
      rw [RingHom.map_det, hmat, Matrix.det_one]
    rw [htoL, h0]
  have hrhs : (OMA.S_mo_384481.atInfinity k ((X : Polynomial k) • C.mB b).det).coeff 0 = 0 := by
    have hmat : (Polynomial.evalRingHom (0 : k)).mapMatrix ((X : Polynomial k) • C.mB b) = 0 := by
      ext i j
      simp
    have h0 : (((X : Polynomial k) • C.mB b).det).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      change (Polynomial.evalRingHom (0 : k)) ((X : Polynomial k) • C.mB b).det = 0
      rw [RingHom.map_det, hmat, Matrix.det_zero]
    change (LaurentPolynomial.invert (Polynomial.toLaurent ((X : Polynomial k) • C.mB b).det)).coeff 0 = 0
    have hinv : ∀ f : LaurentPolynomial k, (LaurentPolynomial.invert f).coeff 0 = f.coeff 0 := by
      intro f
      induction f using LaurentPolynomial.induction_on' with
      | C_mul_T m a =>
        rw [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
            ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, neg_eq_zero]
      | add f g hf hg =>
        simp [hf, hg]
    rw [hinv, htoL, h0]
  rw [hlhs, hrhs] at hcoeff
  exact one_ne_zero hcoeff
