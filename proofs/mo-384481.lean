import OMAStatements.S_mo_384481

open Polynomial OMA.S_mo_384481

namespace OMA_Helpers

lemma c0 {k : Type} [Field k] (p : k[X]) : (Polynomial.toLaurent p).coeff 0 = p.coeff 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  have := Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective p.toFinsupp.coeff 0
  exact this.trans (by cases p; rfl)

lemma c1 {k : Type} [Field k] (p : k[X]) : ((atInfinity k) p).coeff 0 = p.coeff 0 := by
  have : (atInfinity k) p = LaurentPolynomial.invert (Polynomial.toLaurent p) := rfl
  rw [this, LaurentPolynomial.invert_apply, neg_zero, c0]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_384481.main := by
  intro k _ n _ A B R _ _ _ C ⟨a, b, h⟩
  set P := C.mA a
  set Q := C.mB b
  have hP : C.mA (C.t * a) = (X : k[X]) • P := by
    rw [map_mul, C.coordA, Matrix.smul_mul, Matrix.one_mul]
  have hQ : C.mB (C.u * b) = (X : k[X]) • Q := by
    rw [map_mul, C.coordB, Matrix.smul_mul, Matrix.one_mul]
  have h1 := congrArg (fun M => M * C.U) (congrArg C.mR h)
  simp only [map_add, map_one, add_mul, one_mul, C.glueLeft, C.glueRight, hP, hQ] at h1
  have h2 : C.U * (atInfinity k).mapMatrix ((X : k[X]) • Q) =
      Polynomial.toLaurent.mapMatrix (1 - (X : k[X]) • P) * C.U := by
    rw [map_sub, map_one, sub_mul, one_mul, eq_sub_iff_add_eq, add_comm]; exact h1
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det] at h3
  have hu : IsUnit C.U.det := by
    have := congrArg Matrix.det C.inv
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  rw [mul_comm] at h3
  have h4 := hu.mul_right_cancel h3
  rw [Matrix.det_smul, Fintype.card_fin] at h4
  have h5 := congrArg (fun f : LaurentPolynomial k => f.coeff 0) h4
  have hn : n ≠ 0 := by
    intro hn; subst hn; exact (Fin.isEmpty'.false (Classical.arbitrary (Fin 0)))
  have hl : ((atInfinity k) ((X : k[X]) ^ n * Q.det)).coeff 0 = 0 := by
    rw [OMA_Helpers.c1, coeff_zero_eq_eval_zero]; simp [hn]
  have hr : (Polynomial.toLaurent (1 - (X : k[X]) • P).det).coeff 0 = 1 := by
    rw [OMA_Helpers.c0, coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det, map_sub,
      map_one]
    have : (evalRingHom (0:k)).mapMatrix ((X : k[X]) • P) = 0 := by
      ext i j; simp
    rw [this, sub_zero, Matrix.det_one]
  rw [hl, hr] at h5
  exact zero_ne_one h5
