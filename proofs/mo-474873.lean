import OMAStatements.S_mo_474873
import Mathlib

open Matrix OMA.S_mo_474873

theorem fwd474873 {d m N : ℕ} (A : Fin N → Mat (Fin d × Fin m)) (h : HasTensorForm A) :
    HasMatrixUnits A := by
  obtain ⟨U, hU1, hU2, B, -, hA⟩ := h
  have hk : ∀ (X Y : Mat (Fin d)) (Z W : Mat (Fin m)),
      kronecker X Z * kronecker Y W = kronecker (X*Y) (Z*W) :=
    fun X Y Z W => (mul_kronecker_mul X Y Z W).symm
  refine ⟨fun a b => U.conjTranspose * Matrix.kronecker (1 : Mat (Fin d)) (single a b (1:ℂ)) * U,
    ?_, ?_, ?_, ?_⟩
  · intro a b c e
    have : U.conjTranspose * Matrix.kronecker (1 : Mat (Fin d)) (single a b (1:ℂ)) * U *
        (U.conjTranspose * Matrix.kronecker (1 : Mat (Fin d)) (single c e (1:ℂ)) * U) =
        U.conjTranspose * (Matrix.kronecker (1 : Mat (Fin d)) (single a b (1:ℂ)) *
          Matrix.kronecker (1 : Mat (Fin d)) (single c e (1:ℂ))) * U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hU1, Matrix.one_mul]
    rw [this, hk, Matrix.mul_one]
    by_cases hbc : b = c
    · subst hbc; simp [single_mul_single_same]
    · simp [single_mul_single_of_ne (1:ℂ) a b c hbc, hbc]
  · intro a b
    simp [Matrix.conjTranspose_mul, conjTranspose_kronecker, Matrix.mul_assoc]
  · rw [← Finset.sum_mul, ← Finset.mul_sum]
    have : (∑ a : Fin m, Matrix.kronecker (1 : Mat (Fin d)) (single a a (1:ℂ))) = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [Matrix.sum_apply, kroneckerMap_apply, single_apply, one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have h0 : ∀ c : Fin m, ¬ (c = a ∧ c = b) := fun c h => hab (h.1.symm.trans h.2)
        simp [h0, hab]
    rw [this, Matrix.mul_one, hU2]
  · intro i a b
    have hAi : A i = U.conjTranspose * Matrix.kronecker (B i) (1 : Mat (Fin m)) * U := by
      rw [← hA i]
      simp only [← Matrix.mul_assoc, hU2, Matrix.one_mul]
      rw [Matrix.mul_assoc, hU2, Matrix.mul_one]
    rw [hAi]
    have e1 : ∀ X Y : Mat (Fin d × Fin m), U.conjTranspose * X * U * (U.conjTranspose * Y * U) =
        U.conjTranspose * (X * Y) * U := by
      intro X Y
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hU1, Matrix.one_mul]
    rw [e1, e1, hk, hk]
    simp

theorem entry474873 {n : Type} [Fintype n] (W M : Matrix n n ℂ) (p q : n) :
    (W.conjTranspose * M * W) p q = star (fun x => W x p) ⬝ᵥ (M *ᵥ fun x => W x q) := by
  simp only [Matrix.mul_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum,
    conjTranspose_apply, Pi.star_apply, mul_assoc]
  rw [Finset.sum_comm]

theorem rev474873 {d m N : ℕ} (A : Fin N → Mat (Fin d × Fin m)) (hm : 0 < m)
    (hA : ∀ i, (A i).conjTranspose = A i) (h : HasMatrixUnits A) : HasTensorForm A := by
  obtain ⟨E, hmul, hct, hsum, hcomm⟩ := h
  set a0 : Fin m := ⟨0, hm⟩ with ha0
  set P := E a0 a0 with hP
  have htrE : ∀ a, (E a a).trace = P.trace := by
    intro a
    have h1 : E a a = E a a0 * E a0 a := by rw [hmul]; simp
    have h2 : P = E a0 a * E a a0 := by rw [hmul]; simp [P]
    rw [h1, h2, Matrix.trace_mul_comm]
  have htr : P.trace = (d : ℂ) := by
    have := congrArg Matrix.trace hsum
    rw [Matrix.trace_sum, Matrix.trace_one] at this
    simp only [htrE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.card_prod] at this
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast at this
    exact mul_left_cancel₀ hm' (this.trans (mul_comm _ _))
  have hPP : P * P = P := by rw [hP, hmul]; simp
  let bE := (EuclideanSpace.basisFun (Fin d × Fin m) ℂ).toBasis
  let T : EuclideanSpace ℂ (Fin d × Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin d × Fin m) :=
    Matrix.toLin bE bE P
  have hT : ∀ x, WithLp.ofLp (T x) = P *ᵥ WithLp.ofLp x := fun x => rfl
  have hidem : IsIdempotentElem T := by
    show T * T = T
    rw [Module.End.mul_eq_comp, ← Matrix.toLin_mul bE bE bE, hPP]
  have htrT : LinearMap.trace ℂ _ T = (d : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ bE T, LinearMap.toMatrix_toLin, htr]
  have hrank : Module.finrank ℂ (LinearMap.range T) = d := by
    have := ((LinearMap.isProj_range_iff_isIdempotentElem T).mpr hidem).trace
    rw [htrT] at this
    exact_mod_cast this.symm
  let ob := (stdOrthonormalBasis ℂ (LinearMap.range T)).reindex (finCongr hrank)
  let u : Fin d → (Fin d × Fin m) → ℂ := fun k => WithLp.ofLp ((ob k : LinearMap.range T) :
    EuclideanSpace ℂ (Fin d × Fin m))
  have hfix : ∀ k, P *ᵥ u k = u k := by
    intro k
    obtain ⟨y, hy⟩ := (ob k).2
    have : T (T y) = T y := by
      have := congrArg (fun f => f y) hidem.eq
      simpa using this
    simp only [u]
    rw [← hT, ← hy, this]
  have horth : ∀ k l, star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k l
    have := orthonormal_iff_ite.mp ob.orthonormal k l
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at this
    rw [dotProduct_comm]
    exact this
  let W : Mat (Fin d × Fin m) := Matrix.of fun x p => (E p.2 a0 *ᵥ u p.1) x
  have hW : ∀ (M : Mat (Fin d × Fin m)) p q,
      (W.conjTranspose * M * W) p q = star (u p.1) ⬝ᵥ ((E a0 p.2 * M * E q.2 a0) *ᵥ u q.1) := by
    intro M p q
    rw [entry474873]
    have e1 : (fun x => W x p) = E p.2 a0 *ᵥ u p.1 := rfl
    have e2 : (fun x => W x q) = E q.2 a0 *ᵥ u q.1 := rfl
    rw [e1, e2, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hct, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hblock : ∀ (M : Mat (Fin d × Fin m)), (∀ a b, E a b * M = M * E a b) → ∀ p q,
      (W.conjTranspose * M * W) p q =
        if p.2 = q.2 then star (u p.1) ⬝ᵥ (M *ᵥ u q.1) else 0 := by
    intro M hM p q
    rw [hW, hM, Matrix.mul_assoc, hmul]
    split_ifs with h
    · rw [← Matrix.mulVec_mulVec, hfix]
    · simp
  have hWW : W.conjTranspose * W = 1 := by
    have := hblock 1 (fun a b => by simp)
    ext p q
    rw [← Matrix.mul_one W.conjTranspose, this p q]
    simp only [Matrix.one_mulVec, horth, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]
  refine ⟨W.conjTranspose, ?_, ?_, fun i => Matrix.of fun k l =>
    (W.conjTranspose * A i * W) (k, a0) (l, a0), ?_, ?_⟩
  · rw [conjTranspose_conjTranspose, hWW]
  · rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hWW
  · intro i
    ext k l
    have hh : (W.conjTranspose * A i * W).conjTranspose = W.conjTranspose * A i * W := by
      simp [Matrix.conjTranspose_mul, hA, Matrix.mul_assoc]
    simp only [conjTranspose_apply, of_apply]
    conv_rhs => rw [← hh]
    rfl
  · intro i
    rw [conjTranspose_conjTranspose]
    ext ⟨k, a⟩ ⟨l, b⟩
    show (W.conjTranspose * A i * W) (k, a) (l, b) =
      (W.conjTranspose * A i * W) (k, a0) (l, a0) * (1 : Mat (Fin m)) a b
    rw [Matrix.one_apply, hblock (A i) (fun a b => hcomm i a b),
      hblock (A i) (fun a b => hcomm i a b)]
    by_cases h2 : a = b <;> simp [h2]

theorem OMA.solution : type_of% @OMA.S_mo_474873.main := by
  intro d m N A _ hm hA
  exact ⟨fwd474873 A, rev474873 A hm hA⟩
