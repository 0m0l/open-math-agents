import OMAStatements.S_mo_122345

open OMA.S_mo_122345
open Polynomial Module
open scoped BigOperators

private theorem quotient_functional (F : Type*) [Field F] (I : Ideal F[X]) (hI : I ≠ ⊥) :
    ∃ l : (F[X] ⧸ I) →ₗ[F] F,
      ∀ x : F[X] ⧸ I, x ≠ 0 → ∃ y : F[X] ⧸ I, l (x * y) ≠ 0 := by
  obtain ⟨q, hq, rfl⟩ := Polynomial.exists_monic_span I hI
  let l : AdjoinRoot q →ₗ[F] F :=
    (Polynomial.lcoeff F (q.natDegree - 1)).comp (AdjoinRoot.modByMonicHom hq)
  refine ⟨l, ?_⟩
  change ∀ x : AdjoinRoot q, x ≠ 0 → ∃ y : AdjoinRoot q, l (x * y) ≠ 0
  intro x hx
  let r := AdjoinRoot.modByMonicHom hq x
  have hr : AdjoinRoot.mk q r = x := AdjoinRoot.mk_leftInverse hq x
  have hn : r ≠ 0 := by
    intro h
    apply hx
    rw [← hr, h, map_zero]
  have hd : r.degree < q.degree := by
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      dsimp [r]
      exact degree_modByMonic_lt _ hq
  have hlt : r.natDegree < q.natDegree := by
    simpa [degree_eq_natDegree hn, degree_eq_natDegree hq.ne_zero] using hd
  let k := q.natDegree - 1 - r.natDegree
  have hk : r.natDegree + k = q.natDegree - 1 := by dsimp [k]; omega
  have hprod : (r * X ^ k).degree < q.degree := by
    rw [degree_eq_natDegree (mul_ne_zero hn (pow_ne_zero _ X_ne_zero)),
      natDegree_mul hn (pow_ne_zero _ X_ne_zero), natDegree_X_pow, hk,
      degree_eq_natDegree hq.ne_zero]
    exact_mod_cast (show q.natDegree - 1 < q.natDegree by omega)
  refine ⟨AdjoinRoot.mk q (X ^ k), ?_⟩
  rw [← hr, ← map_mul]
  change ((r * X ^ k) %ₘ q).coeff (q.natDegree - 1) ≠ 0
  rw [(modByMonic_eq_self_iff hq).mpr hprod, ← hk, coeff_mul_X_pow]
  exact leadingCoeff_ne_zero.mpr hn

theorem OMA.solution : type_of% @OMA.S_mo_122345.main := by
  classical
  intro F _ n A
  let V := Fin n → F
  let b := Pi.basisFun F (Fin n)
  let f : Module.End F V := Matrix.toLin b b A
  obtain ⟨ι, hi, p, hp, k, ⟨e⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (Module.AEval.isTorsion_of_finiteDimensional F V f)
  let I : ι → Ideal F[X] := fun i => Ideal.span {p i ^ k i}
  let Q := ∀ i, F[X] ⧸ I i
  let g : Module.AEval F V f ≃ₗ[F[X]] Q :=
    e.trans (DirectSum.linearEquivFunOnFintype F[X] ι (fun i => F[X] ⧸ I i))
  let E : V ≃ₗ[F] Q :=
    (Module.AEval.of F V f).trans (g.restrictScalars F)
  have he (x : V) : E (f x) = (X : F[X]) • E x := by
    change g (Module.AEval.of F V f (f x)) = (X : F[X]) • g (Module.AEval.of F V f x)
    rw [← g.map_smul]
    exact congrArg g (Module.AEval.X_smul_of f x).symm
  have hI (i : ι) : I i ≠ ⊥ := by
    simpa [I] using pow_ne_zero (k i) (hp i).ne_zero
  choose l hl using fun i => quotient_functional F (I i) (hI i)
  let L : Q →ₗ[F] F := ∑ i, (l i).comp (LinearMap.proj i)
  have hL (x : Q) (hx : x ≠ 0) : ∃ y : Q, L (x * y) ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! hh
      exact hx (funext hh)
    obtain ⟨y, hy⟩ := hl i (x i) hi
    refine ⟨Pi.single i y, ?_⟩
    dsimp [L]
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · change l i (x i * (Pi.single i y : Q) i) ≠ 0
      simpa using hy
    · intro j hj hji
      change l j (x j * (Pi.single i y : Q) j) = 0
      simp [Pi.single_eq_of_ne hji]
    · simp
  let B : V →ₗ[F] Module.Dual F V :=
    LinearMap.mk₂ F (fun x y => L (E x * E y))
      (by intros; simp [add_mul]) (by intros; simp [smul_mul_assoc])
      (by intros; simp [mul_add]) (by intros; simp [mul_smul_comm])
  have hB : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro x hx
    by_contra hn
    obtain ⟨y, hy⟩ := hL (E x) (by simpa using hn)
    have hh := LinearMap.congr_fun hx (E.symm y)
    exact hy (by simpa [B] using hh)
  let D := B.linearEquivOfInjective hB (by simp : Module.finrank F V = Module.finrank F (Module.Dual F V))
  have hD : f.comp D.symm.toLinearMap =
      D.symm.toLinearMap.comp (Module.Dual.transpose f) := by
    apply LinearMap.ext
    intro x
    apply D.injective
    change B (f (D.symm x)) = D (D.symm (Module.Dual.transpose f x))
    rw [D.apply_symm_apply]
    apply LinearMap.ext
    intro y
    have hh := D.apply_symm_apply x
    change B (D.symm x) = x at hh
    change B (f (D.symm x)) y = x (f y)
    rw [← LinearMap.congr_fun hh (f y)]
    change L (E (f (D.symm x)) * E y) = L (E (D.symm x) * E (f y))
    rw [he, he, smul_mul_assoc, mul_smul_comm]
  let P := LinearMap.toMatrix b.dualBasis b D.symm.toLinearMap
  let T := LinearMap.toMatrix b b.dualBasis D.toLinearMap
  have hPT : P * T = 1 := by
    rw [← LinearMap.toMatrix_comp]
    simp [P, T]
  have hdet := Matrix.isUnit_det_of_right_inverse hPT
  have hAP : A * P = P * A.transpose := by
    have h := congrArg (LinearMap.toMatrix b.dualBasis b) hD
    rw [LinearMap.toMatrix_comp b.dualBasis b b,
      LinearMap.toMatrix_comp b.dualBasis b.dualBasis b] at h
    simpa only [f, LinearMap.toMatrix_toLin, LinearMap.toMatrix_transpose, P] using h
  refine ⟨P, hdet, ?_⟩
  calc
    A = A * P * P⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]
    _ = P * A.transpose * P⁻¹ := by rw [hAP]
