import OMAStatements.S_mo_102928

namespace OMA.S_mo_102928

private theorem eval_bijective (X : Type) [Finite X] :
    Function.Bijective (Pi.evalAlgHom ℂ (fun _ : X => ℂ)) := by
  classical
  constructor
  · intro x y h
    by_contra hxy
    let delta : X → ℂ := Pi.single x 1
    have h' := DFunLike.congr_fun h delta
    change delta x = delta y at h'
    simpa [delta, Pi.single_apply, hxy, Ne.symm hxy] using h'
  · intro f
    obtain ⟨x, rfl⟩ := f.eq_piEvalAlgHom
    exact ⟨x, rfl⟩

private noncomputable def scalarBlocks {I : Type} (d : I → ℕ) :
    (I → ℂ) →ₐ[ℂ] Blocks d :=
  AlgHom.pi fun i =>
    (Algebra.ofId ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ)).comp
      (Pi.evalAlgHom ℂ (fun _ : I => ℂ) i)

private theorem scalarBlocks_apply {I : Type} (d : I → ℕ) (f : I → ℂ) (i : I) :
    scalarBlocks d f i = Matrix.scalar _ (f i) := rfl

private noncomputable def centerCoordinates {M I : Type} [Monoid M]
    (d : I → ℕ) (hd : ∀ i, d i ≠ 0) (e : SemisimpleQuotient M ≃ₐ[ℂ] Blocks d) :
    (I → ℂ) ≃ₐ[ℂ] Center M := by
  classical
  let f := e.symm.toAlgHom.comp (scalarBlocks d)
  let g := f.codRestrict (Subalgebra.center ℂ (SemisimpleQuotient M)) (by
    intro x
    apply Subalgebra.mem_center_iff.mpr
    intro y
    apply e.injective
    simp only [map_mul]
    change e y * e (e.symm (scalarBlocks d x)) = e (e.symm (scalarBlocks d x)) * e y
    rw [e.apply_symm_apply]
    funext i
    change e y i * scalarBlocks d x i = scalarBlocks d x i * e y i
    rw [scalarBlocks_apply]
    exact (Matrix.scalar_commute (x i) (Commute.all _) (e y i)).symm.eq)
  refine AlgEquiv.ofBijective g ⟨?_, ?_⟩
  · intro x y h
    funext i
    have h' := congrArg (fun z : Center M => e (z : SemisimpleQuotient M) i) h
    change e (e.symm (scalarBlocks d x)) i = e (e.symm (scalarBlocks d y)) i at h'
    simp only [e.apply_symm_apply, scalarBlocks_apply] at h'
    let j : Fin (d i) := ⟨0, Nat.pos_of_ne_zero (hd i)⟩
    simpa using congrArg (fun A : Matrix (Fin (d i)) (Fin (d i)) ℂ => A j j) h'
  · intro z
    have hz : e (z : SemisimpleQuotient M) ∈ Subalgebra.center ℂ (Blocks d) := by
      apply Subalgebra.mem_center_iff.mpr
      intro a
      obtain ⟨y, rfl⟩ := e.surjective a
      simpa only [map_mul] using congrArg e (Subalgebra.mem_center_iff.mp z.property y)
    rw [Subalgebra.center_pi, Subalgebra.mem_pi] at hz
    have hs (i : I) : ∃ x : ℂ, Matrix.scalar (Fin (d i)) x = e (z : SemisimpleQuotient M) i := by
      have hi : e (z : SemisimpleQuotient M) i ∈ Set.center (Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
        hz i (Set.mem_univ i)
      rw [Matrix.center_eq_range] at hi
      exact hi
    choose x hx using hs
    refine ⟨x, Subtype.ext (e.injective ?_)⟩
    change e (e.symm (scalarBlocks d x)) = e (z : SemisimpleQuotient M)
    rw [e.apply_symm_apply]
    funext i
    exact (scalarBlocks_apply d x i).trans (hx i)

end OMA.S_mo_102928

open OMA.S_mo_102928 in
theorem OMA.solution : type_of% @OMA.S_mo_102928.main := by
  classical
  intro M _ _ r hr
  constructor
  · let := Fintype.ofFinite M
    let : IsArtinianRing (MonoidAlgebra ℂ M) := IsArtinianRing.of_finite ℂ _
    obtain ⟨n, d, hd, he⟩ :=
      IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (SemisimpleQuotient M)
    exact ⟨n, d, fun i => (hd i).out, he⟩
  intro I _ d hd e b hb
  let c := (centerCoordinates d hd e).symm
  have hscalar (z : Center M) (i : I) :
      e (z : SemisimpleQuotient M) i = Matrix.scalar _ (c z i) := by
    have h := (centerCoordinates d hd e).apply_symm_apply z
    have h' := congrArg (fun w : Center M => e (w : SemisimpleQuotient M) i) h
    change e (e.symm (scalarBlocks d (c z))) i = e (z : SemisimpleQuotient M) i at h'
    simpa only [e.apply_symm_apply, scalarBlocks_apply] using h'.symm
  have hdC (i : I) : (d i : ℂ) ≠ 0 := by exact_mod_cast hd i
  let scale : (I → ℂ) ≃ₗ[ℂ] (I → ℂ) :=
    LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℂ ℂ (d i : ℂ) (hdC i)
  let p := c.toLinearEquiv.trans (scale.trans b.dualBasis.equivFun.symm)
  have hpair (z : Center M) (i : I) :
      p z (b i) = Matrix.trace (e (z : SemisimpleQuotient M) i) := by
    change (b.dualBasis.equivFun.symm (scale (c z))) (b i) = _
    rw [← b.dualBasis_equivFun, LinearEquiv.apply_symm_apply, hscalar]
    simp [scale, LinearEquiv.piCongrRight_apply, Matrix.scalar, Matrix.trace, nsmul_eq_mul]
  have hnormalized (z : Center M) (i : I) : p z ((d i : ℂ)⁻¹ • b i) = c z i := by
    rw [map_smul, hpair, hscalar]
    simp [Matrix.scalar, Matrix.trace, nsmul_eq_mul, hdC i]
  have hc : Function.Bijective
      (fun i : I => (Pi.evalAlgHom ℂ (fun _ : I => ℂ) i).comp c.toAlgHom) := by
    constructor
    · intro i j h
      apply (eval_bijective I).injective
      ext f
      have h' := DFunLike.congr_fun h (c.symm f)
      simpa using h'
    · intro f
      obtain ⟨i, hi⟩ := (eval_bijective I).surjective (f.comp c.symm.toAlgHom)
      refine ⟨i, ?_⟩
      ext z
      have h' := DFunLike.congr_fun hi (c z)
      simpa using h'
  let ev := Pi.evalAlgHom ℂ (fun _ : Quotient r => ℂ)
  refine ⟨c, p, hscalar, hpair, hnormalized, ?_, hc, eval_bijective _, ?_, ?_⟩
  · intro z a ha
    apply b.ext
    intro i
    rw [hpair, ← ha]
    let q := Ideal.Quotient.mkₐ ℂ (Ring.jacobson (MonoidAlgebra ℂ M))
    let t : MonoidAlgebra ℂ M →ₗ[ℂ] ℂ :=
      (Matrix.traceLinearMap (Fin (d i)) ℂ ℂ).comp
        ((LinearMap.proj i).comp (e.toLinearMap.comp q.toLinearMap))
    change t a = _
    conv_lhs => rw [← a.sum_coeff_single]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro m _
    have hsingle : MonoidAlgebra.single m (a.coeff m) =
        a.coeff m • MonoidAlgebra.single m (1 : ℂ) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, map_smul]
    exact congrArg (fun x : ℂ => a.coeff m • x) (hb i m).symm
  · intro m z
    constructor
    · rintro rfl i
      rw [← hpair, LinearEquiv.apply_symm_apply, ← hb i m]
      rfl
    · intro ht
      apply p.injective
      rw [LinearEquiv.apply_symm_apply]
      apply b.ext
      intro i
      rw [hpair, ht i, ← hb i m]
      rfl
  · intro m n
    rw [← hr m n]
    constructor
    · intro h
      apply Quotient.exact
      exact (eval_bijective (Quotient r)).injective <|
        AlgHom.toLinearMap_injective (p.symm.injective h)
    · intro h
      have heq : Quotient.mk r m = Quotient.mk r n := Quotient.sound h
      rw [heq]
