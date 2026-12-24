import OMAStatements.S_mo_136038

open AlgebraicGeometry CategoryTheory

namespace OMA.Mo136038

private abbrev K := RatFunc (ZMod 2)

-- adapted from `transcendental_parameter_not_power` in mo-120175.lean
private lemma parameter_not_square (x : K) : x ^ 2 ≠ RatFunc.X := by
  intro hx
  have hx0 : x ≠ 0 := by
    intro h
    exact RatFunc.X_ne_zero (by simpa [h] using hx.symm)
  have h := congrArg RatFunc.intDegree hx
  rw [pow_two, RatFunc.intDegree_mul hx0 hx0, RatFunc.intDegree_X] at h
  omega

private noncomputable def p : Polynomial K := Polynomial.X ^ 2 - Polynomial.C RatFunc.X

private lemma p_irreducible : Irreducible p :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two parameter_not_square

private instance : Fact (Irreducible p) := ⟨p_irreducible⟩

private abbrev L := AdjoinRoot p

private lemma finrank_L : Module.finrank K L = 2 := by
  rw [(AdjoinRoot.powerBasis p_irreducible.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  exact Polynomial.natDegree_X_pow_sub_C

private instance : CharP L 2 :=
  CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by simp)

private lemma algHom_eq_id (φ : L →ₐ[K] L) : φ = AlgHom.id K L := by
  have hsquare : AdjoinRoot.root p ^ 2 = algebraMap K L RatFunc.X :=
    root_X_pow_sub_C_pow 2 RatFunc.X
  apply AdjoinRoot.algHom_ext
  apply CharTwo.sq_injective
  change (φ (AdjoinRoot.root p)) ^ 2 = AdjoinRoot.root p ^ 2
  rw [← map_pow, hsquare, φ.commutes]

private noncomputable abbrev i : CommRingCat.of K ⟶ CommRingCat.of L :=
  CommRingCat.ofHom (algebraMap K L)

private lemma spec_endomorphism_eq_id (σ : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L))
    (hσ : σ ≫ Spec.map i = Spec.map i) : σ = 𝟙 _ := by
  have hcomp : i ≫ Spec.preimage σ = i := by
    apply Spec.map_injective
    simpa only [Spec.map_comp, Spec.map_preimage] using hσ
  let φ : L →ₐ[K] L :=
    { (Spec.preimage σ).hom with
      commutes' := fun r => by
        change (i ≫ Spec.preimage σ).hom r = i.hom r
        rw [hcomp] }
  have hφ : Spec.preimage σ = 𝟙 _ := by
    apply CommRingCat.hom_ext
    exact congrArg AlgHom.toRingHom (algHom_eq_id φ)
  rw [← Spec.map_preimage σ, hφ, Spec.map_id]

end OMA.Mo136038

open OMA.Mo136038 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136038.main) := by
  intro h
  let f := Spec.map i
  let _ : Module.Finite K L := (AdjoinRoot.powerBasis p_irreducible.ne_zero).finite
  let _ : IsFinite f := (IsFinite.SpecMap_iff i).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let _ : Flat f := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hrank : ∀ y, f.finrank y = 2 := by
    intro y
    calc
      f.finrank y = Module.rankAtStalk L y := Scheme.Hom.finrank_SpecMap_algebraMap K L y
      _ = 2 := by
        rw [Module.rankAtStalk_eq_finrank_of_free, finrank_L]
        rfl
  obtain ⟨σ, hσ, -, hne⟩ := h (Spec (CommRingCat.of L)) (Spec (CommRingCat.of K)) f hrank
  exact hne (by simp [spec_endomorphism_eq_id σ hσ])
