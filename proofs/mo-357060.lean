import OMAStatements.S_mo_357060

open AlgebraicGeometry CategoryTheory

lemma flat_kill_eps {k : Type} [Field k] {T : Type} [CommRing T] [Nontrivial T]
    (ψ : DualNumber k →+* T) (hψ : ψ.Flat) (h : ψ DualNumber.eps = 0) : False := by
  let _ := ψ.toAlgebra
  have : Module.Flat (DualNumber k) T := hψ
  obtain ⟨m, a, y, hx, hfa⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (R := DualNumber k) (M := T) (f := fun _ : Fin 1 => DualNumber.eps)
    (x := fun _ : Fin 1 => (1 : T))
    (by
      rw [Fin.sum_univ_one, Algebra.smul_def, mul_one]
      exact h)
  have ha : ∀ j, ψ (a 0 j) = 0 := by
    intro j
    have h0 : DualNumber.eps * a 0 j = 0 := by
      have := hfa j
      rwa [Fin.sum_univ_one] at this
    have hfst : TrivSqZeroExt.fst (a 0 j) = 0 := by
      have := congrArg TrivSqZeroExt.snd h0
      rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, zero_mul, zero_add] at this
      simpa using this
    have hdecomp : a 0 j = DualNumber.eps * TrivSqZeroExt.inl (TrivSqZeroExt.snd (a 0 j)) := by
      apply TrivSqZeroExt.ext
      · rw [hfst, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]
      · rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps]
        simp
    rw [hdecomp, map_mul, h, zero_mul]
  have h1 : (1 : T) = ∑ j, a 0 j • y j := hx 0
  have : (1 : T) = 0 := by
    rw [h1]
    apply Finset.sum_eq_zero
    intro j _
    rw [Algebra.smul_def]
    have : algebraMap (DualNumber k) T (a 0 j) = 0 := ha j
    rw [this, zero_mul]
  exact one_ne_zero this

lemma fstHom_comap_surj (k : Type) [Field k] :
    Function.Surjective (PrimeSpectrum.comap (TrivSqZeroExt.fstHom k k k).toRingHom) := by
  have hsurj : Function.Surjective (TrivSqZeroExt.fstHom k k k).toRingHom :=
    fun r => ⟨TrivSqZeroExt.inl r, by simp⟩
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _ hsurj,
    PrimeSpectrum.zeroLocus_eq_univ_iff]
  intro x hx
  have hx' : TrivSqZeroExt.fst x = 0 := hx
  rw [SetLike.mem_coe, mem_nilradical]
  refine ⟨2, ?_⟩
  apply TrivSqZeroExt.ext
  · simp [pow_two, hx']
  · simp [pow_two, hx']

theorem OMA.solution : type_of% @OMA.S_mo_357060.main := by
  intro k _
  let φ : CommRingCat.of (DualNumber k) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
  refine ⟨Spec.map φ, ⟨fstHom_comap_surj k⟩, ?_⟩
  intro ι X g hflat hcover
  obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstance
  obtain ⟨i, x, -⟩ := hcover ((Spec.map φ) y)
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (X := X i) (x := x)
    (U := ⊤) (TopologicalSpace.Opens.mem_top x)
  have hrh : (CommRingCat.Hom.hom (Scheme.Hom.appLE (g i ≫ Spec.map φ) ⊤ W (by simp))).Flat :=
    HasRingHomProperty.appLE @Flat (g i ≫ Spec.map φ) (hflat i)
      ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ (by simp)
  have hcomp := Scheme.Hom.comp_appLE (g i) (Spec.map φ) ⊤ W (by simp)
  rw [hcomp, CommRingCat.hom_comp] at hrh
  have hnt : Nontrivial ((X i).presheaf.obj (Opposite.op W)) :=
    RingHom.domain_nontrivial ((X i).presheaf.germ W x hxW).hom
  let e := (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).inv
  have hbij : Function.Bijective e.hom :=
    ConcreteCategory.bijective_of_isIso e
  have hflat2 := RingHom.Flat.comp (RingHom.Flat.of_bijective hbij) hrh
  have key : (Spec.map φ).appTop (e DualNumber.eps) = 0 := by
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    have h0 : φ DualNumber.eps = 0 := rfl
    rw [h0, map_zero]
  refine flat_kill_eps _ hflat2 ?_
  simp only [RingHom.comp_apply]
  have key' : (Scheme.Hom.app (Spec.map φ) ⊤).hom (e.hom DualNumber.eps) = 0 := key
  rw [key', map_zero]
