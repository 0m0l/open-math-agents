import OMAStatements.S_mo_95980

universe u

abbrev MO95980Field := ULift.{u} (ZMod 2)
abbrev MO95980Poly := Polynomial MO95980Field.{u}
abbrev MO95980Perfect := PerfectClosure MO95980Poly.{u} 2

noncomputable def mo95980Of : MO95980Poly.{u} →+* MO95980Perfect.{u} :=
  PerfectClosure.of _ _

theorem mo95980Of_injective : Function.Injective mo95980Of.{u} := by
  intro a b h
  simp only [mo95980Of, PerfectClosure.of_apply] at h
  exact (PerfectClosure.eq_iff _ _ (0, a) (0, b)).mp h

theorem mo95980Pow (b : MO95980Perfect.{u}) :
    ∃ (n : ℕ) (a : MO95980Poly.{u}), b ^ (2 ^ n) = mo95980Of a := by
  obtain ⟨⟨n, a⟩, rfl⟩ := PerfectClosure.mk_surjective MO95980Poly 2 b
  exact ⟨n, a, by simpa only [iterate_frobenius, mo95980Of] using
    (PerfectClosure.iterate_frobenius_mk _ 2 n a)⟩

noncomputable def mo95980Ideal : Ideal MO95980Perfect.{u} :=
  Ideal.span {mo95980Of Polynomial.X}

abbrev MO95980Ring := MO95980Perfect.{u} ⧸ mo95980Ideal.{u}

theorem mo95980_squares : Function.Surjective (fun x : MO95980Ring.{u} => x ^ 2) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb⟩ := (PerfectRing.bijective_frobenius (R := MO95980Perfect.{u}) (p := 2)).2 a
  exact ⟨Ideal.Quotient.mk _ b, by
    change (Ideal.Quotient.mk _ b) ^ 2 = Ideal.Quotient.mk _ a
    rw [← map_pow, show b ^ 2 = a from hb]⟩

theorem mo95980_nilpotent : ∃ x : MO95980Ring.{u}, x ≠ 0 ∧ IsNilpotent x := by
  obtain ⟨r, hr⟩ := (PerfectRing.bijective_frobenius (R := MO95980Perfect.{u}) (p := 2)).2
    (mo95980Of Polynomial.X)
  change r ^ 2 = mo95980Of Polynomial.X at hr
  refine ⟨Ideal.Quotient.mk _ r, ?_, ⟨2, ?_⟩⟩
  · intro h
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hX : mo95980Of (Polynomial.X : MO95980Poly.{u}) =
        (mo95980Of Polynomial.X) ^ 2 * b ^ 2 := by
      calc
        _ = r ^ 2 := hr.symm
        _ = _ := by rw [hb, mul_pow]
    obtain ⟨n, a, ha⟩ := mo95980Pow b
    have hpow : (Polynomial.X : MO95980Poly.{u}) ^ (2 ^ n) =
        (Polynomial.X ^ (2 ^ n)) ^ 2 * a ^ 2 := by
      apply mo95980Of_injective
      simp only [map_pow, map_mul, ← ha]
      calc
        _ = ((mo95980Of Polynomial.X) ^ 2 * b ^ 2) ^ (2 ^ n) :=
          congrArg (fun x : MO95980Perfect.{u} => x ^ (2 ^ n)) hX
        _ = _ := by rw [mul_pow, pow_right_comm _ 2, pow_right_comm b 2]
    have hdiv : (Polynomial.X : MO95980Poly.{u}) ^ (2 ^ n * 2) ∣
        Polynomial.X ^ (2 ^ n) := ⟨a ^ 2, by rw [pow_mul]; exact hpow⟩
    have hc := (Polynomial.X_pow_dvd_iff.mp hdiv) (2 ^ n)
      (by have hp : 0 < (2 : ℕ) ^ n := by positivity
          omega)
    simp at hc
  · rw [← map_pow, hr, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)

theorem mo95980_nil_idem {R : Type u} [CommRing R]
    (hs : Function.Surjective (fun x : R => x ^ 2)) :
    IsIdempotentElem (nilradical R) := by
  change nilradical R * nilradical R = nilradical R
  apply le_antisymm Ideal.mul_le_left
  intro x hx
  obtain ⟨y, rfl⟩ := hs x
  obtain ⟨n, hn⟩ := mem_nilradical.mp hx
  have hy : y ∈ nilradical R := mem_nilradical.mpr ⟨2 * n, by rwa [pow_mul]⟩
  change y ^ 2 ∈ nilradical R * nilradical R
  rw [pow_two]
  exact Ideal.mul_mem_mul hy hy

theorem mo95980_quotient_etale {R : Type u} [CommRing R]
    (hs : Function.Surjective (fun x : R => x ^ 2)) :
    (Ideal.Quotient.mk (nilradical R)).FormallyEtale := by
  apply RingHom.formallyEtale_algebraMap.mpr
  rw [Algebra.FormallyEtale.iff_of_surjective Ideal.Quotient.mk_surjective]
  change IsIdempotentElem (RingHom.ker (Ideal.Quotient.mk (nilradical R)))
  rw [Ideal.mk_ker]
  exact mo95980_nil_idem hs

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_95980

theorem mo95980_formallyEtale_of_etale {R S : Type u} [CommRing R] [CommRing S]
    {φ : R →+* S} (h : φ.Etale) : φ.FormallyEtale := by
  letI := φ.toAlgebra
  have : Algebra.Etale R S := h
  change Algebra.FormallyEtale R S
  infer_instance

theorem mo95980_formallyEtale_iso {R S : CommRingCat.{u}} (φ : R ⟶ S) [IsIso φ] :
    φ.hom.FormallyEtale := by
  letI := φ.hom.toAlgebra
  change Algebra.FormallyEtale R S
  have h := ConcreteCategory.bijective_of_isIso φ
  rw [Algebra.FormallyEtale.iff_of_surjective h.surjective]
  have hker : RingHom.ker φ.hom = ⊥ := by
    ext x
    change (φ.hom x = 0) ↔ x ∈ (⊥ : Ideal R)
    rw [Ideal.mem_bot, ← map_zero φ.hom]
    exact h.injective.eq_iff
  change IsIdempotentElem (RingHom.ker φ.hom)
  rw [hker]
  change (⊥ : Ideal R) * ⊥ = ⊥
  exact le_antisymm Ideal.mul_le_left bot_le

theorem mo95980_affine_formallyEtale {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (hf : f.appTop.hom.FormallyEtale) : formallyEtale f := by
  apply (affineLocally_iff_forall_isAffineOpen RingHom.FormallyEtale f).mpr
  intro U hU V hV e
  let ρU : Γ(Y, ⊤) ⟶ Γ(Y, U) := Y.presheaf.map (homOfLE le_top).op
  let ρV : Γ(X, ⊤) ⟶ Γ(X, V) := X.presheaf.map (homOfLE le_top).op
  have hρU : ρU.hom.FormallyUnramified := by
    simpa [ρU, Scheme.Hom.appLE] using
      (FormallyUnramified.formallyUnramified_appLE (𝟙 Y) (isAffineOpen_top Y) hU
        (show U ≤ (𝟙 Y) ⁻¹ᵁ ⊤ by simp))
  have hρV : ρV.hom.FormallyEtale := mo95980_formallyEtale_of_etale (by
    simpa [ρV, Scheme.Hom.appLE] using
      (Etale.etale_appLE (𝟙 X) (isAffineOpen_top X) hV
        (show V ≤ (𝟙 X) ⁻¹ᵁ ⊤ by simp)))
  have hcomm : ρU ≫ f.appLE U V e = f.appTop ≫ ρV := by
    change _ = f.appLE ⊤ V (by simp)
    exact f.map_appLE _ _
  apply RingHom.FormallyEtale.of_comp hρU
  rw [← CommRingCat.hom_comp, hcomm, CommRingCat.hom_comp]
  exact hf.comp hρV

theorem mo95980_spec_formallyEtale {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (hφ : φ.hom.FormallyEtale) : formallyEtale (Spec.map φ) := by
  apply mo95980_affine_formallyEtale
  let iR := Scheme.ΓSpecIso R
  let iS := Scheme.ΓSpecIso S
  have h : (Spec.map φ).appTop = iR.hom ≫ φ ≫ iS.inv := by
    have hn := Scheme.ΓSpecIso_naturality φ
    calc
      _ = ((Spec.map φ).appTop ≫ iS.hom) ≫ iS.inv := by simp
      _ = _ := by rw [hn, Category.assoc]
  rw [h, CommRingCat.hom_comp, CommRingCat.hom_comp]
  exact (mo95980_formallyEtale_iso iR.hom).comp (hφ.comp (mo95980_formallyEtale_iso iS.inv))

theorem mo95980_id_formallyEtale (X : Scheme.{u}) : formallyEtale (𝟙 X) := by
  apply (affineLocally_iff_forall_isAffineOpen RingHom.FormallyEtale (𝟙 X)).mpr
  intro U hU V hV e
  exact mo95980_formallyEtale_of_etale (Etale.etale_appLE (𝟙 X) hU hV e)

theorem mo95980_universal_of_closed {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] [Surjective f] : universalHomeomorphism f := by
  intro X' Y' i₁ i₂ f' h
  have : IsClosedImmersion f' := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsClosedImmersion) h.flip inferInstance
  have : Surjective f' := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Surjective) h.flip inferInstance
  have he := (IsClosedImmersion.isClosedEmbedding f').isEmbedding
  exact ⟨f'.continuous, (he.isOpenEmbedding_of_surjective f'.surjective).isOpenMap,
    he.injective, f'.surjective⟩

theorem mo95980_formallyEtale_mono_obstruction {X₀ X : Scheme.{u}} (f : X₀ ⟶ X) [Mono f]
    (hf : formallyEtale f) (e : FormallyEtaleOver X ≌ FormallyEtaleOver X₀)
    (η : (e.functor ⋙ MorphismProperty.Over.forget formallyEtale ⊤ X₀) ≅
      (MorphismProperty.Over.forget formallyEtale ⊤ X ⋙ Over.pullback f)) :
    IsIso f := by
  let A : FormallyEtaleOver X := MorphismProperty.Over.mk ⊤ (𝟙 X) (mo95980_id_formallyEtale X)
  let B : FormallyEtaleOver X := MorphismProperty.Over.mk ⊤ f hf
  let F := MorphismProperty.Over.forget formallyEtale ⊤ X
  let G := e.functor ⋙ MorphismProperty.Over.forget formallyEtale ⊤ X₀
  have : IsIso ((Over.pullback f).obj (F.obj A)).hom := by
    change IsIso (pullback.snd (𝟙 X) f)
    exact (IsPullback.of_hasPullback (𝟙 X) f).isIso_snd_of_isIso
  have : IsIso ((Over.pullback f).obj (F.obj B)).hom := by
    change IsIso (pullback.snd f f)
    exact (IsPullback.of_hasPullback f f).isIso_snd_iso_of_mono
  let iA : (Over.pullback f).obj (F.obj A) ≅ Over.mk (𝟙 X₀) :=
    Over.isoMk (asIso ((Over.pullback f).obj (F.obj A)).hom) (by simp)
  let iB : (Over.pullback f).obj (F.obj B) ≅ Over.mk (𝟙 X₀) :=
    Over.isoMk (asIso ((Over.pullback f).obj (F.obj B)).hom) (by simp)
  let i : G.obj B ≅ G.obj A := η.app B ≪≫ iB ≪≫ iA.symm ≪≫ (η.app A).symm
  let j : X₀ ≅ X := (F ⋙ Over.forget X).mapIso (G.preimageIso i)
  have hw := Over.w (F.map (G.preimageIso i).hom)
  change j.hom ≫ 𝟙 X = f at hw
  rw [Category.comp_id] at hw
  exact hw ▸ j.isIso_hom

theorem mo95980_reduction_obstruction {R : Type u} [CommRing R]
    (hs : Function.Surjective (fun x : R => x ^ 2))
    (h : ∃ x : R, x ≠ 0 ∧ IsNilpotent x) :
    ∃ (X₀ X : Scheme.{u}) (f : X₀ ⟶ X), universalHomeomorphism f ∧ formallyEtale f ∧
      Mono f ∧ ¬ IsIso f := by
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R))
  let f := Spec.map φ
  have : IsClosedImmersion f :=
    IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of R) (nilradical R)
  have hsurj : Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.mk (nilradical R))) := by
    have hd := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
      (Ideal.Quotient.mk (nilradical R))).mpr (by rw [Ideal.mk_ker])
    have hc := PrimeSpectrum.isClosed_range_comap_of_surjective _ (Ideal.Quotient.mk (nilradical R))
      Ideal.Quotient.mk_surjective
    exact Set.range_eq_univ.mp (hc.closure_eq.symm.trans hd.closure_eq)
  have : Surjective f := ⟨hsurj⟩
  refine ⟨_, _, f, mo95980_universal_of_closed f,
    mo95980_spec_formallyEtale φ (mo95980_quotient_etale hs), inferInstance, ?_⟩
  intro hi
  haveI : IsIso (Scheme.Spec.map φ.op) := hi
  haveI : IsIso φ.op := isIso_of_reflects_iso _ Scheme.Spec
  haveI : IsIso φ := inferInstanceAs (IsIso φ.op.unop)
  obtain ⟨x, hx, hn⟩ := h
  have hφx : φ.hom x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr hn)
  exact hx ((ConcreteCategory.bijective_of_isIso φ).injective (hφx.trans (map_zero φ.hom).symm))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95980.main) := by
  intro h
  obtain ⟨X₀, X, f, hu, he, hm, hn⟩ :=
    mo95980_reduction_obstruction mo95980_squares mo95980_nilpotent
  let _ := hm
  obtain ⟨e, ⟨η⟩⟩ := h X₀ X f (Or.inr hu)
  exact hn (mo95980_formallyEtale_mono_obstruction f he e η)
