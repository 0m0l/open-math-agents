import OMAStatements.S_mo_297958

-- Problem: Is the quotient of two linear group schemes linear?
-- Upstream: formal-conjectures statements/mo-297958.lean:0 (declaration OMA.S_mo_297958.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Opposite

universe u

private abbrev R_base : Type u := ULift.{u, 0} (ZMod 3)
private abbrev M_grp : Type := Multiplicative (ℕ →₀ ℤ)
private abbrev A_alg : Type u := MonoidAlgebra R_base.{u} M_grp

private noncomputable def pt_char (k : ℕ) : M_grp →* R_base.{u} where
  toFun x := ((-1 : R_base.{u}ˣ) ^ (Multiplicative.toAdd x k) : R_base.{u}ˣ)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply, zpow_add, Units.val_mul]

private noncomputable def pt_alg (k : ℕ) : A_alg.{u} →ₐ[R_base.{u}] R_base.{u} :=
  MonoidAlgebra.lift R_base.{u} R_base.{u} M_grp (pt_char k)

private lemma pt_alg_injective : Function.Injective (pt_alg.{u}) := by
  intro k₁ k₂ h
  by_contra hne
  have hev := congrArg
    (fun f : A_alg.{u} →ₐ[R_base.{u}] R_base.{u} =>
      f (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single k₁ 1)) 1)) h
  have h1 : pt_alg.{u} k₁ (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single k₁ 1)) 1) = -1 := by
    simp [pt_alg, pt_char]
  have h2 : pt_alg.{u} k₂ (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single k₁ 1)) 1) = 1 := by
    simp [pt_alg, pt_char, Finsupp.single_eq_of_ne (Ne.symm hne)]
  rw [h1, h2] at hev
  have hneq : (-1 : ZMod 3) ≠ 1 := by decide
  exact hneq (congrArg ULift.down hev)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297958.main) := by
  intro hmain
  let S : Scheme := Spec (CommRingCat.of R_base)
  let G_grp : Grp (Over S) :=
    (hopfSpec (CommRingCat.of R_base)).obj (.op (.of R_base R_base))
  let Q_grp : Grp (Over S) :=
    (hopfSpec (CommRingCat.of R_base)).obj (.op (.of R_base A_alg))
  let π_grp : G_grp ⟶ Q_grp :=
    (hopfSpec (CommRingCat.of R_base)).map
      (CommHopfAlgCat.ofHom (Bialgebra.counitBialgHom R_base A_alg)).op
  let G : Over S := G_grp.X
  let Q : Over S := Q_grp.X
  let instG : GrpObj G := G_grp.grp
  let instQ : GrpObj Q := Q_grp.grp
  let π : G ⟶ Q := π_grp.hom.hom
  let instPi : IsMonHom π := inferInstance
  have hGext : ∀ {X : Over S} (f g : X ⟶ G), f = g := by
    intro X f g
    ext1
    have he : CommRingCat.ofHom (algebraMap R_base R_base) = 𝟙 (CommRingCat.of R_base) := by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id]
    have hGiso : IsIso G.hom := by
      change IsIso (Spec.map (CommRingCat.ofHom (algebraMap R_base R_base)))
      rw [he, Spec.map_id]
      exact IsIso.id _
    exact (@cancel_mono _ _ _ _ _ G.hom (@IsIso.mono_of_iso _ _ _ _ G.hom hGiso) _ _).mp
      (f.w.trans g.w.symm)
  have hclosed : IsClosedImmersion (Over.Hom.left (𝟙 G)) := by
    change IsClosedImmersion (𝟙 G.left)
    infer_instance
  have hcentral : OMA.S_mo_297958.IsCentral (𝟙 G) := by
    intro T t g h
    exact hGext _ _
  have hflat : Flat Q.hom := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap R_base A_alg)))
    rw [Flat.SpecMap_iff]
    exact RingHom.Flat.of_isField (Field.toIsField R_base) _
  have hker : OMA.S_mo_297958.IsKernel (𝟙 G) π := by
    refine ⟨?_, ?_⟩
    · have h1 : 𝟙 G = toUnit G ≫ η[G] := hGext _ _
      rw [h1, Category.assoc, IsMonHom.one_hom]
    · intro T t g _
      exact ⟨g, by simp, fun h _ => hGext h g⟩
  have hlinG : OMA.S_mo_297958.IsLinear G := by
    refine ⟨0, fun _ _ => 1, ?_, ?_⟩
    · intro T t f g
      rw [_root_.mul_one]
    · intro T t f g _
      exact hGext f g
  obtain ⟨n, ρ, _, hinj⟩ := hmain S G G Q (𝟙 G) π hclosed hcentral hflat hker hlinG
  let ptOver (k : ℕ) : OMA.S_mo_297958.overPoints Q (𝟙 S) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (pt_alg k).toRingHom)) (by
      change Spec.map (CommRingCat.ofHom (pt_alg k).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R_base A_alg)) = 𝟙 S
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hcomp : (pt_alg k).toRingHom.comp (algebraMap R_base A_alg) = RingHom.id R_base := by
        ext x
        simp
      rw [hcomp, CommRingCat.ofHom_id, Spec.map_id])
  have hpt_inj : Function.Injective (fun k => ρ (𝟙 S) (ptOver k)) := by
    intro k₁ k₂ heq
    have h1 := hinj (𝟙 S) (ptOver k₁) (ptOver k₂) heq
    have h2 : Spec.map (CommRingCat.ofHom (pt_alg k₁).toRingHom) =
        Spec.map (CommRingCat.ofHom (pt_alg k₂).toRingHom) :=
      congrArg CommaMorphism.left h1
    have h3 := Spec.map_injective h2
    have h4 : (pt_alg k₁).toRingHom = (pt_alg k₂).toRingHom :=
      congrArg CommRingCat.Hom.hom h3
    exact pt_alg_injective (AlgHom.coe_ringHom_injective h4)
  have hfinΓ : Finite (Scheme.Γ.obj (op S)) := by
    let iso := Scheme.ΓSpecIso (CommRingCat.of R_base)
    exact Finite.of_equiv R_base ⟨iso.inv.hom, iso.hom.hom,
      fun x => congrArg (fun f : CommRingCat.of R_base ⟶ CommRingCat.of R_base => f.hom x) iso.inv_hom_id,
      fun x => congrArg (fun f : Scheme.Γ.obj (op S) ⟶ Scheme.Γ.obj (op S) => f.hom x) iso.hom_inv_id⟩
  have hfinGL : Finite (Matrix.GeneralLinearGroup (Fin n) (Scheme.Γ.obj (op S))) :=
    @Finite.of_injective _ _ (@Matrix.instFinite _ _ _ _ _ hfinΓ)
      (fun g : Matrix.GeneralLinearGroup (Fin n) (Scheme.Γ.obj (op S)) =>
        (g : Matrix (Fin n) (Fin n) (Scheme.Γ.obj (op S))))
      (fun a b h => Units.ext h)
  exact @Infinite.false _ hfinGL (Infinite.of_injective _ hpt_inj)
