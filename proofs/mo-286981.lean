import OMAStatements.S_mo_286981
import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Nullstellensatz

open AlgebraicGeometry CategoryTheory TensorProduct OMA.S_mo_286981

section

private noncomputable def gl1GenA : glRing 1 :=
  Ideal.Quotient.mk (glIdeal 1) (MvPolynomial.X (false, 0, 0))

private noncomputable def gl1GenB : glRing 1 :=
  Ideal.Quotient.mk (glIdeal 1) (MvPolynomial.X (true, 0, 0))

private lemma gl1GenA_mul_gl1GenB : gl1GenA * gl1GenB = 1 := by
  have hmem : (glMatA 1 * glMatB 1 - 1) 0 0 ∈ glIdeal 1 :=
    Ideal.subset_span (Or.inl ⟨(0, 0), rfl⟩)
  have hq : Ideal.Quotient.mk (glIdeal 1) ((glMatA 1 * glMatB 1 - 1) 0 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
    glMatA, glMatB, map_sub, map_mul, map_one] at hq
  exact sub_eq_zero.mp hq

private lemma gl1GenB_mul_gl1GenA : gl1GenB * gl1GenA = 1 := by
  rw [mul_comm, gl1GenA_mul_gl1GenB]

private noncomputable def gl1Unit : (glRing 1)ˣ where
  val := gl1GenA
  inv := gl1GenB
  val_inv := gl1GenA_mul_gl1GenB
  inv_val := gl1GenB_mul_gl1GenA

/-- Universal property of `glRing 1` as a `ℂ`-algebra: `ℂ`-algebra homs `glRing 1 →ₐ[ℂ] R`
correspond bijectively to units `Rˣ`. -/
private noncomputable def gl1AlgHomEquiv (R : Type) [CommRing R] [Algebra ℂ R] :
    (glRing 1 →ₐ[ℂ] R) ≃ Rˣ where
  toFun φ := Units.map φ.toRingHom.toMonoidHom gl1Unit
  invFun u :=
    Ideal.Quotient.liftₐ (glIdeal 1)
      (MvPolynomial.aeval (fun v : Bool × Fin 1 × Fin 1 =>
        if v.1 then (↑u⁻¹ : R) else (u : R)))
      (by
        intro p hp
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
        · rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
          · rw [Fin.eq_zero i, Fin.eq_zero j]
            simp [Matrix.mul_apply, glMatA, glMatB]
          · rw [Fin.eq_zero i, Fin.eq_zero j]
            simp [Matrix.mul_apply, glMatA, glMatB]
        · simp
        · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
        · intro a x _ hx; simp only [smul_eq_mul, map_mul, hx, mul_zero])
  left_inv φ := by
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq]
      exact (AlgHom.commutes _ c).trans (φ.commutes c).symm
    | add p q hp hq =>
      simp only [map_add] at *
      rw [hp, hq]
    | mul_X p v hp =>
      rcases v with ⟨b, i, j⟩
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [map_mul]
      rw [hp]
      cases b <;> (congr 1; exact MvPolynomial.aeval_X _ _)
  right_inv u := by
    ext
    change MvPolynomial.aeval _ (MvPolynomial.X (false, 0, 0)) = (u : R)
    simp

/-- `glRing 1` is isomorphic as a `ℂ`-algebra to `LaurentPolynomial ℂ`. -/
private noncomputable def laurentTUnit : (LaurentPolynomial ℂ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private lemma laurentTUnit_zpow (n : ℤ) :
    ((laurentTUnit ^ n : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) =
      LaurentPolynomial.T n := by
  induction n with
  | zero => exact LaurentPolynomial.T_zero.symm
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih]
    exact (LaurentPolynomial.T_add (k : ℤ) 1).symm
  | pred k ih =>
    have hsub : -(↑k : ℤ) - 1 = -(↑k : ℤ) + (-1) := rfl
    rw [hsub, zpow_add, zpow_neg_one, Units.val_mul, ih]
    exact (LaurentPolynomial.T_add (-(↑k : ℤ)) (-1)).symm

private noncomputable def gl1UnitMonoidHom : Multiplicative ℤ →* glRing 1 where
  toFun m := ((gl1Unit ^ Multiplicative.toAdd m : (glRing 1)ˣ) : glRing 1)
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, zpow_add, Units.val_mul]

/-- `glRing 1` is isomorphic as a `ℂ`-algebra to `LaurentPolynomial ℂ`. -/
private noncomputable def gl1LaurentEquiv : glRing 1 ≃ₐ[ℂ] LaurentPolynomial ℂ :=
  let toL : glRing 1 →ₐ[ℂ] LaurentPolynomial ℂ :=
    (gl1AlgHomEquiv (LaurentPolynomial ℂ)).symm laurentTUnit
  let fromL : LaurentPolynomial ℂ →ₐ[ℂ] glRing 1 :=
    AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ (glRing 1)) gl1UnitMonoidHom
      (fun _ _ => Commute.all _ _)
  have hfromT : ∀ m : ℤ, fromL (LaurentPolynomial.T m) =
      ((gl1Unit ^ m : (glRing 1)ˣ) : glRing 1) := fun m => by
    change AddMonoidAlgebra.liftNCRingHom (algebraMap ℂ (glRing 1)) gl1UnitMonoidHom
      (fun _ _ => Commute.all _ _) (AddMonoidAlgebra.single m (1 : ℂ)) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
    rfl
  have htoU : Units.map toL.toRingHom.toMonoidHom gl1Unit = laurentTUnit :=
    (gl1AlgHomEquiv (LaurentPolynomial ℂ)).apply_symm_apply laurentTUnit
  AlgEquiv.ofAlgHom toL fromL
    (AlgHom.ext fun p => by
      induction p using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [map_add] at *; rw [hp, hq]
      | C_mul_T m c =>
        change toL (fromL (LaurentPolynomial.C c * LaurentPolynomial.T m)) =
          LaurentPolynomial.C c * LaurentPolynomial.T m
        rw [map_mul, hfromT, show fromL (LaurentPolynomial.C c) = algebraMap ℂ (glRing 1) c from
          fromL.commutes c, map_mul, toL.commutes c]
        congr 1
        have hmz : toL ((gl1Unit ^ m : (glRing 1)ˣ) : glRing 1) =
            ((laurentTUnit ^ m : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) :=
          congrArg Units.val ((map_zpow (Units.map toL.toRingHom.toMonoidHom) gl1Unit m).trans
            (congrArg (· ^ m) htoU))
        exact hmz.trans (laurentTUnit_zpow m))
    ((gl1AlgHomEquiv (glRing 1)).injective (Units.ext (by
      change fromL (toL gl1GenA) = gl1GenA
      rw [show toL gl1GenA = LaurentPolynomial.T 1 from congrArg Units.val htoU, hfromT 1,
        zpow_one]
      rfl)))

private lemma gl1Ring_isDomain : IsDomain (glRing 1) :=
  gl1LaurentEquiv.toMulEquiv.isDomain (LaurentPolynomial ℂ)

private lemma gl1Ring_two_ne_zero : (2 : glRing 1) ≠ 0 := by
  intro h
  have h1 : algebraMap ℂ (LaurentPolynomial ℂ) 2 = 0 := by
    rw [← gl1LaurentEquiv.commutes (2 : ℂ), map_ofNat, h, map_zero]
  have h2 : (2 : ℂ) = 0 := by
    have hC : LaurentPolynomial.C (2 : ℂ) = 0 := h1
    exact AddMonoidAlgebra.single_eq_zero.mp hC
  exact two_ne_zero h2

private lemma gl1Scheme_connected : ConnectedSpace (glScheme 1).left := by
  let _ : IsDomain (glRing 1) := gl1Ring_isDomain
  change ConnectedSpace (PrimeSpectrum (glRing 1))
  infer_instance

/-- Functor of points of `glScheme 1`: `ℂ`-scheme morphisms `T ⟶ glScheme 1` correspond bijectively
and naturally to units `Γ(T.left, ⊤)ˣ`. -/
private lemma toSpecΓ_Spec_appTop {X : Scheme.{0}} {R : CommRingCat.{0}} (f : X ⟶ Spec R) :
    X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop) = f := by
  have hid : (Spec R).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso R).inv = 𝟙 (Spec R) :=
    ΓSpec.adjunction.right_triangle_components (Opposite.op R)
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, hid, Category.comp_id]

private lemma ΓSpecIso_inv_comp_toSpecΓ_Spec {X : Scheme.{0}} {R : CommRingCat.{0}}
    (φ : R ⟶ Γ(X, ⊤)) :
    (Scheme.ΓSpecIso R).inv ≫ (X.toSpecΓ ≫ Spec.map φ).appTop = φ := by
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality φ,
    Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]

private noncomputable def gmPtsEquiv (T : ComplexScheme) :
    (T ⟶ glScheme 1) ≃ Γ(T.left, ⊤)ˣ where
  toFun h :=
    letI : Algebra ℂ Γ(T.left, ⊤) :=
      (T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra
    gl1AlgHomEquiv Γ(T.left, ⊤)
      { toRingHom := h.left.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (glRing 1))).inv.hom
        commutes' := fun c => by
          have hw := congrArg (fun m => m.appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) (Over.w h)
          dsimp [glScheme] at hw
          have hsp : (Spec.map (CommRingCat.ofHom (algebraMap ℂ (glRing 1)))).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) =
              (Scheme.ΓSpecIso (CommRingCat.of (glRing 1))).inv.hom (algebraMap ℂ (glRing 1) c) :=
            congrArg (fun f : CommRingCat.of ℂ ⟶ Γ(Spec (CommRingCat.of (glRing 1)), ⊤) => f.hom c)
              (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ (glRing 1)))).symm
          change h.left.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (glRing 1))).inv.hom
            (algebraMap ℂ (glRing 1) c)) =
            T.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)
          rw [← hsp]
          exact hw }
  invFun u :=
    letI : Algebra ℂ Γ(T.left, ⊤) :=
      (T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra
    let φ : glRing 1 →ₐ[ℂ] Γ(T.left, ⊤) := (gl1AlgHomEquiv Γ(T.left, ⊤)).symm u
    Over.homMk
      (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
      (by
        dsimp [glScheme]
        rw [Category.assoc, ← Spec.map_comp]
        have hcomm : CommRingCat.ofHom (algebraMap ℂ (glRing 1)) ≫
            CommRingCat.ofHom φ.toRingHom =
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ T.hom.appTop := by
          ext c
          exact φ.commutes c
        change T.left.toSpecΓ ≫ Spec.map
          (CommRingCat.ofHom (algebraMap ℂ (glRing 1)) ≫ CommRingCat.ofHom φ.toRingHom) = T.hom
        rw [hcomm]; exact toSpecΓ_Spec_appTop T.hom)
  left_inv h := by
    let _ : Algebra ℂ Γ(T.left, ⊤) :=
      (T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra
    ext1
    change T.left.toSpecΓ ≫ Spec.map _ = h.left
    have hφ : ∀ (ψ : glRing 1 →ₐ[ℂ] Γ(T.left, ⊤)),
        ψ.toRingHom = h.left.appTop.hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of (glRing 1))).inv.hom →
        CommRingCat.ofHom ((gl1AlgHomEquiv Γ(T.left, ⊤)).symm
          (gl1AlgHomEquiv Γ(T.left, ⊤) ψ)).toRingHom =
        (Scheme.ΓSpecIso (CommRingCat.of (glRing 1))).inv ≫ h.left.appTop := by
      intro ψ hψ; rw [Equiv.symm_apply_apply]; apply CommRingCat.hom_ext; exact hψ
    rw [hφ _ rfl]; exact toSpecΓ_Spec_appTop (R := CommRingCat.of (glRing 1)) h.left
  right_inv u := by
    let _ : Algebra ℂ Γ(T.left, ⊤) :=
      (T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra
    let φ : glRing 1 →ₐ[ℂ] Γ(T.left, ⊤) := (gl1AlgHomEquiv Γ(T.left, ⊤)).symm u
    ext
    change (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (glRing 1))).inv.hom gl1GenA) = (u : Γ(T.left, ⊤))
    have hnat := ΓSpecIso_inv_comp_toSpecΓ_Spec (X := T.left)
      (R := CommRingCat.of (glRing 1)) (CommRingCat.ofHom φ.toRingHom)
    exact (congrArg (fun f => f.hom gl1GenA) hnat).trans
      (congrArg Units.val ((gl1AlgHomEquiv Γ(T.left, ⊤)).apply_symm_apply u))

private lemma gmPtsEquiv_val {T : ComplexScheme} (h : T ⟶ glScheme 1) :
    ((gmPtsEquiv T h : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤)) = glMatrix h 0 0 := by
  simp [gmPtsEquiv, gl1AlgHomEquiv, gl1Unit, gl1GenA, glMatrix]; rfl

private lemma gmPtsEquiv_comp {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂) (g : T₂ ⟶ glScheme 1) :
    gmPtsEquiv T₁ (f ≫ g) = Units.map f.left.appTop.hom.toMonoidHom (gmPtsEquiv T₂ g) := by
  ext
  simp [gmPtsEquiv, gl1AlgHomEquiv, gl1Unit, gl1GenA, Over.comp_left]; rfl

/-! ### Section 2: Etale sheaf property of global sections via fpqc subcanonicality -/

private lemma isSheafFor_yoneda_of_etale {T : Scheme.{0}} {ι : Type}
    (U : ι → Scheme.{0}) (u : ∀ i, U i ⟶ T)
    (hEt : ∀ i, Etale (u i)) (hSurj : ∀ t : T, ∃ i s, (u i).base s = t)
    (Z : Scheme.{0}) :
    Presieve.IsSheafFor (yoneda.obj Z) (Presieve.ofArrows U u) := by
  have hmem : Presieve.ofArrows U u ∈ Scheme.fpqcPrecoverage.coverings T := by
    refine ⟨?_, ?_⟩
    · let E : PreZeroHypercover.{1} T :=
        { I₀ := ULift.{1} ι, X := fun i => U i.down, f := fun i => u i.down }
      have hqc : Scheme.qcCoverFamily.property E := ⟨fun {V} hV => by
        have hpt : ∀ t : V, ∃ (i : ι) (W : (U i).Opens),
            IsAffineOpen W ∧ (W : Set (U i)) ⊆ (u i).base ⁻¹' (V : Set T) ∧
              t.1 ∈ (u i).base '' (W : Set (U i)) := fun t => by
          obtain ⟨i, x, hx⟩ := hSurj t.1
          obtain ⟨W, hW, hxW, hWle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
            (U i).isBasis_affineOpens
              (show x ∈ (u i) ⁻¹ᵁ V by change (u i).base x ∈ V; rw [hx]; exact t.2)
          exact ⟨i, W, hW, hWle, ⟨x, hxW, hx⟩⟩
        let ci : V → ι := fun t => (hpt t).choose
        let cW : ∀ t : V, (U (ci t)).Opens := fun t => (hpt t).choose_spec.choose
        have hcC : ∀ t : V, IsCompact (cW t : Set (U (ci t))) :=
          fun t => (hpt t).choose_spec.choose_spec.1.isCompact
        have hcSub : ∀ t : V, (cW t : Set (U (ci t))) ⊆ (u (ci t)).base ⁻¹' (V : Set T) :=
          fun t => (hpt t).choose_spec.choose_spec.2.1
        have hcM : ∀ t : V, t.1 ∈ (u (ci t)).base '' (cW t : Set (U (ci t))) :=
          fun t => (hpt t).choose_spec.choose_spec.2.2
        have hcO : ∀ t : V, IsOpen ((u (ci t)).base '' (cW t : Set (U (ci t)))) := fun t =>
          let _ := hEt (ci t); (u (ci t)).isOpenMap _ (cW t).isOpen
        obtain ⟨F, hF⟩ := hV.isCompact.elim_finite_subcover
          (fun t : V => (u (ci t)).base '' (cW t : Set (U (ci t)))) hcO
          (fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hcM ⟨t, ht⟩⟩)
        let sL : Set (ULift.{1} ι) := ULift.up '' ((F : Set ↥V).image ci)
        let piece : ∀ (i : ι) (t : V), ci t = i → Set (U i) :=
          fun _ t h => h ▸ (cW t : Set (U (ci t)))
        have hpO : ∀ (i : ι) (t : V) (h : ci t = i), IsOpen (piece i t h) := by
          rintro _ t rfl; exact (cW t).isOpen
        have hpC : ∀ (i : ι) (t : V) (h : ci t = i), IsCompact (piece i t h) := by
          rintro _ t rfl; exact hcC t
        have hpS : ∀ (i : ι) (t : V) (h : ci t = i),
            piece i t h ⊆ (u i).base ⁻¹' (V : Set T) := by
          rintro _ t rfl; exact hcSub t
        let Wo : ∀ j ∈ sL, TopologicalSpace.Opens (U j.down) := fun j _ =>
          ⟨⋃ (t ∈ (F : Set ↥V)) (h : ci t = j.down), piece j.down t h,
            isOpen_biUnion fun t _ => isOpen_iUnion fun h => hpO j.down t h⟩
        refine ⟨sL, (F.finite_toSet.image ci).image ULift.up, Wo, ?_, ?_⟩
        · intro j _
          refine F.finite_toSet.isCompact_biUnion fun t _ => ?_
          by_cases h : ci t = j.down
          · simpa [h] using hpC j.down t h
          · simp [h]
        · apply Set.Subset.antisymm
          · rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨hj, rfl⟩, x, hx, rfl⟩
            change x ∈ ⋃ (t ∈ (F : Set ↥V)) (h : ci t = j.down), piece j.down t h at hx
            simp only [Set.mem_iUnion] at hx
            obtain ⟨t, _, h, hxp⟩ := hx
            exact hpS j.down t h hxp
          · intro t ht
            have h1 := hF ht
            simp only [Set.mem_iUnion] at h1
            obtain ⟨t₀, ht₀, x, hx, rfl⟩ := h1
            exact Set.mem_iUnion₂.mpr ⟨ULift.up (ci t₀), ⟨ci t₀, ⟨t₀, ht₀, rfl⟩, rfl⟩,
              x, Set.mem_iUnion₂.mpr ⟨t₀, ht₀, Set.mem_iUnion.mpr ⟨rfl, hx⟩⟩, rfl⟩⟩
      have heq : E.presieve₀ = Presieve.ofArrows U u := by
        funext Y g
        exact propext ⟨by rintro ⟨⟨i⟩⟩; exact Presieve.ofArrows.mk i,
          by rintro ⟨i⟩; exact Presieve.ofArrows.mk (ULift.up i)⟩
      exact heq ▸ PreZeroHypercoverFamily.presieve.mk E hqc
    · refine ⟨?_, ?_⟩
      · intro t
        obtain ⟨i, x, hx⟩ := hSurj t
        exact ⟨Scheme.forget.obj (U i), Scheme.forget.map (u i),
          Presieve.map.of (Presieve.ofArrows.mk i), x, hx⟩
      · rintro _ _ ⟨i⟩
        let _ := hEt i
        infer_instance
  have hS : Sieve.generate (Presieve.ofArrows U u) ∈ Scheme.fpqcTopology T :=
    Precoverage.generate_mem_toGrothendieck hmem
  have hSh : Presieve.IsSheaf Scheme.fpqcTopology (yoneda.obj Z) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Z)
  exact (Presieve.isSheafFor_iff_generate _).mpr (hSh (Sieve.generate (Presieve.ofArrows U u)) hS)

private noncomputable def affineLineZ : Scheme.{0} :=
  Spec (CommRingCat.of (Polynomial ℤ))

private noncomputable def globalSecEquivHom (W : Scheme.{0}) :
    Γ(W, ⊤) ≃ (W ⟶ affineLineZ) where
  toFun s :=
    W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℤ) s).toRingHom)
  invFun f :=
    f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ))).inv.hom Polynomial.X)
  left_inv s := by
    have hnat := ΓSpecIso_inv_comp_toSpecΓ_Spec (X := W)
      (R := CommRingCat.of (Polynomial ℤ))
      (CommRingCat.ofHom (Polynomial.aeval (R := ℤ) s).toRingHom)
    exact (congrArg (fun g => g.hom Polynomial.X) hnat).trans (Polynomial.aeval_X s)
  right_inv f := by
    have hφ : CommRingCat.ofHom (Polynomial.aeval (R := ℤ)
        (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ))).inv.hom
          Polynomial.X))).toRingHom =
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ))).inv ≫ f.appTop := by
      ext1
      apply Polynomial.ringHom_ext'
      · exact Subsingleton.elim _ _
      · exact Polynomial.aeval_X _
    dsimp only
    rw [hφ]; exact toSpecΓ_Spec_appTop (R := CommRingCat.of (Polynomial ℤ)) f

private lemma globalSec_sheaf_of_etale {T : Scheme.{0}} {ι : Type}
    (U : ι → Scheme.{0}) (u : ∀ i, U i ⟶ T)
    (hEt : ∀ i, Etale (u i)) (hSurj : ∀ t : T, ∃ i s, (u i).base s = t)
    (sec : ∀ i, Γ(U i, ⊤))
    (hcomp : ∀ (i j : ι) (W : Scheme.{0}) (p₁ : W ⟶ U i) (p₂ : W ⟶ U j),
      p₁ ≫ u i = p₂ ≫ u j → p₁.appTop.hom (sec i) = p₂.appTop.hom (sec j)) :
    ∃! s : Γ(T, ⊤), ∀ i, (u i).appTop.hom s = sec i := by
  have hnat : ∀ {A B : Scheme.{0}} (g : A ⟶ B) (r : Γ(B, ⊤)),
      g ≫ globalSecEquivHom B r = globalSecEquivHom A (g.appTop.hom r) := by
    intro A B g r
    apply (globalSecEquivHom A).symm.injective
    simp only [Equiv.symm_apply_apply]
    change g.appTop.hom ((globalSecEquivHom B).symm (globalSecEquivHom B r)) = g.appTop.hom r
    rw [Equiv.symm_apply_apply]
  have hsf := isSheafFor_yoneda_of_etale U u hEt hSurj affineLineZ
  have hex_i : ∀ {Y : Scheme.{0}} (f : Y ⟶ T), Presieve.ofArrows U u f →
      ∃ (i : ι) (e : Y = U i), eqToHom e ≫ u i = f := by
    rintro _ _ ⟨i⟩
    exact ⟨i, rfl, Category.id_comp (u i)⟩
  let x : Presieve.FamilyOfElements (yoneda.obj affineLineZ) (Presieve.ofArrows U u) :=
    fun _ f hf =>
      eqToHom (hex_i f hf).choose_spec.choose ≫ globalSecEquivHom _ (sec (hex_i f hf).choose)
  have hx : ∀ i, x (u i) (Presieve.ofArrows.mk i) = globalSecEquivHom (U i) (sec i) := by
    intro i
    dsimp [x]
    set j := (hex_i (u i) (Presieve.ofArrows.mk i)).choose
    set e := (hex_i (u i) (Presieve.ofArrows.mk i)).choose_spec.choose
    have he : eqToHom e ≫ u j = u i :=
      (hex_i (u i) (Presieve.ofArrows.mk i)).choose_spec.choose_spec
    rw [hnat, hcomp j i (U i) (eqToHom e) (𝟙 (U i)) (by simpa using he)]
    simp
  have hxc : x.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ heq
    rcases hf₁ with ⟨i⟩
    rcases hf₂ with ⟨j⟩
    rw [hx i, hx j]
    change g₁ ≫ globalSecEquivHom (U i) (sec i) = g₂ ≫ globalSecEquivHom (U j) (sec j)
    rw [hnat, hnat, hcomp i j Z g₁ g₂ heq]
  obtain ⟨f₀, hf₀, huniq⟩ := hsf x hxc
  refine ⟨(globalSecEquivHom T).symm f₀, fun i => ?_, fun s' hs' => ?_⟩
  · apply (globalSecEquivHom (U i)).injective
    rw [← hnat, Equiv.apply_symm_apply]
    exact (hf₀ (u i) (Presieve.ofArrows.mk i)).trans (hx i)
  · apply (globalSecEquivHom T).injective
    rw [Equiv.apply_symm_apply]
    refine huniq (globalSecEquivHom T s') ?_
    rintro _ _ ⟨i⟩
    rw [hx i]
    change u i ≫ globalSecEquivHom T s' = globalSecEquivHom (U i) (sec i)
    rw [hnat, hs' i]

/-! ### Section 3: Faithfully flat descent of finite etale `μ₂`-torsor algebras -/

/-- Left and right coface maps `S →ₐ[R] S ⊗[R] S`. -/
private noncomputable def cofaceL (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    S →ₗ[R] S ⊗[R] S :=
  Algebra.TensorProduct.includeLeft.toLinearMap

private noncomputable def cofaceR (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    S →ₗ[R] S ⊗[R] S where
  toFun s := (1 : S) ⊗ₜ[R] s
  map_add' x y := tmul_add 1 x y
  map_smul' r x := by simp [tmul_smul]

/-- Equalizer `0 -> R -> S => S ⊗_R S` for a faithfully flat `R`-algebra `S`. -/
private lemma faithfullyFlat_eq_algebraMap {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (s : S)
    (hs : (1 : S) ⊗ₜ[R] s = s ⊗ₜ[R] (1 : S)) :
    ∃! r : R, algebraMap R S r = s := by
  let f : R →ₗ[R] S := Algebra.linearMap R S
  let g : S →ₗ[R] S ⊗[R] S := cofaceR R S - cofaceL R S
  have hexS : Function.Exact (f.lTensor S) (g.lTensor S) := by
    intro z
    constructor
    · intro hz
      let μ : S ⊗[R] (S ⊗[R] S) →ₗ[R] S ⊗[R] S :=
        TensorProduct.lift
          { toFun := fun a => TensorProduct.lift
              { toFun := fun b =>
                  { toFun := fun c => (a * b) ⊗ₜ[R] c
                    map_add' := fun c₁ c₂ => tmul_add _ c₁ c₂
                    map_smul' := fun r c => by simp [tmul_smul] }
                map_add' := fun b₁ b₂ => by ext c; simp [mul_add, add_tmul]
                map_smul' := fun r b => by ext c; simp [smul_tmul] }
            map_add' := fun a₁ a₂ => by
              apply TensorProduct.ext'
              intro b c; simp [add_mul, add_tmul]
            map_smul' := fun r a => by
              apply TensorProduct.ext'
              intro b c; simp [smul_tmul] }
      let m₀ : S ⊗[R] S →ₗ[R] S :=
        TensorProduct.lift
          { toFun := fun a => LinearMap.mulLeft R a
            map_add' := fun a₁ a₂ => by ext b; simp [add_mul]
            map_smul' := fun r a => by ext b; simp }
      have hμ : ∀ w : S ⊗[R] S, μ (g.lTensor S w) = w - (f.lTensor S) (m₀ w ⊗ₜ[R] 1) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp [g, f, cofaceR, cofaceL, μ, m₀, Algebra.algebraMap_eq_smul_one]
        | add w₁ w₂ h₁ h₂ =>
          simp only [map_add, h₁, h₂, add_tmul]
          abel
      have h0 := (hμ z).symm
      rw [hz, map_zero, sub_eq_zero] at h0
      exact ⟨m₀ z ⊗ₜ[R] 1, h0.symm⟩
    · rintro ⟨w, rfl⟩
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a r =>
        have hr : g (f r) = 0 := by
          change (1 : S) ⊗ₜ[R] algebraMap R S r - algebraMap R S r ⊗ₜ[R] (1 : S) = 0
          rw [Algebra.algebraMap_eq_smul_one, smul_tmul, sub_self]
        simp [hr]
      | add w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hex : Function.Exact f g :=
    (Module.FaithfullyFlat.lTensor_exact_iff_exact R S f g).mp hexS
  have hgs : g s = 0 := sub_eq_zero.mpr hs
  obtain ⟨r, hr⟩ := (hex s).mp hgs
  refine ⟨r, hr, fun r' hr' => ?_⟩
  have hinj : Function.Injective (algebraMap R S) := by
    have hex0 : Function.Exact ((0 : R →ₗ[R] R).lTensor S) (f.lTensor S) := by
      intro z
      refine ⟨fun hz => ⟨0, ?_⟩, by rintro ⟨_, rfl⟩; simp⟩
      simp only [map_zero]
      apply (Algebra.TensorProduct.rid R S S).injective
      rw [map_zero]
      have hrid : ∀ w : S ⊗[R] R,
          Algebra.TensorProduct.rid R S S w =
            Algebra.TensorProduct.lmul' R (S := S) (f.lTensor S w) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul a r₀ => simp [f, Algebra.smul_def, mul_comm]
        | add w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂]
      rw [hrid z, hz, map_zero]
    have hex0R := (Module.FaithfullyFlat.lTensor_exact_iff_exact R S (0 : R →ₗ[R] R) f).mp hex0
    rw [injective_iff_map_eq_zero]
    intro r₀ hr₀
    obtain ⟨_, h⟩ := (hex0R r₀).mp hr₀
    simpa using h.symm
  exact hinj (hr'.trans hr.symm)

/-- The three coface algebra homs `S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S)` (`ι₁₂, ι₂₃, ι₁₃`). -/
private noncomputable def face12 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.includeLeft)
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
    (fun _ _ => Commute.all _ _)

private noncomputable def face23 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.includeRight

private noncomputable def face13 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.includeLeft)
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)
    (fun _ _ => Commute.all _ _)

/-- Multiplication map `S ⊗[R] S →ₐ[R] S`. -/
private noncomputable def mulDiag (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    S ⊗[R] S →ₐ[R] S :=
  Algebra.TensorProduct.lmul' R

/-- Cocycle condition `ζ₁₃ = ζ₂₃ * ζ₁₂` together with `ζ ^ 2 = 1` implies `mulDiag ζ = 1`. -/
private lemma mulDiag_eq_one_of_cocycle {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1)
    (hcoc : face13 R S ζ = face23 R S ζ * face12 R S ζ) :
    mulDiag R S ζ = 1 := by
  let m3 : S ⊗[R] (S ⊗[R] S) →ₐ[R] S :=
    Algebra.TensorProduct.lift (AlgHom.id R S) (mulDiag R S) (fun _ _ => Commute.all _ _)
  have h13 : m3.comp (face13 R S) = mulDiag R S := by
    ext <;> simp [m3, face13, mulDiag]
  have h23 : m3.comp (face23 R S) = mulDiag R S := by
    ext <;> simp [m3, face23, mulDiag]
  have h12 : m3.comp (face12 R S) = mulDiag R S := by
    ext <;> simp [m3, face12, mulDiag]
  have hm := congrArg m3 hcoc
  rw [map_mul] at hm
  change (m3.comp (face13 R S)) ζ = (m3.comp (face23 R S)) ζ * (m3.comp (face12 R S)) ζ at hm
  rw [h13, h23, h12, ← sq, ← map_pow, hsq, map_one] at hm
  exact hm

/-- Twisted descent linear map `k_ζ(x) = 1 ⊗ x - ζ * (x ⊗ 1)`. -/
private noncomputable def twistDiff {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (ζ : S ⊗[R] S) : S →ₗ[R] S ⊗[R] S :=
  cofaceR R S - (LinearMap.mulLeft R ζ).comp (cofaceL R S)

/-- Descended rank-1 `R`-submodule `M_ζ = ker(twistDiff ζ) ⊆ S`. -/
private noncomputable def twistMod {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (ζ : S ⊗[R] S) : Submodule R S :=
  LinearMap.ker (twistDiff ζ)

private lemma mem_twistMod_iff {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (ζ : S ⊗[R] S) (x : S) :
    x ∈ twistMod ζ ↔ (1 : S) ⊗ₜ[R] x = ζ * (x ⊗ₜ[R] (1 : S)) := by
  simp [twistMod, twistDiff, cofaceR, cofaceL, sub_eq_zero]

/-- Canonical `S`-linear isomorphism `S ⊗[R] twistMod ζ ≃ₗ[S] S` sending `s ⊗ x ↦ s * x`. -/
private noncomputable def twistModTensorEquiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1)
    (hcoc : face13 R S ζ = face23 R S ζ * face12 R S ζ) :
    S ⊗[R] twistMod ζ ≃ₗ[S] S := by
  let M := twistMod ζ
  let ι : M →ₗ[R] S := M.subtype
  let k : S →ₗ[R] S ⊗[R] S := twistDiff ζ
  have hinj : Function.Injective (ι.lTensor S) :=
    Module.Flat.lTensor_preserves_injective_linearMap ι Subtype.val_injective
  have hex : Function.Exact (ι.lTensor S) (k.lTensor S) :=
    Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map k)
  have hk_eq : ∀ w : S ⊗[R] S, k.lTensor S w = face13 R S w - face23 R S ζ * face12 R S w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, k, twistDiff, LinearMap.sub_apply, cofaceR,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, cofaceL,
        LinearMap.mulLeft_apply, tmul_sub]
      congr 1
      · simp [face13]
      · have h12 : face12 R S (a ⊗ₜ[R] b) = a ⊗ₜ[R] (b ⊗ₜ[R] (1 : S)) := by simp [face12]
        have h23 : face23 R S ζ = (1 : S) ⊗ₜ[R] ζ := rfl
        rw [h12, h23, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rfl
    | add w₁ w₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂, mul_add]
      abel
  have hkζ : k.lTensor S ζ = 0 := by
    rw [hk_eq ζ, sub_eq_zero]
    exact hcoc
  let e₀ : S ⊗[R] M := ((hex ζ).mp hkζ).choose
  have he₀ : ι.lTensor S e₀ = ζ := ((hex ζ).mp hkζ).choose_spec
  let φ : S ⊗[R] M →ₗ[S] S :=
    { toFun := fun z => mulDiag R S (ι.lTensor S z)
      map_add' := fun z₁ z₂ => by simp
      map_smul' := fun s z => by
        dsimp
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a m => simp [TensorProduct.smul_tmul', mulDiag, mul_assoc]
        | add z₁ z₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂, mul_add] }
  let ψ : S →ₗ[S] S ⊗[R] M :=
    { toFun := fun s => s • e₀
      map_add' := fun s₁ s₂ => add_smul s₁ s₂ e₀
      map_smul' := fun s₁ s₂ => by simp [mul_smul] }
  have hι_smul : ∀ (s : S) (z : S ⊗[R] M),
      ι.lTensor S (s • z) = (s ⊗ₜ[R] (1 : S)) * ι.lTensor S z := by
    intro s z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => simp [TensorProduct.smul_tmul']
    | add z₁ z₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂, mul_add]
  refine LinearEquiv.ofLinearMap φ ψ ?_ ?_
  · ext1
    change φ (ψ 1) = 1
    simp only [φ, ψ, LinearMap.coe_mk, AddHom.coe_mk, one_smul, he₀]
    exact mulDiag_eq_one_of_cocycle ζ hsq hcoc
  · apply LinearMap.ext
    intro z
    apply hinj
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      have hm : (1 : S) ⊗ₜ[R] (m : S) = ζ * ((m : S) ⊗ₜ[R] (1 : S)) :=
        (mem_twistMod_iff ζ m.1).mp m.2
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        φ, ψ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_tmul]
      change ι.lTensor S ((a * (m : S)) • e₀) = a ⊗ₜ[R] (m : S)
      rw [hι_smul, he₀]
      calc ((a * (m : S)) ⊗ₜ[R] (1 : S)) * ζ
          = (a ⊗ₜ[R] (1 : S)) * (ζ * ((m : S) ⊗ₜ[R] (1 : S))) := by
            have : (a * (m : S)) ⊗ₜ[R] (1 : S) = (a ⊗ₜ[R] 1) * ((m : S) ⊗ₜ[R] 1) := by simp
            rw [this]; ring
        _ = (a ⊗ₜ[R] (1 : S)) * ((1 : S) ⊗ₜ[R] (m : S)) := by rw [← hm]
        _ = a ⊗ₜ[R] (m : S) := by simp
    | add z₁ z₂ h₁ h₂ => simp only [map_add]; exact congrArg₂ (· + ·) h₁ h₂

/-- Product pairing `twistMod ζ → twistMod ζ → R` via faithfully flat descent. -/
private lemma twistPair_eq {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1)
    (x y : twistMod ζ) :
    (1 : S) ⊗ₜ[R] (x.1 * y.1) = (x.1 * y.1) ⊗ₜ[R] (1 : S) := by
  have hx := (mem_twistMod_iff ζ x.1).mp x.2
  have hy := (mem_twistMod_iff ζ y.1).mp y.2
  calc (1 : S) ⊗ₜ[R] (x.1 * y.1)
      = ((1 : S) ⊗ₜ[R] x.1) * ((1 : S) ⊗ₜ[R] y.1) := by simp
    _ = (ζ * (x.1 ⊗ₜ[R] 1)) * (ζ * (y.1 ⊗ₜ[R] 1)) := by rw [hx, hy]
    _ = ζ ^ 2 * ((x.1 * y.1) ⊗ₜ[R] 1) := by
        have : (x.1 * y.1) ⊗ₜ[R] (1 : S) = (x.1 ⊗ₜ[R] 1) * (y.1 ⊗ₜ[R] 1) := by simp
        rw [this]; ring
    _ = (x.1 * y.1) ⊗ₜ[R] 1 := by rw [hsq, one_mul]

private noncomputable def twistPair {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1)
    (x y : twistMod ζ) : R :=
  (faithfullyFlat_eq_algebraMap (R := R) (S := S) (x.1 * y.1) (twistPair_eq ζ hsq x y)).choose

private lemma algebraMap_twistPair {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1)
    (x y : twistMod ζ) :
    algebraMap R S (twistPair ζ hsq x y) = x.1 * y.1 :=
  (faithfullyFlat_eq_algebraMap (R := R) (S := S) (x.1 * y.1)
    (twistPair_eq ζ hsq x y)).choose_spec.1

/-- The descended `R`-algebra `A_ζ = R ⊕ M_ζ` as a subring of `S × S` via
`(r, x) ↦ (r + x, r - x)`.
-/
private noncomputable def descSubalgebra {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1) :
    Subalgebra R (S × S) where
  carrier := {p : S × S | ∃ (r : R) (x : twistMod ζ),
    p = (algebraMap R S r + x.1, algebraMap R S r - x.1)}
  mul_mem' := by
    rintro _ _ ⟨r₁, x₁, rfl⟩ ⟨r₂, x₂, rfl⟩
    refine ⟨r₁ * r₂ + twistPair ζ hsq x₁ x₂, r₁ • x₂ + r₂ • x₁, ?_⟩
    ext <;>
    · simp only [Prod.mk_mul_mk, map_add, map_mul, algebraMap_twistPair, Submodule.coe_add,
        Submodule.coe_smul_of_tower, Algebra.smul_def]
      ring
  one_mem' := ⟨1, 0, by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨r₁, x₁, rfl⟩ ⟨r₂, x₂, rfl⟩
    refine ⟨r₁ + r₂, x₁ + x₂, ?_⟩
    ext <;> (simp only [Prod.mk_add_mk, map_add, Submodule.coe_add]; ring)
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  algebraMap_mem' r := ⟨r, 0, by ext <;> simp⟩

/-- When `2` is invertible in `R`, `S ⊗[R] descSubalgebra ζ hsq ≃ₐ[S] S × S`. -/
private noncomputable def descTensorAlgEquiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (h2 : IsUnit (2 : R))
    (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1)
    (hcoc : face13 R S ζ = face23 R S ζ * face12 R S ζ) :
    S ⊗[R] descSubalgebra ζ hsq ≃ₐ[S] S × S := by
  let A := descSubalgebra ζ hsq
  let M := twistMod ζ
  let u2 : Rˣ := h2.unit
  have hu2 : (u2 : R) = 2 := rfl
  have hu2S : algebraMap R S (↑u2⁻¹ : R) * 2 = 1 := by
    rw [← map_ofNat (algebraMap R S) 2, ← map_mul, ← hu2, Units.inv_mul, map_one]
  let halfR : R := (↑u2⁻¹ : R)
  have hrec : ∀ a : A, ∃ r : R, algebraMap R S r = halfR • (a.1.1 + a.1.2) := by
    intro a
    obtain ⟨r₀, x₀, ha⟩ := a.2
    refine ⟨r₀, ?_⟩
    rw [ha, Algebra.smul_def]
    symm
    calc algebraMap R S halfR * ((algebraMap R S r₀ + x₀.1) + (algebraMap R S r₀ - x₀.1))
        = (algebraMap R S halfR * 2) * algebraMap R S r₀ := by ring
      _ = algebraMap R S r₀ := by rw [hu2S, one_mul]
  let rmEquiv : (R × M) ≃ₗ[R] A :=
    { toFun := fun p => ⟨(algebraMap R S p.1 + p.2.1, algebraMap R S p.1 - p.2.1),
        p.1, p.2, rfl⟩
      map_add' := fun p q => by ext <;> (simp; ring)
      map_smul' := fun r p => by ext <;> (simp [Algebra.smul_def]; ring)
      invFun := fun a =>
        ((hrec a).choose, ⟨halfR • (a.1.1 - a.1.2), by
          obtain ⟨r₀, x₀, ha⟩ := a.2
          have hdiff : halfR • (a.1.1 - a.1.2) = x₀.1 := by
            rw [ha, Algebra.smul_def]
            calc algebraMap R S halfR * ((algebraMap R S r₀ + x₀.1) -
                  (algebraMap R S r₀ - x₀.1))
                = (algebraMap R S halfR * 2) * x₀.1 := by ring
              _ = x₀.1 := by rw [hu2S, one_mul]
          rw [hdiff]; exact x₀.2⟩)
      left_inv := fun ⟨r₀, x₀⟩ => by
        let a₀ : A := ⟨(algebraMap R S r₀ + x₀.1, algebraMap R S r₀ - x₀.1), r₀, x₀, rfl⟩
        apply Prod.ext
        · have hr1 := (hrec a₀).choose_spec
          have hr2 : algebraMap R S r₀ = halfR • (a₀.1.1 + a₀.1.2) := by
            dsimp [a₀]; rw [Algebra.smul_def]; symm
            calc algebraMap R S halfR * ((algebraMap R S r₀ + x₀.1) +
                  (algebraMap R S r₀ - x₀.1))
                = (algebraMap R S halfR * 2) * algebraMap R S r₀ := by ring
              _ = algebraMap R S r₀ := by rw [hu2S, one_mul]
          have huniq := (faithfullyFlat_eq_algebraMap (R := R) (S := S)
            (algebraMap R S r₀) (by
              rw [Algebra.algebraMap_eq_smul_one, smul_tmul, tmul_smul])).choose_spec.2
          exact (huniq _ (hr1.trans hr2.symm)).trans (huniq r₀ rfl).symm
        · ext; dsimp; rw [Algebra.smul_def]
          calc algebraMap R S halfR * ((algebraMap R S r₀ + x₀.1) -
                (algebraMap R S r₀ - x₀.1))
              = (algebraMap R S halfR * 2) * x₀.1 := by ring
            _ = x₀.1 := by rw [hu2S, one_mul]
      right_inv := fun a => by
        ext
        · dsimp; rw [(hrec a).choose_spec, Algebra.smul_def, Algebra.smul_def]
          calc algebraMap R S halfR * (a.1.1 + a.1.2) + algebraMap R S halfR * (a.1.1 - a.1.2)
              = (algebraMap R S halfR * 2) * a.1.1 := by ring
            _ = a.1.1 := by rw [hu2S, one_mul]
        · dsimp; rw [(hrec a).choose_spec, Algebra.smul_def, Algebra.smul_def]
          calc algebraMap R S halfR * (a.1.1 + a.1.2) - algebraMap R S halfR * (a.1.1 - a.1.2)
              = (algebraMap R S halfR * 2) * a.1.2 := by ring
            _ = a.1.2 := by rw [hu2S, one_mul] }
  -- S-algebra hom `Φ : S ⊗[R] A →ₐ[S] S × S`
  let inclS : S →ₐ[S] S × S := Algebra.ofId S (S × S)
  let inclA : A →ₐ[R] S × S := A.val
  let Φ : S ⊗[R] A →ₐ[S] S × S :=
    Algebra.TensorProduct.lift inclS
      { toRingHom := inclA.toRingHom
        commutes' := fun r => inclA.commutes r }
      (fun _ _ => Commute.all _ _)
  have hbij : Function.Bijective Φ := by
    let eM : S ⊗[R] M ≃ₗ[S] S := twistModTensorEquiv ζ hsq hcoc
    let e1 : ((S ⊗[R] R) × (S ⊗[R] M)) ≃ₗ[S] S ⊗[R] A :=
      (TensorProduct.prodRight R S S R M).symm.trans (rmEquiv.baseChange R S _ _)
    let e0 : (S × S) ≃ₗ[S] ((S ⊗[R] R) × (S ⊗[R] M)) :=
      LinearEquiv.prodCongr (Algebra.TensorProduct.rid R S S).toLinearEquiv.symm eM.symm
    let shear : (S × S) ≃ₗ[S] (S × S) :=
      { toFun := fun p => (p.1 + p.2, p.1 - p.2)
        map_add' := fun p q => by ext <;> (simp; ring)
        map_smul' := fun s p => by ext <;> (simp; ring)
        invFun := fun p => (halfR • (p.1 + p.2), halfR • (p.1 - p.2))
        left_inv := fun p => by
          ext <;>
          · dsimp; rw [Algebra.smul_def]
            first
            | (calc algebraMap R S halfR * ((p.1 + p.2) + (p.1 - p.2))
                  = (algebraMap R S halfR * 2) * p.1 := by ring
                _ = p.1 := by rw [hu2S, one_mul])
            | (calc algebraMap R S halfR * ((p.1 + p.2) - (p.1 - p.2))
                  = (algebraMap R S halfR * 2) * p.2 := by ring
                _ = p.2 := by rw [hu2S, one_mul])
        right_inv := fun p => by
          ext <;>
          · dsimp; rw [Algebra.smul_def, Algebra.smul_def]
            first
            | (calc algebraMap R S halfR * (p.1 + p.2) + algebraMap R S halfR * (p.1 - p.2)
                  = (algebraMap R S halfR * 2) * p.1 := by ring
                _ = p.1 := by rw [hu2S, one_mul])
            | (calc algebraMap R S halfR * (p.1 + p.2) - algebraMap R S halfR * (p.1 - p.2)
                  = (algebraMap R S halfR * 2) * p.2 := by ring
                _ = p.2 := by rw [hu2S, one_mul]) }
    have hcomp : (Φ : S ⊗[R] A → S × S) ∘ (e0.trans e1) = (shear : S × S → S × S) := by
      funext ⟨u, v⟩
      have heM : ∀ z : S ⊗[R] M,
          Φ (e1 (0, z)) = (eM z, -eM z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp only [Prod.mk_zero_zero, map_zero, neg_zero]
        | tmul s m =>
          have he1 : e1 (0, s ⊗ₜ[R] m) = s ⊗ₜ[R] rmEquiv (0, m) := by
            simp only [e1, LinearEquiv.trans_apply]
            rw [show (0 : S ⊗[R] R) = s ⊗ₜ[R] 0 from (tmul_zero R s).symm,
              TensorProduct.prodRight_symm_tmul]
            rfl
          have heMv : eM (s ⊗ₜ[R] m) = s * m.1 := by simp [eM, twistModTensorEquiv, mulDiag]
          rw [he1, heMv]
          simp [Φ, inclS, inclA, rmEquiv, Algebra.ofId_apply, Prod.algebraMap_apply]
        | add z₁ z₂ h₁ h₂ =>
          have : (0, z₁ + z₂) = ((0, z₁) : (S ⊗[R] R) × (S ⊗[R] M)) + (0, z₂) := by simp
          rw [this, map_add, map_add, h₁, h₂, map_add]
          ext
          · simp
          · simp [add_comm]
      have heR : ∀ w : S ⊗[R] R,
          Φ (e1 (w, 0)) = (Algebra.TensorProduct.rid R S S w,
            Algebra.TensorProduct.rid R S S w) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp only [Prod.mk_zero_zero, map_zero]
        | tmul s r =>
          have he1 : e1 (s ⊗ₜ[R] r, 0) = s ⊗ₜ[R] rmEquiv (r, 0) := by
            simp only [e1, LinearEquiv.trans_apply]
            rw [show (0 : S ⊗[R] M) = s ⊗ₜ[R] 0 from (tmul_zero M s).symm,
              TensorProduct.prodRight_symm_tmul]
            rfl
          rw [he1]
          simp [Φ, inclS, inclA, rmEquiv, Algebra.ofId_apply, Prod.algebraMap_apply,
            Algebra.smul_def, mul_comm]
        | add w₁ w₂ h₁ h₂ =>
          have : (w₁ + w₂, (0 : S ⊗[R] M)) = (w₁, 0) + (w₂, 0) := by simp
          rw [this, map_add, map_add, h₁, h₂, map_add]
          ext <;> simp
      have hsplit : e0 (u, v) = ((Algebra.TensorProduct.rid R S S).toLinearEquiv.symm u, 0) +
          (0, eM.symm v) := by simp [e0]
      simp only [Function.comp_apply, LinearEquiv.trans_apply, hsplit, map_add, heR, heM,
        LinearEquiv.apply_symm_apply, shear, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      ext <;> simp [sub_eq_add_neg]
    have hbij_comp : Function.Bijective ((Φ : S ⊗[R] A → S × S) ∘ (e0.trans e1)) := by
      rw [hcomp]; exact shear.bijective
    exact (Function.Bijective.of_comp_iff Φ (e0.trans e1).bijective).mp hbij_comp
  exact AlgEquiv.ofBijective Φ hbij

private lemma descSubalgebra_etale {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (h2 : IsUnit (2 : R))
    (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1)
    (hcoc : face13 R S ζ = face23 R S ζ * face12 R S ζ) :
    Algebra.Etale R (descSubalgebra ζ hsq) := by
  let prodPi : (Bool → S) ≃ₐ[S] S × S :=
    { toFun := fun f => (f false, f true)
      invFun := fun p b => if b then p.2 else p.1
      left_inv := fun f => by ext b; cases b <;> rfl
      right_inv := fun p => by ext <;> rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hEtProd : Algebra.Etale S (S × S) := Algebra.Etale.of_equiv prodPi
  have hEtT : Algebra.Etale S (S ⊗[R] descSubalgebra ζ hsq) :=
    Algebra.Etale.of_equiv (descTensorAlgEquiv h2 ζ hsq hcoc).symm
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat S

private lemma descSubalgebra_finite {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (h2 : IsUnit (2 : R))
    (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1)
    (hcoc : face13 R S ζ = face23 R S ζ * face12 R S ζ) :
    Module.Finite R (descSubalgebra ζ hsq) := by
  have hFinT : Module.Finite S (S ⊗[R] descSubalgebra ζ hsq) :=
    Module.Finite.equiv (descTensorAlgEquiv h2 ζ hsq hcoc).toLinearEquiv.symm
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S

private lemma descSubalgebra_comap_surjective {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S)))
    (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R (descSubalgebra ζ hsq))) := by
  intro p
  obtain ⟨q, rfl⟩ := hsurj p
  let fstHom : descSubalgebra ζ hsq →+* S :=
    (RingHom.fst S S).comp (descSubalgebra ζ hsq).val.toRingHom
  refine ⟨PrimeSpectrum.comap fstHom q, ?_⟩
  ext x
  rfl

private lemma faithfullyFlat_module_equalizer {R S D : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [AddCommGroup D] [Module R D]
    (w : S ⊗[R] D)
    (hw : (1 : S) ⊗ₜ[R] w =
      (TensorProduct.lift
        { toFun := fun s =>
            { toFun := fun d => s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] d)
              map_add' := fun d₁ d₂ => by rw [tmul_add, tmul_add]
              map_smul' := fun r d => by simp [tmul_smul] }
          map_add' := fun s₁ s₂ => by ext d; simp [add_tmul]
          map_smul' := fun r s => by ext d; simp [smul_tmul] } :
        S ⊗[R] D →ₗ[R] S ⊗[R] (S ⊗[R] D)) w) :
    ∃! d : D, (1 : S) ⊗ₜ[R] d = w := by
  let f : D →ₗ[R] S ⊗[R] D :=
    { toFun := fun d => (1 : S) ⊗ₜ[R] d
      map_add' := fun d₁ d₂ => tmul_add 1 d₁ d₂
      map_smul' := fun r d => by simp [tmul_smul] }
  let gR : S ⊗[R] D →ₗ[R] S ⊗[R] (S ⊗[R] D) :=
    { toFun := fun z => (1 : S) ⊗ₜ[R] z
      map_add' := fun z₁ z₂ => tmul_add 1 z₁ z₂
      map_smul' := fun r z => by simp [tmul_smul] }
  let gL : S ⊗[R] D →ₗ[R] S ⊗[R] (S ⊗[R] D) :=
    TensorProduct.lift
      { toFun := fun s =>
          { toFun := fun d => s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] d)
            map_add' := fun d₁ d₂ => by rw [tmul_add, tmul_add]
            map_smul' := fun r d => by simp [tmul_smul] }
        map_add' := fun s₁ s₂ => by ext d; simp [add_tmul]
        map_smul' := fun r s => by ext d; simp [smul_tmul] }
  let g : S ⊗[R] D →ₗ[R] S ⊗[R] (S ⊗[R] D) := gR - gL
  have hexS : Function.Exact (f.lTensor S) (g.lTensor S) := by
    intro z
    constructor
    · intro hz
      let μ : S ⊗[R] (S ⊗[R] (S ⊗[R] D)) →ₗ[R] S ⊗[R] (S ⊗[R] D) :=
        TensorProduct.lift
          { toFun := fun a => TensorProduct.lift
              { toFun := fun b =>
                  { toFun := fun u => (a * b) ⊗ₜ[R] u
                    map_add' := fun u₁ u₂ => tmul_add _ u₁ u₂
                    map_smul' := fun r u => by simp [tmul_smul] }
                map_add' := fun b₁ b₂ => by ext u; simp [mul_add, add_tmul]
                map_smul' := fun r b => by ext u; simp [smul_tmul] }
            map_add' := fun a₁ a₂ => by
              apply TensorProduct.ext'; intro b u; simp [add_mul, add_tmul]
            map_smul' := fun r a => by
              apply TensorProduct.ext'; intro b u; simp [smul_tmul] }
      let m₀ : S ⊗[R] (S ⊗[R] D) →ₗ[R] S ⊗[R] D :=
        TensorProduct.lift
          { toFun := fun a => TensorProduct.lift
              { toFun := fun b =>
                  { toFun := fun d => (a * b) ⊗ₜ[R] d
                    map_add' := fun d₁ d₂ => tmul_add _ d₁ d₂
                    map_smul' := fun r d => by simp [tmul_smul] }
                map_add' := fun b₁ b₂ => by ext d; simp [mul_add, add_tmul]
                map_smul' := fun r b => by ext d; simp [smul_tmul] }
            map_add' := fun a₁ a₂ => by
              apply TensorProduct.ext'; intro b d; simp [add_mul, add_tmul]
            map_smul' := fun r a => by
              apply TensorProduct.ext'; intro b d; simp [smul_tmul] }
      have hμ : ∀ v : S ⊗[R] (S ⊗[R] D), μ (g.lTensor S v) = v - (f.lTensor S) (m₀ v) := by
        intro v
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul a u =>
          induction u using TensorProduct.induction_on with
          | zero => simp
          | tmul b d => simp [g, gR, gL, f, μ, m₀]
          | add u₁ u₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]; abel
        | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
      have h0 := (hμ z).symm
      rw [hz, map_zero, sub_eq_zero] at h0
      exact ⟨m₀ z, h0.symm⟩
    · rintro ⟨v, rfl⟩
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul a d => simp [f, g, gR, gL]
      | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hex := (Module.FaithfullyFlat.lTensor_exact_iff_exact R S f g).mp hexS
  obtain ⟨d, hd⟩ := (hex w).mp (sub_eq_zero.mpr hw)
  refine ⟨d, hd, fun d' hd' => ?_⟩
  have hfinj : Function.Injective f := by
    have hex0S : Function.Exact ((0 : D →ₗ[R] D).lTensor S) (f.lTensor S) := by
      intro z
      refine ⟨fun hz => ⟨0, ?_⟩, by rintro ⟨_, rfl⟩; simp⟩
      simp only [map_zero]
      let c : S ⊗[R] (S ⊗[R] D) →ₗ[R] S ⊗[R] D :=
        TensorProduct.lift
          { toFun := fun a => TensorProduct.lift
              { toFun := fun b =>
                  { toFun := fun d₀ => (a * b) ⊗ₜ[R] d₀
                    map_add' := fun d₁ d₂ => tmul_add _ d₁ d₂
                    map_smul' := fun r d₀ => by simp [tmul_smul] }
                map_add' := fun b₁ b₂ => by ext d₀; simp [mul_add, add_tmul]
                map_smul' := fun r b => by ext d₀; simp [smul_tmul] }
            map_add' := fun a₁ a₂ => by
              apply TensorProduct.ext'; intro b d₀; simp [add_mul, add_tmul]
            map_smul' := fun r a => by
              apply TensorProduct.ext'; intro b d₀; simp [smul_tmul] }
      have hc : ∀ v : S ⊗[R] D, c (f.lTensor S v) = v := by
        intro v
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul a d₀ => simp [c, f]
        | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
      rw [← hc z, hz, map_zero]
    have hex0 := (Module.FaithfullyFlat.lTensor_exact_iff_exact R S (0 : D →ₗ[R] D) f).mp hex0S
    rw [injective_iff_map_eq_zero]
    intro d₀ hd₀
    obtain ⟨_, h⟩ := (hex0 d₀).mp hd₀
    simpa using h.symm
  exact hfinj (hd'.trans hd.symm)

/-- Coface `ι₁₃ : S ⊗[R] D →ₐ[R] S ⊗[R] (S ⊗[R] D)` sending `s ⊗ d ↦ s ⊗ (1 ⊗ d)`. -/
private noncomputable def coface13D (R S D : Type) [CommRing R] [CommRing S] [CommRing D]
    [Algebra R S] [Algebra R D] : S ⊗[R] D →ₐ[R] S ⊗[R] (S ⊗[R] D) :=
  Algebra.TensorProduct.lift
    Algebra.TensorProduct.includeLeft
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)
    (fun _ _ => Commute.all _ _)

/-- Coface `ι₂₃ : S ⊗[R] D →ₐ[R] S ⊗[R] (S ⊗[R] D)` sending `z ↦ 1 ⊗ z`. -/
private noncomputable def coface23D (R S D : Type) [CommRing R] [CommRing S] [CommRing D]
    [Algebra R S] [Algebra R D] : S ⊗[R] D →ₐ[R] S ⊗[R] (S ⊗[R] D) :=
  Algebra.TensorProduct.includeRight

/-- Coface `ι₁₂ : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] D)` sending `a ⊗ b ↦ a ⊗ (b ⊗ 1)`. -/
private noncomputable def coface12D (R S D : Type) [CommRing R] [CommRing S] [CommRing D]
    [Algebra R S] [Algebra R D] : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] D) :=
  Algebra.TensorProduct.lift
    Algebra.TensorProduct.includeLeft
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
    (fun _ _ => Commute.all _ _)

/-- Universal property of the descended `μ₂`-torsor algebra `descSubalgebra ζ hsq`:
`R`-algebra homs `descSubalgebra ζ hsq →ₐ[R] D` correspond bijectively to `ε : S ⊗[R] D` with
`ε ^ 2 = 1` and `coface23D ε = coface12D ζ * coface13D ε`! -/
private noncomputable def descSubalgebraHomEquiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (h2 : IsUnit (2 : R))
    (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1)
    (hcoc : face13 R S ζ = face23 R S ζ * face12 R S ζ)
    (D : Type) [CommRing D] [Algebra R D] :
    (descSubalgebra ζ hsq →ₐ[R] D) ≃
      {ε : S ⊗[R] D // ε ^ 2 = 1 ∧
        coface23D R S D ε = coface12D R S D ζ * coface13D R S D ε} := by
  let A := descSubalgebra ζ hsq
  let Φ : S ⊗[R] A ≃ₐ[S] S × S := descTensorAlgEquiv h2 ζ hsq hcoc
  let u2 : Rˣ := h2.unit
  have hu2 : (2 : R) * (↑u2⁻¹ : R) = 1 := u2.mul_inv
  have hu2S : algebraMap R S (↑u2⁻¹ : R) * 2 = 1 := by
    rw [← map_ofNat (algebraMap R S) 2, ← map_mul, mul_comm, hu2, map_one]
  let halfS : S := algebraMap R S (↑u2⁻¹ : R)
  let baseCh : (A →ₐ[R] D) → (S ⊗[R] A →ₐ[S] S ⊗[R] D) := fun ψ =>
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
      (Algebra.TensorProduct.includeRight.comp ψ) (fun _ _ => Commute.all _ _)
  let mkTheta : ∀ ε : S ⊗[R] D, ε ^ 2 = 1 → (S × S →ₐ[S] S ⊗[R] D) := fun ε hε =>
    { toFun := fun p =>
        ((halfS * (p.1 + p.2)) ⊗ₜ[R] (1 : D)) + ((halfS * (p.1 - p.2)) ⊗ₜ[R] (1 : D)) * ε
      map_one' := by
        change ((halfS * (1 + 1)) ⊗ₜ[R] (1 : D)) + ((halfS * (1 - 1)) ⊗ₜ[R] (1 : D)) * ε = 1
        have h11 : halfS * (1 + 1) = 1 := by rw [show (1 + 1 : S) = 2 by ring]; exact hu2S
        rw [h11, sub_self, mul_zero, zero_tmul, zero_mul, add_zero]; rfl
      map_mul' := fun p q => by
        have hmulS : ∀ a b : S, (a ⊗ₜ[R] (1 : D)) * (b ⊗ₜ[R] (1 : D)) = (a * b) ⊗ₜ[R] (1 : D) :=
          fun a b => by simp
        have haddS : ∀ a b : S, (a ⊗ₜ[R] (1 : D)) + (b ⊗ₜ[R] (1 : D)) = (a + b) ⊗ₜ[R] (1 : D) :=
          fun a b => (add_tmul a b (1 : D)).symm
        have h1 : halfS * (p.1 * q.1 + p.2 * q.2) =
            (halfS * (p.1 + p.2)) * (halfS * (q.1 + q.2)) +
              (halfS * (p.1 - p.2)) * (halfS * (q.1 - q.2)) := by
          calc halfS * (p.1 * q.1 + p.2 * q.2)
              = (halfS * 2) * (halfS * (p.1 * q.1 + p.2 * q.2)) := by rw [hu2S, one_mul]
            _ = _ := by ring
        have h2' : halfS * (p.1 * q.1 - p.2 * q.2) =
            (halfS * (p.1 + p.2)) * (halfS * (q.1 - q.2)) +
              (halfS * (p.1 - p.2)) * (halfS * (q.1 + q.2)) := by
          calc halfS * (p.1 * q.1 - p.2 * q.2)
              = (halfS * 2) * (halfS * (p.1 * q.1 - p.2 * q.2)) := by rw [hu2S, one_mul]
            _ = _ := by ring
        change ((halfS * (p.1 * q.1 + p.2 * q.2)) ⊗ₜ[R] (1 : D)) +
            ((halfS * (p.1 * q.1 - p.2 * q.2)) ⊗ₜ[R] (1 : D)) * ε = _
        have hexp : ∀ x₁ x₂ y₁ y₂ : S ⊗[R] D,
            (x₁ + x₂ * ε) * (y₁ + y₂ * ε) =
              (x₁ * y₁ + x₂ * y₂ * ε ^ 2) + (x₁ * y₂ + x₂ * y₁) * ε := fun _ _ _ _ => by ring
        rw [hexp, hε, mul_one, hmulS, hmulS, hmulS, hmulS, haddS, haddS, h1, h2']
      map_zero' := by simp
      map_add' := fun p q => by
        change ((halfS * ((p.1 + q.1) + (p.2 + q.2))) ⊗ₜ[R] (1 : D)) +
            ((halfS * ((p.1 + q.1) - (p.2 + q.2))) ⊗ₜ[R] (1 : D)) * ε = _
        rw [show halfS * ((p.1 + q.1) + (p.2 + q.2)) =
              halfS * (p.1 + p.2) + halfS * (q.1 + q.2) by ring,
            show halfS * ((p.1 + q.1) - (p.2 + q.2)) =
              halfS * (p.1 - p.2) + halfS * (q.1 - q.2) by ring,
            add_tmul, add_tmul, add_mul]
        abel
      commutes' := fun s => by
        change ((halfS * (s + s)) ⊗ₜ[R] (1 : D)) + ((halfS * (s - s)) ⊗ₜ[R] (1 : D)) * ε =
          s ⊗ₜ[R] (1 : D)
        rw [sub_self, mul_zero, zero_tmul, zero_mul, add_zero,
          show halfS * (s + s) = (halfS * 2) * s by ring, hu2S, one_mul] }
  have hθ_rx : ∀ (ε : S ⊗[R] D) (hε : ε ^ 2 = 1) (r : R) (x : twistMod ζ),
      mkTheta ε hε (algebraMap R S r + x.1, algebraMap R S r - x.1) =
        (1 : S) ⊗ₜ[R] algebraMap R D r + (x.1 ⊗ₜ[R] (1 : D)) * ε := fun ε hε r x => by
    dsimp [mkTheta]
    rw [show halfS * ((algebraMap R S r + x.1) + (algebraMap R S r - x.1)) =
          (halfS * 2) * algebraMap R S r by ring,
        show halfS * ((algebraMap R S r + x.1) - (algebraMap R S r - x.1)) =
          (halfS * 2) * x.1 by ring, hu2S, one_mul, one_mul]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul, tmul_smul]
  have hfwd_rx : ∀ (ψ : A →ₐ[R] D) (r : R) (x : twistMod ζ) (a : A),
      a.1 = (algebraMap R S r + x.1, algebraMap R S r - x.1) →
      (1 : S) ⊗ₜ[R] ψ a =
        (1 : S) ⊗ₜ[R] algebraMap R D r + (x.1 ⊗ₜ[R] (1 : D)) * baseCh ψ (Φ.symm (1, -1)) := by
    intro ψ r x a ha
    have hΦ : Φ ((1 : S) ⊗ₜ[R] a) =
        algebraMap R S r • ((1, 1) : S × S) + x.1 • ((1, -1) : S × S) := by
      change (1 : S) • a.1 = _
      rw [one_smul, ha]; ext <;> simp [Algebra.smul_def, sub_eq_add_neg]
    have ha' : (1 : S) ⊗ₜ[R] a =
        algebraMap R S r • Φ.symm (1, 1) + x.1 • Φ.symm (1, -1) :=
      Φ.injective (by rw [hΦ, map_add, map_smul, map_smul, Φ.apply_symm_apply, Φ.apply_symm_apply])
    have h11 : Φ.symm (1, 1) = 1 := map_one Φ.symm
    have hb := congrArg (baseCh ψ) ha'
    rw [h11, map_add, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, map_one] at hb
    have hba : baseCh ψ ((1 : S) ⊗ₜ[R] a) = (1 : S) ⊗ₜ[R] ψ a := by simp [baseCh]
    rw [← hba, hb]
    congr 1
    · rw [Algebra.smul_def, mul_one]
      change (algebraMap R S r ⊗ₜ[R] (1 : D)) = (1 : S) ⊗ₜ[R] algebraMap R D r
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul, tmul_smul]
    · simp [Algebra.smul_def]
  have hfwd : ∀ ψ : A →ₐ[R] D,
      let ε := baseCh ψ (Φ.symm (1, -1))
      ε ^ 2 = 1 ∧ coface23D R S D ε = coface12D R S D ζ * coface13D R S D ε := fun ψ => by
    intro ε
    have hε2 : ε ^ 2 = 1 := by
      dsimp [ε]; rw [← map_pow, ← map_pow, show ((1, -1) : S × S) ^ 2 = 1 by ext <;> simp,
        map_one, map_one]
    refine ⟨hε2, ?_⟩
    have hζ2 : coface12D R S D ζ * coface12D R S D ζ = 1 := by
      rw [← map_mul, ← sq, hsq, map_one]
    have hxm : ∀ x : twistMod ζ,
        (x.1 ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) * (coface12D R S D ζ * coface23D R S D ε) =
          (x.1 ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) * coface13D R S D ε := fun x => by
      let ax : A := ⟨(x.1, -x.1), 0, x, by simp⟩
      have hax : (1 : S) ⊗ₜ[R] ψ ax = (x.1 ⊗ₜ[R] (1 : D)) * ε := by
        simpa using hfwd_rx ψ 0 x ax (by simp [ax])
      have h23 := congrArg (coface23D R S D) hax
      have h13 := congrArg (coface13D R S D) hax
      have hsame : coface23D R S D ((1 : S) ⊗ₜ[R] ψ ax) = coface13D R S D ((1 : S) ⊗ₜ[R] ψ ax) :=
        by simp [coface23D, coface13D]
      rw [map_mul] at h23 h13
      have hx23 : coface23D R S D (x.1 ⊗ₜ[R] (1 : D)) =
          coface12D R S D ζ * (x.1 ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) := by
        have h1 : coface23D R S D (x.1 ⊗ₜ[R] (1 : D)) = coface12D R S D ((1 : S) ⊗ₜ[R] x.1) := by
          simp [coface23D, coface12D]
        rw [h1, (mem_twistMod_iff ζ x.1).mp x.2, map_mul]; simp [coface12D]
      have hx13 : coface13D R S D (x.1 ⊗ₜ[R] (1 : D)) = x.1 ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D)) := by
        simp [coface13D]
      rw [hx23] at h23; rw [hx13] at h13
      have heq := h23.symm.trans (hsame.trans h13)
      exact (by ring : _ = coface12D R S D ζ * (x.1 ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) *
        coface23D R S D ε).trans heq
    have hsm : ∀ z : S ⊗[R] twistMod ζ,
        ((twistModTensorEquiv ζ hsq hcoc z) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) *
            (coface12D R S D ζ * coface23D R S D ε) =
          ((twistModTensorEquiv ζ hsq hcoc z) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) *
            coface13D R S D ε := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul s x =>
        have hmul : ((s * x.1) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) =
            (s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) * (x.1 ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) := by simp
        change ((s * x.1) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) * _ =
          ((s * x.1) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) * _
        rw [hmul, mul_assoc, hxm x, ← mul_assoc]
      | add z₁ z₂ h₁ h₂ => simp only [map_add, add_tmul, add_mul, h₁, h₂]
    have h1 := hsm ((twistModTensorEquiv ζ hsq hcoc).symm 1)
    rw [LinearEquiv.apply_symm_apply] at h1
    have hone : ((1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) = 1 := rfl
    rw [hone, one_mul, one_mul] at h1
    calc coface23D R S D ε
        = (coface12D R S D ζ * coface12D R S D ζ) * coface23D R S D ε := by rw [hζ2, one_mul]
      _ = coface12D R S D ζ * (coface12D R S D ζ * coface23D R S D ε) := by ring
      _ = coface12D R S D ζ * coface13D R S D ε := by rw [h1]
  have hbwd_eq : ∀ (ε : {e : S ⊗[R] D // e ^ 2 = 1 ∧
      coface23D R S D e = coface12D R S D ζ * coface13D R S D e}) (a : A),
      ∃! d : D, (1 : S) ⊗ₜ[R] d = mkTheta ε.1 ε.2.1 a.1 := fun ε a => by
    apply faithfullyFlat_module_equalizer
    obtain ⟨r, x, ha⟩ := a.2
    have hwa : mkTheta ε.1 ε.2.1 a.1 =
        (1 : S) ⊗ₜ[R] algebraMap R D r + (x.1 ⊗ₜ[R] (1 : D)) * ε.1 := ha ▸ hθ_rx ε.1 ε.2.1 r x
    have hgL : ∀ w : S ⊗[R] D,
        (TensorProduct.lift
          { toFun := fun s =>
              { toFun := fun d => s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] d)
                map_add' := fun d₁ d₂ => by rw [tmul_add, tmul_add]
                map_smul' := fun r₀ d => by simp [tmul_smul] }
            map_add' := fun s₁ s₂ => by ext d; simp [add_tmul]
            map_smul' := fun r₀ s => by ext d; simp [smul_tmul] } :
          S ⊗[R] D →ₗ[R] S ⊗[R] (S ⊗[R] D)) w = coface13D R S D w := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul s d => simp [coface13D]
      | add w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂]
    rw [hgL]
    change coface23D R S D (mkTheta ε.1 ε.2.1 a.1) = coface13D R S D (mkTheta ε.1 ε.2.1 a.1)
    rw [hwa, map_add, map_add, map_mul, map_mul]
    congr 1
    · simp [coface23D, coface13D]
      change (1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] algebraMap R D r) =
        algebraMap R S r ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        tmul_smul, tmul_smul, smul_tmul, tmul_smul]
    have hx23 : coface23D R S D (x.1 ⊗ₜ[R] (1 : D)) =
        coface12D R S D ζ * (x.1 ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) := by
      have h1 : coface23D R S D (x.1 ⊗ₜ[R] (1 : D)) = coface12D R S D ((1 : S) ⊗ₜ[R] x.1) := by
        simp [coface23D, coface12D]
      rw [h1, (mem_twistMod_iff ζ x.1).mp x.2, map_mul]; simp [coface12D]
    have hζ2 : coface12D R S D ζ * coface12D R S D ζ = 1 := by
      rw [← map_mul, ← sq, hsq, map_one]
    rw [hx23, ε.2.2, show coface13D R S D (x.1 ⊗ₜ[R] (1 : D)) =
      x.1 ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D)) by simp [coface13D]]
    calc (coface12D R S D ζ * (x.1 ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D)))) *
          (coface12D R S D ζ * coface13D R S D ε.1)
        = (coface12D R S D ζ * coface12D R S D ζ) *
            ((x.1 ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) * coface13D R S D ε.1) := by ring
      _ = (x.1 ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : D))) * coface13D R S D ε.1 := by rw [hζ2, one_mul]
  let invF : {e : S ⊗[R] D // e ^ 2 = 1 ∧
      coface23D R S D e = coface12D R S D ζ * coface13D R S D e} → (A →ₐ[R] D) := fun ε =>
    let fn : A → D := fun a => (hbwd_eq ε a).choose
    have hfn : ∀ a : A, (1 : S) ⊗ₜ[R] fn a = mkTheta ε.1 ε.2.1 a.1 :=
      fun a => (hbwd_eq ε a).choose_spec.1
    have huniq : ∀ (a : A) (d : D), (1 : S) ⊗ₜ[R] d = mkTheta ε.1 ε.2.1 a.1 → d = fn a :=
      fun a d hd => (hbwd_eq ε a).choose_spec.2 d hd
    { toFun := fn
      map_one' := (huniq 1 1 (by
        change (1 : S) ⊗ₜ[R] (1 : D) = mkTheta ε.1 ε.2.1 1; rw [map_one]; rfl)).symm
      map_mul' := fun a b => (huniq (a * b) (fn a * fn b) (by
        change (1 : S) ⊗ₜ[R] (fn a * fn b) = mkTheta ε.1 ε.2.1 (a.1 * b.1)
        rw [map_mul, ← hfn a, ← hfn b]; simp)).symm
      map_zero' := (huniq 0 0 (by
        change (1 : S) ⊗ₜ[R] (0 : D) = mkTheta ε.1 ε.2.1 0; rw [map_zero, tmul_zero])).symm
      map_add' := fun a b => (huniq (a + b) (fn a + fn b) (by
        change (1 : S) ⊗ₜ[R] (fn a + fn b) = mkTheta ε.1 ε.2.1 (a.1 + b.1)
        rw [tmul_add, hfn a, hfn b, map_add])).symm
      commutes' := fun r => (huniq (algebraMap R A r) (algebraMap R D r) (by
        simpa using (hθ_rx ε.1 ε.2.1 r 0).symm)).symm }
  refine
    { toFun := fun ψ => ⟨baseCh ψ (Φ.symm (1, -1)), hfwd ψ⟩
      invFun := invF
      left_inv := fun ψ => AlgHom.ext fun a => by
        obtain ⟨r, x, ha⟩ := a.2
        symm
        apply (hbwd_eq ⟨baseCh ψ (Φ.symm (1, -1)), hfwd ψ⟩ a).choose_spec.2
        rw [ha, hθ_rx _ (hfwd ψ).1]
        exact hfwd_rx ψ r x a ha
      right_inv := fun ε => Subtype.ext (by
        have hcomp : baseCh (invF ε) = (mkTheta ε.1 ε.2.1).comp Φ.toAlgHom := by
          apply Algebra.TensorProduct.ext
          · ext
          · apply AlgHom.ext; intro a
            have hL : baseCh (invF ε) ((1 : S) ⊗ₜ[R] a) = (1 : S) ⊗ₜ[R] (hbwd_eq ε a).choose := by
              simp [baseCh, invF]
            change baseCh (invF ε) ((1 : S) ⊗ₜ[R] a) = mkTheta ε.1 ε.2.1 (Φ ((1 : S) ⊗ₜ[R] a))
            rw [hL, (hbwd_eq ε a).choose_spec.1]
            change mkTheta ε.1 ε.2.1 a.1 = mkTheta ε.1 ε.2.1 ((1 : S) • a.1)
            rw [one_smul]
        change baseCh (invF ε) (Φ.symm (1, -1)) = ε.1
        rw [hcomp, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Φ.apply_symm_apply]
        dsimp [mkTheta]
        rw [add_neg_cancel, mul_zero, zero_tmul, zero_add,
          show halfS * (1 - -1) = halfS * 2 by ring, hu2S]
        exact one_mul ε.1) }

/-! ### Helper A: Kummer quadratic extension `R[Z]/(Z^2 - a)` is finite, etale, surjective -/

private noncomputable def kummerPoly {R : Type} [CommRing R] (a : Rˣ) : Polynomial R :=
  Polynomial.X ^ 2 - Polynomial.C (a : R)

private lemma kummerPoly_monic {R : Type} [CommRing R] (a : Rˣ) :
    (kummerPoly a).Monic :=
  Polynomial.monic_X_pow_sub_C (a : R) two_ne_zero

private noncomputable abbrev KummerAlg {R : Type} [CommRing R] (a : Rˣ) : Type :=
  AdjoinRoot (kummerPoly a)

private lemma kummerAlg_root_sq {R : Type} [CommRing R] (a : Rˣ) :
    (AdjoinRoot.root (kummerPoly a)) ^ 2 = algebraMap R (KummerAlg a) (a : R) := by
  have h : (AdjoinRoot.root (kummerPoly a)) ^ 2 - algebraMap R (KummerAlg a) (a : R) = 0 := by
    have h0 : AdjoinRoot.mk (kummerPoly a) (kummerPoly a) = 0 := AdjoinRoot.mk_self
    have heq : AdjoinRoot.mk (kummerPoly a) (kummerPoly a) =
        (AdjoinRoot.root (kummerPoly a)) ^ 2 - algebraMap R (KummerAlg a) (a : R) := by
      conv_lhs => arg 2; unfold kummerPoly
      rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
    exact heq ▸ h0
  exact sub_eq_zero.mp h

private lemma kummerAlg_finite {R : Type} [CommRing R] (a : Rˣ) :
    Module.Finite R (KummerAlg a) :=
  (AdjoinRoot.powerBasis' (kummerPoly_monic a)).finite

private lemma kummerAlg_comap_surjective {R : Type} [CommRing R] (a : Rˣ) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R (KummerAlg a))) := by
  intro p
  have _ : Nontrivial R :=
    ⟨⟨0, 1, fun h01 => p.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem p.asIdeal p.asIdeal.zero_mem (h01 ▸ isUnit_one))⟩⟩
  let pb := AdjoinRoot.powerBasis' (kummerPoly_monic a)
  have _ : Module.Finite R (KummerAlg a) := pb.finite
  have _ : Algebra.IsIntegral R (KummerAlg a) := inferInstance
  have hdeg : pb.dim = 2 := by
    rw [AdjoinRoot.powerBasis'_dim, kummerPoly, Polynomial.natDegree_X_pow_sub_C]
  have hinj : Function.Injective (algebraMap R (KummerAlg a)) := by
    intro r₁ r₂ hr
    have h0 : r₁ - r₂ = 0 := by
      let i0 : Fin pb.dim := ⟨0, by omega⟩
      have hsm : (r₁ - r₂) • pb.basis i0 = 0 := by
        rw [Algebra.smul_def, map_sub, hr, sub_self, zero_mul]
      have hrepr := congrArg (fun x => pb.basis.repr x i0) hsm
      rwa [map_smul, map_zero, pb.basis.repr_self, Finsupp.smul_single_one,
        Finsupp.single_eq_same] at hrepr
    exact sub_eq_zero.mp h0
  have hcomap :
      Ideal.comap (algebraMap R (KummerAlg a)) (⊥ : Ideal (KummerAlg a)) ≤ p.asIdeal := by
    rw [Ideal.comap_bot_of_injective (algebraMap R (KummerAlg a)) hinj]
    exact bot_le
  obtain ⟨q, _, hqprime⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal (⊥ : Ideal (KummerAlg a)) hcomap
  exact ⟨⟨q, hqprime.1⟩, PrimeSpectrum.ext hqprime.2⟩

private lemma kummerAlg_etale {R : Type} [CommRing R] (h2 : IsUnit (2 : R)) (a : Rˣ) :
    Algebra.Etale R (KummerAlg a) := by
  let u2 := h2.unit
  have hu2 : (2 : R) * (↑u2⁻¹ : R) = 1 := u2.mul_inv
  have hfp : Algebra.FinitePresentation R (KummerAlg a) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  have hfe : Algebra.FormallyEtale R (KummerAlg a) := by
    rw [Algebra.FormallyEtale.iff_comp_bijective]
    intro B _ _ I hI
    have hsq0 : ∀ y : B, y ∈ I → ∀ z : B, z ∈ I → y * z = 0 := fun y hy z hz => by
      have hmem : y * z ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hy hz
      rw [hI] at hmem; exact hmem
    let mkI : B →ₐ[R] B ⧸ I := Ideal.Quotient.mkₐ R I
    constructor
    · intro g₁ g₂ hg
      apply AdjoinRoot.algHom_ext
      set x₁ := g₁ (AdjoinRoot.root (kummerPoly a))
      set x₂ := g₂ (AdjoinRoot.root (kummerPoly a))
      have hx1 : x₁ ^ 2 = algebraMap R B (a : R) := by
        rw [← map_pow, kummerAlg_root_sq, g₁.commutes]
      have hx2 : x₂ ^ 2 = algebraMap R B (a : R) := by
        rw [← map_pow, kummerAlg_root_sq, g₂.commutes]
      have hdiff : x₂ - x₁ ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        exact congrArg (fun f : KummerAlg a →ₐ[R] B ⧸ I =>
          f (AdjoinRoot.root (kummerPoly a))) hg.symm
      have h2x : 2 * x₁ * (x₂ - x₁) = 0 := by
        have hd2 : (x₂ - x₁) * (x₂ - x₁) = 0 := hsq0 _ hdiff _ hdiff
        have hlin : 2 * x₁ * (x₂ - x₁) = x₂ ^ 2 - x₁ ^ 2 - (x₂ - x₁) * (x₂ - x₁) := by ring
        rw [hlin, hx1, hx2, sub_self, hd2, sub_zero]
      have h0 : x₂ - x₁ = 0 := by
        calc x₂ - x₁
            = 1 * 1 * (x₂ - x₁) := by ring
          _ = algebraMap R B ((2 : R) * (↑u2⁻¹ : R)) *
                (algebraMap R B (↑a⁻¹ : R) * x₁ ^ 2) * (x₂ - x₁) := by
              rw [hu2, map_one, hx1, ← map_mul, Units.inv_mul, map_one]
          _ = algebraMap R B (↑u2⁻¹ : R) * algebraMap R B (↑a⁻¹ : R) * x₁ *
                (2 * x₁ * (x₂ - x₁)) := by simp only [map_mul, map_ofNat]; ring
          _ = 0 := by rw [h2x, mul_zero]
      exact (sub_eq_zero.mp h0).symm
    · intro f
      obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective (f (AdjoinRoot.root (kummerPoly a)))
      set e : B := x₀ ^ 2 - algebraMap R B (a : R)
      have heI : e ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simp only [e, map_sub, map_pow, hx₀]
        change (f (AdjoinRoot.root (kummerPoly a))) ^ 2 - algebraMap R (B ⧸ I) (a : R) = 0
        rw [← map_pow, kummerAlg_root_sq, f.commutes, sub_self]
      have he2 : e * e = 0 := hsq0 e heI e heI
      let c : B := algebraMap R B ((↑u2⁻¹ : R) * (↑a⁻¹ : R))
      let x : B := x₀ - c * x₀ * e
      have hxsq : x ^ 2 = algebraMap R B (a : R) := by
        have hx0sq : x₀ ^ 2 = algebraMap R B (a : R) + e := by simp [e]
        have h2ca : 2 * c * algebraMap R B (a : R) = 1 := by
          calc 2 * c * algebraMap R B (a : R)
              = algebraMap R B ((2 : R) * (↑u2⁻¹ : R)) *
                  algebraMap R B ((↑a⁻¹ : R) * (a : R)) := by
                simp only [c, map_mul, map_ofNat]; ring
            _ = 1 := by rw [hu2, Units.inv_mul, map_one, mul_one]
        calc x ^ 2
            = x₀ ^ 2 - 2 * c * x₀ ^ 2 * e + c ^ 2 * x₀ ^ 2 * (e * e) := by dsimp [x]; ring
          _ = algebraMap R B (a : R) + (1 - 2 * c * algebraMap R B (a : R)) * e -
                2 * c * (e * e) := by rw [he2, hx0sq]; ring_nf; rw [sq, he2]; ring
          _ = algebraMap R B (a : R) := by rw [h2ca, he2]; ring
      let g : KummerAlg a →ₐ[R] B :=
        AdjoinRoot.liftAlgHom (kummerPoly a) (Algebra.ofId R B) x (by
          simp [kummerPoly, hxsq])
      refine ⟨g, ?_⟩
      apply AdjoinRoot.algHom_ext
      change Ideal.Quotient.mk I (g (AdjoinRoot.root (kummerPoly a))) =
        f (AdjoinRoot.root (kummerPoly a))
      rw [AdjoinRoot.liftAlgHom_root]
      simp only [x, map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr heI, mul_zero,
        sub_zero, hx₀]
  have _ := hfe; have _ := hfp; exact {}

/-! ### Helper B: `Spec.map` is `Etale`, `IsFinite`, `Surjective` -/

private lemma spec_map_etale {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (h : Algebra.Etale R S) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  change RingHom.Etale (algebraMap R S)
  rw [RingHom.etale_algebraMap]
  exact h

private lemma spec_map_isFinite {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (h : Module.Finite R S) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  have hf : (CommRingCat.ofHom (algebraMap R S)).hom.Finite :=
    RingHom.finite_algebraMap.mpr h
  exact (IsFinite.SpecMap_iff (f := CommRingCat.ofHom (algebraMap R S))).mpr hf

private lemma spec_map_surjective {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Surjective (PrimeSpectrum.comap (algebraMap R S))) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  ⟨h⟩

/-- Given an etale cover `{u_i : U_i ⟶ Spec R}`, extract a single faithfully flat etale `R`-algebra
`S` (a finite product of affine etale `R`-algebras) with surjective `PrimeSpectrum.comap` and a
factorization of each component `Spec (S_k) ⟶ U_{i_k}` over `Spec R`! -/
private lemma exists_finite_prod_etale_cover (R : CommRingCat.{0}) {ι : Type}
    (U : ι → Scheme.{0}) (u : ∀ i, U i ⟶ Spec R)
    (hEt : ∀ i, Etale (u i)) (hSurj : ∀ x : Spec R, ∃ i y, (u i).base y = x) :
    ∃ (n : ℕ) (Sn : Fin n → CommRingCat.{0}) (φn : ∀ k, R ⟶ Sn k)
      (idx : Fin n → ι) (gn : ∀ k, Spec (Sn k) ⟶ U (idx k)),
      (∀ k, gn k ≫ u (idx k) = Spec.map (φn k)) ∧
      (∀ k, @Algebra.Etale R (Sn k) _ _ (φn k).hom.toAlgebra) ∧
      (∀ x : PrimeSpectrum R, ∃ (k : Fin n) (y : PrimeSpectrum (Sn k)),
        PrimeSpectrum.comap (φn k).hom y = x) := by
  have hpt : ∀ x : Spec R, ∃ (i : ι) (A : CommRingCat.{0}) (φ : R ⟶ A) (g : Spec A ⟶ U i),
      g ≫ u i = Spec.map φ ∧ Etale (Spec.map φ) ∧ x ∈ Set.range (Spec.map φ).base := fun x => by
    obtain ⟨i, y, rfl⟩ := hSurj x
    obtain ⟨W, hW, hyW, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      (U i).isBasis_affineOpens (TopologicalSpace.Opens.mem_top y)
    let Wo : (U i).Opens := W
    change IsAffineOpen Wo at hW
    let A : CommRingCat.{0} := Γ(U i, Wo)
    let g : Spec A ⟶ U i := hW.fromSpec
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ u i)
    have _ : Etale (u i) := hEt i
    have hEtφ : Etale (Spec.map φ) := by rw [hφ]; infer_instance
    have hyr : y ∈ Set.range g.base := by
      rw [IsAffineOpen.range_fromSpec]; exact hyW
    obtain ⟨z, hz⟩ := hyr
    refine ⟨i, A, φ, g, hφ.symm, hEtφ, ⟨z, ?_⟩⟩
    rw [hφ]; change (u i).base (g.base z) = (u i).base y; rw [hz]
  let ci := fun x : Spec R => (hpt x).choose
  let cA := fun x : Spec R => (hpt x).choose_spec.choose
  let cφ : ∀ x, R ⟶ cA x := fun x => (hpt x).choose_spec.choose_spec.choose
  let cg : ∀ x, Spec (cA x) ⟶ U (ci x) :=
    fun x => (hpt x).choose_spec.choose_spec.choose_spec.choose
  have hfac : ∀ x, cg x ≫ u (ci x) = Spec.map (cφ x) :=
    fun x => (hpt x).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hEtφ : ∀ x, Etale (Spec.map (cφ x)) :=
    fun x => (hpt x).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hmem : ∀ x, x ∈ Set.range (Spec.map (cφ x)).base :=
    fun x => (hpt x).choose_spec.choose_spec.choose_spec.choose_spec.2.2
  have hopen : ∀ x, IsOpen (Set.range (Spec.map (cφ x)).base) := fun x =>
    let _ := hEtφ x; (Spec.map (cφ x)).isOpenMap.isOpen_range
  obtain ⟨F, hF⟩ := (isCompact_univ (X := Spec R)).elim_finite_subcover
    (fun x => Set.range (Spec.map (cφ x)).base) hopen
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hmem x⟩)
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, fun k => cA (e k).1, fun k => cφ (e k).1, fun k => ci (e k).1,
    fun k => cg (e k).1, fun k => hfac (e k).1, fun k => ?_, fun x => ?_⟩
  · let _ : Algebra R (cA (e k).1) := (cφ (e k).1).hom.toAlgebra
    rw [← RingHom.etale_algebraMap]
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp (hEtφ (e k).1)
  · have hx := hF (Set.mem_univ (x : Spec R))
    obtain ⟨x₀, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hx₀, y, hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := e.surjective ⟨x₀, hx₀⟩
    have hkv : x₀ = (e k).1 := congrArg Subtype.val hk.symm
    subst hkv
    exact ⟨k, y, hy⟩

/-- Disjoint-union open cover `∐_{k : Fin n} Spec (Sn k)` of `Spec (∀ k : Fin n, Sn k)` via
standard idempotents! -/
private lemma pi_spec_open_cover {n : ℕ} (Sn : Fin n → Type) [∀ k, CommRing (Sn k)] :
    let S := ∀ k : Fin n, Sn k
    let π : ∀ k : Fin n, CommRingCat.of S ⟶ CommRingCat.of (Sn k) :=
      fun k => CommRingCat.ofHom (Pi.evalRingHom Sn k)
    (∀ k : Fin n, IsOpenImmersion (Spec.map (π k))) ∧
    (∀ x : Spec (CommRingCat.of S), ∃ (k : Fin n) (y : Spec (CommRingCat.of (Sn k))),
      (Spec.map (π k)).base y = x) := by
  classical
  intro S π
  let idem : Fin n → S := fun k j => if j = k then 1 else 0
  constructor
  · intro k
    let _ : Algebra S (Sn k) := (Pi.evalRingHom Sn k).toAlgebra
    have _ : IsLocalization.Away (idem k) (Sn k) := by
      refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
      · rintro ⟨_, m, rfl⟩
        change IsUnit ((idem k ^ m) k)
        have : (idem k ^ m) k = (idem k k) ^ m := Pi.pow_apply (idem k) m k
        rw [this]; simp [idem]
      · intro y
        refine ⟨(fun j => if h : j = k then h ▸ y else 0, ⟨1, 0, pow_zero _⟩), ?_⟩
        change y * 1 = (if h : k = k then h ▸ y else 0); simp
      · intro x₁ x₂ hx
        refine ⟨⟨idem k, 1, pow_one _⟩, ?_⟩
        ext j
        change idem k j * x₁ j = idem k j * x₂ j
        by_cases h : j = k
        · subst h; simp only [idem, ↓reduceIte, one_mul]; exact hx
        · simp [idem, h]
    exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization (idem k)
  · intro x
    have hsum : ∑ k : Fin n, idem k = (1 : S) := by
      ext j; rw [Finset.sum_apply]; simp [idem]; rfl
    have hnot : ¬ ∀ k : Fin n, idem k ∈ x.asIdeal := fun hall => by
      have h1 : (1 : S) ∈ x.asIdeal := hsum ▸ Ideal.sum_mem x.asIdeal fun k _ => hall k
      exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem x.asIdeal h1 isUnit_one)
    push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    let _ : Algebra S (Sn k) := (Pi.evalRingHom Sn k).toAlgebra
    have hker : RingHom.ker (Pi.evalRingHom Sn k) ≤ x.asIdeal := by
      intro s hs
      have hmul : s * idem k = 0 := by
        ext j
        change s j * idem k j = 0
        by_cases h : j = k
        · subst h; simp [idem, show s j = 0 from hs]
        · simp [idem, h]
      have hmem : s * idem k ∈ x.asIdeal := hmul ▸ x.asIdeal.zero_mem
      exact (x.isPrime.mem_or_mem hmem).resolve_right hk
    have hsurj : Function.Surjective (Pi.evalRingHom Sn k) := fun y =>
      ⟨fun j => if h : j = k then h ▸ y else 0, by simp⟩
    let q : Ideal (Sn k) := Ideal.map (Pi.evalRingHom Sn k) x.asIdeal
    have hcomap : Ideal.comap (Pi.evalRingHom Sn k) q = x.asIdeal := by
      simpa [q] using Ideal.comap_map_of_surjective (Pi.evalRingHom Sn k) hsurj x.asIdeal |>
        fun h => h.trans (sup_eq_left.mpr hker)
    have hqp : q.IsPrime := by
      refine ⟨fun htop => x.isPrime.ne_top ?_, fun {a b} hab => ?_⟩
      · rw [← hcomap, htop]; rfl
      · obtain ⟨sa, rfl⟩ := hsurj a
        obtain ⟨sb, rfl⟩ := hsurj b
        have hsab : sa * sb ∈ x.asIdeal := by
          rw [← hcomap]; change Pi.evalRingHom Sn k (sa * sb) ∈ q; rwa [map_mul]
        exact (x.isPrime.mem_or_mem hsab).imp (Ideal.mem_map_of_mem _) (Ideal.mem_map_of_mem _)
    exact ⟨k, ⟨q, hqp⟩, PrimeSpectrum.ext hcomap⟩

private lemma isFinite_and_etale_of_affine_pullbacks {P T : Scheme.{0}} (p : P ⟶ T)
    (Ploc : T.affineOpens → Scheme.{0}) [∀ U, IsAffine (Ploc U)]
    (ploc : ∀ U : T.affineOpens, Ploc U ⟶ U.1.toScheme)
    (hEt : ∀ U, Etale (ploc U)) (hFin : ∀ U, IsFinite (ploc U))
    (jP : ∀ U : T.affineOpens, Ploc U ⟶ P) [∀ U, IsOpenImmersion (jP U)]
    (hw : ∀ U, ploc U ≫ U.1.ι = jP U ≫ p)
    (hpre : ∀ U, p ⁻¹ᵁ U.1 = (jP U).opensRange) :
    Etale p ∧ IsFinite p := by
  have _ : IsAffineHom p := ⟨fun V hV => by
    let U : T.affineOpens := ⟨V, hV⟩
    rw [hpre U]; exact isAffineOpen_opensRange (jP U)⟩
  have hfac : ∀ (V : T.Opens) (hV : IsAffineOpen V),
      let U : T.affineOpens := ⟨V, hV⟩
      ∃ (e₁ : Γ(T, V) ≅ Γ(U.1.toScheme, ⊤)) (e₂ : Γ(Ploc U, ⊤) ≅ Γ(P, p ⁻¹ᵁ V)),
        p.app V = e₁.hom ≫ (ploc U).appTop ≫ e₂.hom := fun V hV => by
    let U : T.affineOpens := ⟨V, hV⟩
    let Rng : P.Opens := (jP U).opensRange
    let eIso : Γ(P, p ⁻¹ᵁ V) ≅ Γ(Ploc U, ⊤) :=
      P.presheaf.mapIso (eqToIso (hpre U).symm).op ≪≫ Rng.topIso.symm ≪≫
        (Scheme.Γ.mapIso (jP U).isoOpensRange.op).symm.symm
    have hα : eIso.hom = P.presheaf.map (homOfLE (le_of_eq (hpre U).symm)).op ≫
        (jP U).app Rng ≫ (Ploc U).presheaf.map (homOfLE (fun x _ => ⟨x, rfl⟩)).op := by
      have hc : (jP U).isoOpensRange.hom ≫ Rng.ι = jP U := (jP U).isoOpensRange_hom_ι
      have h1 : (jP U).isoOpensRange.hom.appTop =
          Rng.topIso.hom ≫ (jP U).app Rng ≫
            (Ploc U).presheaf.map (homOfLE (fun x _ => ⟨x, rfl⟩)).op := by
        have hle1 : ∀ x : Ploc U, (x : Ploc U) ∈ (jP U) ⁻¹ᵁ Rng := fun x => ⟨x, rfl⟩
        have hle2 : ∀ x : Ploc U, (x : Ploc U) ∈ ((jP U).isoOpensRange.hom ≫ Rng.ι) ⁻¹ᵁ Rng :=
          fun x => by
            change ((jP U).isoOpensRange.hom ≫ Rng.ι).base x ∈ Rng; rw [hc]; exact ⟨x, rfl⟩
        have hca : ((jP U).isoOpensRange.hom ≫ Rng.ι).app Rng ≫
            (Ploc U).presheaf.map (homOfLE (x := (⊤ : (Ploc U).Opens)) (fun x _ => hle2 x)).op =
            (jP U).app Rng ≫
              (Ploc U).presheaf.map (homOfLE (x := (⊤ : (Ploc U).Opens)) (fun x _ => hle1 x)).op :=
          by rw [Scheme.Hom.congr_app hc Rng, Category.assoc, ← Functor.map_comp]; rfl
        rw [← hca, Scheme.Hom.comp_app, Scheme.Opens.ι_app, Scheme.Opens.topIso_hom]
        let hsub : Rng.ι ''ᵁ (Rng.ι ⁻¹ᵁ Rng) ≤ Rng := Set.image_preimage_subset Rng.ι.base Rng.1
        have hcomp1 : P.presheaf.map (eqToHom Rng.ι_image_top.symm).op ≫
            (P.presheaf.map (homOfLE hsub).op ≫
              (jP U).isoOpensRange.hom.app (Rng.ι ⁻¹ᵁ Rng)) ≫
            (Ploc U).presheaf.map (homOfLE (x := (⊤ : (Ploc U).Opens))
              (fun x _ => hle2 x)).op =
            (P.presheaf.map (eqToHom Rng.ι_image_top.symm).op ≫
              P.presheaf.map (homOfLE hsub).op) ≫
            ((jP U).isoOpensRange.hom.app (Rng.ι ⁻¹ᵁ Rng) ≫
              (Ploc U).presheaf.map (homOfLE (x := (⊤ : (Ploc U).Opens))
                (fun x _ => hle2 x)).op) := by ext x; rfl
        refine Eq.trans ?_ hcomp1.symm
        have hri : P.presheaf.map (eqToHom Rng.ι_image_top.symm).op ≫
            P.presheaf.map (homOfLE hsub).op =
            Rng.toScheme.presheaf.map (homOfLE (x := Rng.ι ⁻¹ᵁ Rng) le_top).op :=
          (P.presheaf.map_comp _ _).symm.trans (congrArg P.presheaf.map rfl)
        refine Eq.trans ?_ (congrArg (· ≫ _) hri.symm)
        have hnat := ((jP U).isoOpensRange.hom.naturality
          (homOfLE (x := Rng.ι ⁻¹ᵁ Rng) le_top).op).symm
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine Eq.trans ?_ (congrArg (· ≫ _) hnat)
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine (Category.comp_id _).symm.trans
          (congrArg ((jP U).isoOpensRange.hom.appTop ≫ ·) ?_)
        exact ((Ploc U).presheaf.map_id _).symm.trans ((Ploc U).presheaf.map_comp _ _)
      change P.presheaf.map (eqToHom (hpre U).symm).op ≫
        (Rng.topIso.inv ≫ (jP U).isoOpensRange.hom.appTop) = _
      rw [h1, Iso.inv_hom_id_assoc]; rfl
    have hcomm : p.app V ≫ eIso.hom = U.1.topIso.inv ≫ (ploc U).appTop := by
      have hleA : ∀ x : Ploc U, (x : Ploc U) ∈ (jP U ≫ p) ⁻¹ᵁ V := fun x => by
        change (jP U ≫ p).base x ∈ V; rw [← hw U]; exact ((ploc U).base x).2
      have hleB : ∀ x : Ploc U, (x : Ploc U) ∈ (ploc U ≫ U.1.ι) ⁻¹ᵁ V :=
        fun x => ((ploc U).base x).2
      have hwa : (jP U ≫ p).app V ≫
          (Ploc U).presheaf.map (homOfLE (x := (⊤ : (Ploc U).Opens)) (fun x _ => hleA x)).op =
          (ploc U ≫ U.1.ι).app V ≫
          (Ploc U).presheaf.map (homOfLE (x := (⊤ : (Ploc U).Opens)) (fun x _ => hleB x)).op := by
        rw [Scheme.Hom.congr_app (hw U).symm V, Category.assoc, ← Functor.map_comp]; rfl
      have hL : (jP U ≫ p).app V ≫
          (Ploc U).presheaf.map (homOfLE (x := (⊤ : (Ploc U).Opens)) (fun x _ => hleA x)).op =
          p.app V ≫ eIso.hom := by
        rw [hα, Scheme.Hom.comp_app]
        have hassoc : (p.app V ≫ (jP U).app (p ⁻¹ᵁ V)) ≫
            (Ploc U).presheaf.map (homOfLE (x := (⊤ : (Ploc U).Opens)) (fun x _ => hleA x)).op =
            p.app V ≫ (jP U).app (p ⁻¹ᵁ V) ≫
              (Ploc U).presheaf.map (homOfLE (x := (⊤ : (Ploc U).Opens))
                (fun x _ => hleA x)).op := by ext x; rfl
        refine hassoc.trans (congrArg (p.app V ≫ ·) ?_)
        rw [← Category.assoc (P.presheaf.map _), Scheme.Hom.naturality, Category.assoc,
          ← (Ploc U).presheaf.map_comp]; rfl
      have hR : (ploc U ≫ U.1.ι).app V ≫
          (Ploc U).presheaf.map (homOfLE (x := (⊤ : (Ploc U).Opens)) (fun x _ => hleB x)).op =
          U.1.topIso.inv ≫ (ploc U).appTop := by
        rw [Scheme.Hom.comp_app, Scheme.Opens.ι_app]
        let hsubV : U.1.ι ''ᵁ (U.1.ι ⁻¹ᵁ V) ≤ V := Set.image_preimage_subset U.1.ι.base V.1
        have hassoc : (T.presheaf.map (homOfLE hsubV).op ≫ (ploc U).app (U.1.ι ⁻¹ᵁ V)) ≫
            (Ploc U).presheaf.map (homOfLE (x := (⊤ : (Ploc U).Opens)) (fun x _ => hleB x)).op =
            T.presheaf.map (homOfLE hsubV).op ≫ (ploc U).app (U.1.ι ⁻¹ᵁ V) ≫
              (Ploc U).presheaf.map (homOfLE (x := (⊤ : (Ploc U).Opens))
                (fun x _ => hleB x)).op := by ext x; rfl
        refine hassoc.trans ?_
        rw [Scheme.Opens.topIso_inv]
        have h1 : T.presheaf.map (homOfLE (Set.image_preimage_subset U.1.ι.base V.1)).op =
            T.presheaf.map (eqToHom U.1.ι_image_top).op ≫
              U.1.toScheme.presheaf.map (homOfLE (x := U.1.ι ⁻¹ᵁ V) le_top).op :=
          (congrArg T.presheaf.map rfl).trans (T.presheaf.map_comp _ _)
        refine (congrArg (· ≫ _) h1).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
        have hnat := (ploc U).naturality (homOfLE (x := U.1.ι ⁻¹ᵁ V) le_top).op
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnat).trans ?_)
        refine (Category.assoc _ _ _).trans ?_
        exact (congrArg ((ploc U).app ⊤ ≫ ·)
          (((Ploc U).presheaf.map_comp _ _).symm.trans ((Ploc U).presheaf.map_id _))).trans
          (Category.comp_id _)
      exact hL.symm.trans (hwa.trans hR)
    refine ⟨U.1.topIso.symm, eIso.symm, ?_⟩
    change p.app V = U.1.topIso.inv ≫ (ploc U).appTop ≫ eIso.inv
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨?_, { finite_app := fun V hV => ?_ }⟩
  · rw [HasRingHomProperty.iff_appLE (P := fun ⦃_ _⦄ g => Etale g)]
    intro V W e
    obtain ⟨e₁, e₂, hpv⟩ := hfac V.1 V.2
    have _ : Etale (ploc V) := hEt V
    have _ : IsAffine V.1.toScheme := V.2
    have hEtU : RingHom.Etale (ploc V).appTop.hom :=
      HasRingHomProperty.appTop (P := fun ⦃_ _⦄ g => Etale g) (ploc V) (hEt V)
    have hEtV : RingHom.Etale (p.app V.1).hom := by
      rw [hpv]
      change RingHom.Etale (e₂.hom.hom.comp ((ploc V).appTop.hom.comp e₁.hom.hom))
      exact RingHom.Etale.respectsIso.1 _ e₂.commRingCatIsoToRingEquiv
        (RingHom.Etale.respectsIso.2 _ e₁.commRingCatIsoToRingEquiv hEtU)
    have hWp : IsAffineOpen (p ⁻¹ᵁ V.1) := IsAffineHom.isAffine_preimage (f := p) V.1 V.2
    have hEtLE : Etale (P.homOfLE e) := inferInstance
    have _ : IsAffine W.1.toScheme := W.2
    have _ : IsAffine (p ⁻¹ᵁ V.1).toScheme := hWp
    have ht : RingHom.Etale (P.homOfLE e).appTop.hom :=
      HasRingHomProperty.appTop (P := fun ⦃_ _⦄ g => Etale g) (P.homOfLE e) hEtLE
    have hmr : P.presheaf.map (homOfLE e).op =
        (p ⁻¹ᵁ V.1).topIso.inv ≫ (P.homOfLE e).appTop ≫ W.1.topIso.hom := by
      rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_hom]
      exact (congrArg P.presheaf.map rfl).trans
        ((P.presheaf.map_comp _ _).trans
          (congrArg (_ ≫ ·) (P.presheaf.map_comp _ _)))
    have hres : RingHom.Etale (P.presheaf.map (homOfLE e).op).hom := by
      rw [hmr]
      change RingHom.Etale (W.1.topIso.hom.hom.comp
        ((P.homOfLE e).appTop.hom.comp (p ⁻¹ᵁ V.1).topIso.inv.hom))
      exact RingHom.Etale.respectsIso.1 _ W.1.topIso.commRingCatIsoToRingEquiv
        (RingHom.Etale.respectsIso.2 _ (p ⁻¹ᵁ V.1).topIso.symm.commRingCatIsoToRingEquiv ht)
    exact RingHom.Etale.stableUnderComposition _ _ hEtV hres
  · let U : T.affineOpens := ⟨V, hV⟩
    obtain ⟨e₁, e₂, hpv⟩ := hfac V hV
    have _ : IsAffine U.1.toScheme := hV
    have _ : IsFinite (ploc U) := hFin U
    have hfU : (ploc U).appTop.hom.Finite :=
      IsFinite.finite_app (f := ploc U) ⊤ (isAffineOpen_top U.1.toScheme)
    rw [hpv]
    change (e₂.hom.hom.comp ((ploc U).appTop.hom.comp e₁.hom.hom)).Finite
    exact RingHom.Finite.comp
      (RingHom.Finite.of_surjective _ e₂.commRingCatIsoToRingEquiv.surjective)
      (RingHom.Finite.comp hfU
        (RingHom.Finite.of_surjective _ e₁.commRingCatIsoToRingEquiv.surjective))

private lemma build_affine_relative_gluing (T : Scheme.{0})
    (Ploc : T.affineOpens → Scheme.{0}) [∀ U, IsAffine (Ploc U)]
    (ploc : ∀ U : T.affineOpens, Ploc U ⟶ U.1.toScheme)
    (hEt : ∀ U, Etale (ploc U)) (hFin : ∀ U, IsFinite (ploc U))
    (hSur : ∀ U, Surjective (ploc U))
    (tr : ∀ {U V : T.affineOpens}, U.1 ≤ V.1 → (Ploc U ⟶ Ploc V))
    (htr_p : ∀ {U V : T.affineOpens} (h : U.1 ≤ V.1), tr h ≫ ploc V = ploc U ≫ T.homOfLE h)
    (htr_id : ∀ U : T.affineOpens, tr (le_refl U.1) = 𝟙 (Ploc U))
    (htr_comp : ∀ {U V W : T.affineOpens} (h₁ : U.1 ≤ V.1) (h₂ : V.1 ≤ W.1),
      tr (le_trans h₁ h₂) = tr h₁ ≫ tr h₂)
    (htr_pb : ∀ {U V : T.affineOpens} (h : U.1 ≤ V.1),
      IsPullback (tr h) (ploc U) (ploc V) (T.homOfLE h)) :
    ∃ (P : Scheme.{0}) (p : P ⟶ T) (jP : ∀ U : T.affineOpens, Ploc U ⟶ P),
      (∀ U, IsPullback (ploc U) (jP U) U.1.ι p) ∧
      (∀ U, IsOpenImmersion (jP U)) ∧
      (∀ y : P, ∃ U x, (jP U).base x = y) ∧
      Etale p ∧ IsFinite p ∧ Surjective p ∧
      (∀ {U V : T.affineOpens} (h : U.1 ≤ V.1), tr h ≫ jP V = jP U) := by
  let cov : T.OpenCover := Scheme.Cover.mkOfCovers T.affineOpens (fun U => U.1.toScheme)
    (fun U => U.1.ι) (fun t => by
      obtain ⟨U, hU, h, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
        (TopologicalSpace.Opens.mem_top t)
      exact ⟨⟨U, hU⟩, ⟨t, h⟩, rfl⟩) (fun _ => inferInstance)
  let _ : Preorder cov.I₀ := inferInstanceAs (Preorder T.affineOpens)
  let _ : Category.{0} cov.I₀ := inferInstanceAs (Category.{0} T.affineOpens)
  have _ : Quiver.IsThin cov.I₀ := inferInstanceAs (Quiver.IsThin T.affineOpens)
  have _ : Small.{0} cov.I₀ := inferInstanceAs (Small.{0} T.affineOpens)
  let _ : cov.LocallyDirected :=
    { trans := fun {U V} f => T.homOfLE (U := U.1) (V := V.1) (leOfHom (X := T.affineOpens) f)
      trans_id := fun U => T.homOfLE_rfl U.1
      trans_comp := fun f g =>
        (T.homOfLE_homOfLE (leOfHom (X := T.affineOpens) f) (leOfHom (X := T.affineOpens) g)).symm
      w := fun f => T.homOfLE_ι (leOfHom (X := T.affineOpens) f)
      property_trans := fun {U V} f =>
        show IsOpenImmersion (T.homOfLE (U := U.1) (V := V.1) (leOfHom (X := T.affineOpens) f))
          from inferInstance
      directed := fun {U V} x => by
        let p1 := (Limits.pullback.fst U.1.ι V.1.ι).base x
        let p2 := (Limits.pullback.snd U.1.ι V.1.ι).base x
        have heq : U.1.ι.base p1 = V.1.ι.base p2 :=
          congrFun (congrArg (fun m => m.base)
            (Limits.pullback.condition (f := U.1.ι) (g := V.1.ι))) x
        obtain ⟨W, hW, htW, hWle⟩ :=
          TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
            (show U.1.ι.base p1 ∈ U.1 ⊓ V.1 from ⟨p1.2, heq ▸ p2.2⟩)
        let Wo : T.Opens := W
        have hWU : Wo ≤ U.1 := le_trans hWle inf_le_left
        have hWV : Wo ≤ V.1 := le_trans hWle inf_le_right
        refine ⟨(⟨Wo, hW⟩ : cov.I₀), homOfLE hWU, homOfLE hWV, ⟨U.1.ι.base p1, htW⟩, ?_⟩
        apply (Scheme.Hom.isOpenEmbedding (Limits.pullback.fst U.1.ι V.1.ι)).injective
        have hl := congrFun (congrArg (fun m => m.base)
          (Limits.pullback.lift_fst (f := U.1.ι) (g := V.1.ι) (T.homOfLE hWU) (T.homOfLE hWV)
            (by rw [T.homOfLE_ι, T.homOfLE_ι]))) ⟨U.1.ι.base p1, htW⟩
        refine hl.trans (Subtype.ext ?_)
        exact congrFun (congrArg (fun m => m.base) (T.homOfLE_ι hWU)) ⟨U.1.ι.base p1, htW⟩ }
  let gd : cov.RelativeGluingData :=
    { functor :=
        { obj := Ploc
          map := fun f => tr (leOfHom (X := T.affineOpens) f)
          map_id := htr_id
          map_comp := fun f g =>
            htr_comp (leOfHom (X := T.affineOpens) f) (leOfHom (X := T.affineOpens) g) }
      natTrans :=
        { app := ploc, naturality := fun {_ _} f => htr_p (leOfHom (X := T.affineOpens) f) }
      equifibered := fun {_ _} f => htr_pb (leOfHom (X := T.affineOpens) f) }
  have hmapO : ∀ ⦃i j : cov.I₀⦄ (f : i ⟶ j), IsOpenImmersion (gd.functor.map f) :=
    fun _ _ f => Scheme.Cover.RelativeGluingData.instIsOpenImmersionMapI₀Functor gd f
  have _ : (gd.functor ⋙ Scheme.forget).IsLocallyDirected :=
    Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin gd
  have _ : Limits.HasColimit gd.functor := inferInstance
  let jP : ∀ U : T.affineOpens, Ploc U ⟶ gd.glued :=
    fun U => Limits.colimit.ι gd.functor (U : cov.I₀)
  let p : gd.glued ⟶ T := gd.toBase
  have hpb : ∀ U : T.affineOpens, IsPullback (ploc U) (jP U) U.1.ι p :=
    fun U => gd.isPullback_natTrans_ι_toBase (U : cov.I₀)
  have hjOpen : ∀ U : T.affineOpens, IsOpenImmersion (jP U) := fun U =>
    MorphismProperty.of_isPullback (P := IsOpenImmersion) (hpb U) inferInstance
  have hjSurj : ∀ y : gd.glued, ∃ U x, (jP U).base x = y := fun y => by
    obtain ⟨U, hU, hy, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top (p.base y))
    let Ua : T.affineOpens := ⟨U, hU⟩
    have hmem : y ∈ Set.range (jP Ua).base := by
      have hpre : p.base ⁻¹' Set.range Ua.1.ι.base = Set.range (jP Ua).base :=
        gd.preimage_toBase_eq_range_ι (Ua : cov.I₀)
      rw [← hpre]; change p.base y ∈ Set.range Ua.1.ι.base; rwa [Scheme.Opens.range_ι]
    obtain ⟨x, hx⟩ := hmem
    exact ⟨Ua, x, hx⟩
  have hpEF : Etale p ∧ IsFinite p :=
    let _ := hjOpen
    isFinite_and_etale_of_affine_pullbacks p Ploc ploc hEt hFin jP (fun U => (hpb U).w) fun U => by
      have h1 := gd.toBase_preimage_eq_opensRange_ι (U : cov.I₀)
      have h2 : (U.1.ι).opensRange = U.1 := U.1.opensRange_ι
      exact (congrArg (p ⁻¹ᵁ ·) h2.symm).trans h1
  have hpEt : Etale p := hpEF.1
  have hpFin : IsFinite p := hpEF.2
  have hpSur : Surjective p := ⟨fun t => by
    obtain ⟨U, hU, ht, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top t)
    let Ua : T.affineOpens := ⟨U, hU⟩
    obtain ⟨x, hx⟩ := (hSur Ua).surj ⟨t, ht⟩
    refine ⟨(jP Ua).base x, ?_⟩
    have hw := congrFun (congrArg (fun m => m.base) (hpb Ua).w) x
    change (jP Ua ≫ p).base x = t
    rw [← hw]; exact congrArg Subtype.val hx⟩
  exact ⟨gd.glued, p, jP, hpb, hjOpen, hjSurj, hpEt, hpFin, hpSur,
    fun {U V} h => Limits.colimit.w gd.functor (@homOfLE T.affineOpens _ U V h)⟩

/-- Glue affine-local finite etale surjective representing schemes of a contravariant Zariski sheaf
on `Over T` into a single finite etale surjective `T`-scheme `p : P ⟶ T`! -/
private lemma glue_local_finite_etale_rep (T : Scheme.{0})
    (sec : ∀ {W : Scheme.{0}}, (W ⟶ T) → Type)
    (res : ∀ {W₁ W₂ : Scheme.{0}} (k : W₁ ⟶ W₂) (h : W₂ ⟶ T), sec h → sec (k ≫ h))
    (res_id : ∀ {W : Scheme.{0}} (h : W ⟶ T) (s : sec h), res (𝟙 W) h s ≍ s)
    (res_comp : ∀ {W₁ W₂ W₃ : Scheme.{0}} (k₁ : W₁ ⟶ W₂) (k₂ : W₂ ⟶ W₃) (h : W₃ ⟶ T)
      (s : sec h), res k₁ (k₂ ≫ h) (res k₂ h s) ≍ res (k₁ ≫ k₂) h s)
    (sheaf : ∀ {W : Scheme.{0}} (h : W ⟶ T) {ι : Type} (V : ι → Scheme.{0}) (v : ∀ i, V i ⟶ W),
      (∀ i, IsOpenImmersion (v i)) → (∀ w : W, ∃ i y, (v i).base y = w) →
      ∀ (si : ∀ i, sec (v i ≫ h)),
        (∀ (i j : ι) (Z : Scheme.{0}) (a : Z ⟶ V i) (b : Z ⟶ V j),
          a ≫ v i = b ≫ v j → res a (v i ≫ h) (si i) ≍ res b (v j ≫ h) (si j)) →
        ∃! s : sec h, ∀ i, res (v i) h s = si i)
    (loc : ∀ U : T.affineOpens,
      ∃ (R : CommRingCat.{0}) (p : Spec R ⟶ U.1.toScheme) (e : sec (p ≫ U.1.ι)),
        Etale p ∧ IsFinite p ∧ Surjective p ∧
        ∀ (W : Scheme.{0}) (q : W ⟶ U.1.toScheme) (s : sec (q ≫ U.1.ι)),
          ∃! g : W ⟶ Spec R, g ≫ p = q ∧ res g (p ≫ U.1.ι) e ≍ s) :
    ∃ (P : Scheme.{0}) (p : P ⟶ T) (e : sec p),
      Etale p ∧ IsFinite p ∧ Surjective p ∧
      ∀ (W : Scheme.{0}) (q : W ⟶ T) (s : sec q),
        ∃! g : W ⟶ P, g ≫ p = q ∧ res g p e ≍ s := by
  have res_heq : ∀ {W₁ W₂ : Scheme.{0}} {k₁ k₂ : W₁ ⟶ W₂} {h₁ h₂ : W₂ ⟶ T}
      {s₁ : sec h₁} {s₂ : sec h₂},
      k₁ = k₂ → h₁ = h₂ → s₁ ≍ s₂ → res k₁ h₁ s₁ ≍ res k₂ h₂ s₂ := by
    rintro _ _ _ _ _ _ _ _ rfl rfl h; cases h; rfl
  have heq_open : ∀ {W : Scheme.{0}} {h₁ h₂ : W ⟶ T} (eh : h₁ = h₂) (s₁ : sec h₁) (s₂ : sec h₂)
      {ι : Type} (V : ι → Scheme.{0}) (v : ∀ i, V i ⟶ W),
      (∀ i, IsOpenImmersion (v i)) → (∀ w : W, ∃ i y, (v i).base y = w) →
      (∀ i, res (v i) h₁ s₁ ≍ res (v i) h₂ s₂) → s₁ ≍ s₂ := by
    rintro W h _ rfl s₁ s₂ ι V v hvo hvs hloc
    suffices s₁ = s₂ from heq_of_eq this
    refine (sheaf h V v hvo hvs (fun i => res (v i) h s₁) (fun i j Z a b e =>
      (res_comp a (v i) h s₁).trans ((res_heq e rfl HEq.rfl).trans
        (res_comp b (v j) h s₁).symm))).unique (fun _ => rfl)
      (fun i => eq_of_heq (hloc i).symm)
  choose Rloc ploc eloc hEt hFin hSur hUniv using loc
  let Ploc : T.affineOpens → Scheme.{0} := fun U => Spec (Rloc U)
  have hUniq : ∀ (U : T.affineOpens) {W : Scheme.{0}} {g₁ g₂ : W ⟶ Ploc U},
      g₁ ≫ ploc U = g₂ ≫ ploc U →
      res g₁ (ploc U ≫ U.1.ι) (eloc U) ≍ res g₂ (ploc U ≫ U.1.ι) (eloc U) → g₁ = g₂ := by
    intro U W g₁ g₂ hp he
    refine (hUniv U _ (g₂ ≫ ploc U)
      (cast (congrArg sec (Category.assoc g₂ (ploc U) U.1.ι).symm)
        (res g₂ (ploc U ≫ U.1.ι) (eloc U)))).unique
      ⟨hp, he.trans (cast_heq _ _).symm⟩ ⟨rfl, (cast_heq _ _).symm⟩
  -- Transition morphisms `tr h : Ploc U ⟶ Ploc V` for `h : U.1 ≤ V.1`.
  have htr_ex : ∀ {U V : T.affineOpens} (h : U.1 ≤ V.1),
      ∃ g : Ploc U ⟶ Ploc V, g ≫ ploc V = ploc U ≫ T.homOfLE h ∧
        res g (ploc V ≫ V.1.ι) (eloc V) ≍ eloc U := fun {U V} h => by
    have heq : (ploc U ≫ T.homOfLE h) ≫ V.1.ι = ploc U ≫ U.1.ι := by
      rw [Category.assoc, T.homOfLE_ι]
    obtain ⟨g, ⟨hgp, hge⟩, _⟩ :=
      hUniv V _ (ploc U ≫ T.homOfLE h) (cast (congrArg sec heq.symm) (eloc U))
    exact ⟨g, hgp, hge.trans (cast_heq _ _)⟩
  choose tr htr_p htr_e using @htr_ex
  have htr_pi : ∀ {U V : T.affineOpens} (h : U.1 ≤ V.1),
      tr h ≫ ploc V ≫ V.1.ι = ploc U ≫ U.1.ι := fun h => by
    rw [← Category.assoc, htr_p h, Category.assoc, T.homOfLE_ι]
  have htr_id : ∀ U : T.affineOpens, tr (le_refl U.1) = 𝟙 (Ploc U) := fun U =>
    hUniq U (by simp [htr_p]) ((htr_e _).trans (res_id _ _).symm)
  have htr_comp : ∀ {U V W : T.affineOpens} (h₁ : U.1 ≤ V.1) (h₂ : V.1 ≤ W.1),
      tr (le_trans h₁ h₂) = tr h₁ ≫ tr h₂ := fun h₁ h₂ =>
    hUniq _ (by
      rw [htr_p, Category.assoc, htr_p, ← Category.assoc, htr_p, Category.assoc,
        T.homOfLE_homOfLE])
      ((htr_e _).trans ((htr_e h₁).symm.trans
        ((res_heq rfl (by rw [← Category.assoc (tr h₂), htr_p h₂, Category.assoc, T.homOfLE_ι])
          (htr_e h₂).symm).trans (res_comp (tr h₁) (tr h₂) _ _))))
  have htr_pb : ∀ {U V : T.affineOpens} (h : U.1 ≤ V.1),
      IsPullback (tr h) (ploc U) (ploc V) (T.homOfLE h) := fun {U V} h =>
    { w := htr_p h
      isLimit' := ⟨Limits.PullbackCone.IsLimit.mk (htr_p h)
        (fun s => (hUniv U _ s.snd (cast (congrArg sec (by
          rw [← T.homOfLE_ι h, ← Category.assoc s.snd, ← s.condition, Category.assoc]))
          (res s.fst (ploc V ≫ V.1.ι) (eloc V)))).choose)
        (fun s => by
          have hs := (hUniv U _ s.snd (cast (congrArg sec (by
            rw [← T.homOfLE_ι h, ← Category.assoc s.snd, ← s.condition, Category.assoc]))
            (res s.fst (ploc V ≫ V.1.ι) (eloc V)))).choose_spec.1
          refine hUniq V (by rw [Category.assoc, htr_p h, ← Category.assoc, hs.1, s.condition]) ?_
          exact (res_comp _ (tr h) _ _).symm.trans
            ((res_heq rfl (by rw [← Category.assoc (tr h), htr_p h, Category.assoc, T.homOfLE_ι])
              (htr_e h)).trans (hs.2.trans (cast_heq _ _))))
        (fun s => (hUniv U _ s.snd _).choose_spec.1.1)
        (fun s m hm1 hm2 => hUniq U
          (hm2.trans (hUniv U _ s.snd _).choose_spec.1.1.symm)
          ((res_heq rfl (by rw [← Category.assoc (tr h), htr_p h, Category.assoc, T.homOfLE_ι])
            (htr_e h).symm).trans ((res_comp m (tr h) _ _).trans
              ((res_heq hm1 rfl HEq.rfl).trans
                ((cast_heq _ _).symm.trans (hUniv U _ s.snd _).choose_spec.1.2.symm)))))⟩ }
  obtain ⟨P, p, jP, hpb, hjOpen, hjSurj, hpEt, hpFin, hpSur, hjw⟩ :=
    build_affine_relative_gluing T Ploc ploc hEt hFin hSur tr htr_p htr_id htr_comp htr_pb
  -- Universal section `eP : sec p` by gluing `eloc U` along `{jP U}`!
  obtain ⟨eP, heP, _⟩ := sheaf p Ploc jP hjOpen hjSurj
    (fun U => cast (congrArg sec (hpb U).w) (eloc U))
    (fun U V Z a b eab => by
      let idx := {A : T.affineOpens // A.1 ≤ U.1 ∧ A.1 ≤ V.1}
      let Vz : idx → Scheme.{0} := fun A => ((a ≫ jP U ≫ p) ⁻¹ᵁ A.1.1).toScheme
      let vz : ∀ A : idx, Vz A ⟶ Z := fun A => ((a ≫ jP U ≫ p) ⁻¹ᵁ A.1.1).ι
      have hvzS : ∀ z : Z, ∃ (A : idx) (y : Vz A), (vz A).base y = z := fun z => by
        let t : T := (a ≫ jP U ≫ p).base z
        have htU : t ∈ U.1 := by
          change (a ≫ jP U ≫ p).base z ∈ U.1; rw [← (hpb U).w]; exact ((a ≫ ploc U).base z).2
        have htV : t ∈ V.1 := by
          change ((a ≫ jP U) ≫ p).base z ∈ V.1; rw [eab, Category.assoc, ← (hpb V).w]
          exact ((b ≫ ploc V).base z).2
        obtain ⟨A, hA, htA, hAle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
          T.isBasis_affineOpens (show t ∈ U.1 ⊓ V.1 from ⟨htU, htV⟩)
        exact ⟨⟨⟨A, hA⟩, le_trans hAle inf_le_left, le_trans hAle inf_le_right⟩, ⟨z, htA⟩, rfl⟩
      refine heq_open (by rw [← Category.assoc a, eab, Category.assoc]) _ _
        Vz vz (fun _ => inferInstance) hvzS fun A => ?_
      let qA : Vz A ⟶ A.1.1.toScheme := IsOpenImmersion.lift A.1.1.ι (vz A ≫ a ≫ jP U ≫ p)
        (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨_, hz⟩, rfl⟩; exact hz)
      have hqA : qA ≫ A.1.1.ι = vz A ≫ a ≫ jP U ≫ p := IsOpenImmersion.lift_fac _ _ _
      let c : Vz A ⟶ Ploc A.1 :=
        (hpb A.1).lift qA (vz A ≫ a ≫ jP U) (by simp only [hqA, Category.assoc])
      have hcU : c ≫ tr A.2.1 = vz A ≫ a := (hpb U).hom_ext
        ((cancel_mono U.1.ι).mp (by
          calc (c ≫ tr A.2.1) ≫ ploc U ≫ U.1.ι
              = (c ≫ ploc A.1) ≫ A.1.1.ι := by rw [Category.assoc, htr_pi A.2.1, Category.assoc]
            _ = vz A ≫ a ≫ jP U ≫ p := by rw [IsPullback.lift_fst, hqA]
            _ = ((vz A ≫ a) ≫ ploc U) ≫ U.1.ι := by
                rw [← (hpb U).w]; simp only [Category.assoc]))
        (by rw [Category.assoc, hjw A.2.1, IsPullback.lift_snd, Category.assoc])
      have hcV : c ≫ tr A.2.2 = vz A ≫ b := (hpb V).hom_ext
        ((cancel_mono V.1.ι).mp (by
          calc (c ≫ tr A.2.2) ≫ ploc V ≫ V.1.ι
              = (c ≫ ploc A.1) ≫ A.1.1.ι := by rw [Category.assoc, htr_pi A.2.2, Category.assoc]
            _ = vz A ≫ (a ≫ jP U) ≫ p := by
                rw [IsPullback.lift_fst, hqA]; simp only [Category.assoc]
            _ = vz A ≫ b ≫ jP V ≫ p := by rw [eab, Category.assoc]
            _ = ((vz A ≫ b) ≫ ploc V) ≫ V.1.ι := by
                rw [← (hpb V).w]; simp only [Category.assoc]))
        (by rw [Category.assoc, hjw A.2.2, IsPullback.lift_snd]
            exact (congrArg (vz A ≫ ·) eab).trans (Category.assoc (vz A) b (jP V)).symm)
      have hL : res (vz A) _ (res a _ (cast (congrArg sec (hpb U).w) (eloc U))) ≍
          res c _ (eloc A.1) :=
        (res_comp (vz A) a _ _).trans ((res_heq hcU.symm (hpb U).w.symm (cast_heq _ _)).trans
          ((res_comp c (tr A.2.1) _ _).symm.trans
            (res_heq rfl (htr_pi A.2.1) (htr_e A.2.1))))
      have hR : res (vz A) _ (res b _ (cast (congrArg sec (hpb V).w) (eloc V))) ≍
          res c _ (eloc A.1) :=
        (res_comp (vz A) b _ _).trans ((res_heq hcV.symm (hpb V).w.symm (cast_heq _ _)).trans
          ((res_comp c (tr A.2.2) _ _).symm.trans
            (res_heq rfl (htr_pi A.2.2) (htr_e A.2.2))))
      exact hL.trans hR.symm)
  have hePh : ∀ U : T.affineOpens, res (jP U) p eP ≍ eloc U :=
    fun U => heq_of_eq (heP U) |>.trans (cast_heq _ _)
  clear heP
  -- Global universal property of `(P, p, eP)`!
  refine ⟨P, p, eP, hpEt, hpFin, hpSur, fun W q s => ?_⟩
  let Wcov : W.OpenCover := Scheme.Cover.mkOfCovers T.affineOpens (fun U => (q ⁻¹ᵁ U.1).toScheme)
    (fun U => (q ⁻¹ᵁ U.1).ι) (fun w => by
      obtain ⟨U, hU, h, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
        (TopologicalSpace.Opens.mem_top (q.base w))
      exact ⟨⟨U, hU⟩, ⟨w, h⟩, rfl⟩) (fun _ => inferInstance)
  let qU : ∀ U : T.affineOpens, (q ⁻¹ᵁ U.1).toScheme ⟶ U.1.toScheme := fun U =>
    IsOpenImmersion.lift U.1.ι ((q ⁻¹ᵁ U.1).ι ≫ q)
      (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨_, hw⟩, rfl⟩; exact hw)
  have hqU : ∀ U, qU U ≫ U.1.ι = (q ⁻¹ᵁ U.1).ι ≫ q := fun _ => IsOpenImmersion.lift_fac _ _ _
  have hgU_ex : ∀ U : T.affineOpens, ∃ g : (q ⁻¹ᵁ U.1).toScheme ⟶ Ploc U,
      g ≫ ploc U = qU U ∧ res g (ploc U ≫ U.1.ι) (eloc U) ≍ res (q ⁻¹ᵁ U.1).ι q s := fun U => by
    obtain ⟨g, ⟨hp', he'⟩, _⟩ := hUniv U _ (qU U) (cast (congrArg sec (hqU U).symm)
      (res (q ⁻¹ᵁ U.1).ι q s))
    exact ⟨g, hp', he'.trans (cast_heq _ _)⟩
  choose gU hgUp hgUe using hgU_ex
  have hgGlue : ∀ U V : Wcov.I₀,
      Limits.pullback.fst (Wcov.f U) (Wcov.f V) ≫ gU U ≫ jP U =
      Limits.pullback.snd (Wcov.f U) (Wcov.f V) ≫ gU V ≫ jP V := fun U V => by
    let Z := Limits.pullback (Wcov.f U) (Wcov.f V)
    let f1 : Z ⟶ (q ⁻¹ᵁ U.1).toScheme := Limits.pullback.fst (Wcov.f U) (Wcov.f V)
    let f2 : Z ⟶ (q ⁻¹ᵁ V.1).toScheme := Limits.pullback.snd (Wcov.f U) (Wcov.f V)
    have hf12 : f1 ≫ (q ⁻¹ᵁ U.1).ι = f2 ≫ (q ⁻¹ᵁ V.1).ι := Limits.pullback.condition
    let idx := {A : T.affineOpens // A.1 ≤ U.1 ∧ A.1 ≤ V.1}
    let Zcov : Z.OpenCover := Scheme.Cover.mkOfCovers idx
      (fun A => ((f1 ≫ (q ⁻¹ᵁ U.1).ι ≫ q) ⁻¹ᵁ A.1.1).toScheme)
      (fun A => ((f1 ≫ (q ⁻¹ᵁ U.1).ι ≫ q) ⁻¹ᵁ A.1.1).ι) (fun z => by
        let t : T := (f1 ≫ (q ⁻¹ᵁ U.1).ι ≫ q).base z
        have htU : t ∈ U.1 := (f1.base z).2
        have htV : t ∈ V.1 := by
          change ((f1 ≫ (q ⁻¹ᵁ U.1).ι) ≫ q).base z ∈ V.1; rw [hf12]; exact (f2.base z).2
        obtain ⟨A, hA, htA, hAle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
          T.isBasis_affineOpens (show t ∈ U.1 ⊓ V.1 from ⟨htU, htV⟩)
        exact ⟨⟨⟨A, hA⟩, le_trans hAle inf_le_left, le_trans hAle inf_le_right⟩, ⟨z, htA⟩, rfl⟩)
      (fun _ => inferInstance)
    refine Zcov.hom_ext _ _ fun A => ?_
    let A0 : idx := A
    let ιA : Zcov.X A ⟶ Z := Zcov.f A
    let ιWA : Zcov.X A ⟶ (q ⁻¹ᵁ A0.1.1).toScheme :=
      IsOpenImmersion.lift (q ⁻¹ᵁ A0.1.1).ι (ιA ≫ f1 ≫ (q ⁻¹ᵁ U.1).ι)
        (by rw [Scheme.Opens.range_ι]; rintro _ ⟨⟨_, hz⟩, rfl⟩; exact hz)
    have hιWA : ιWA ≫ (q ⁻¹ᵁ A0.1.1).ι = ιA ≫ f1 ≫ (q ⁻¹ᵁ U.1).ι :=
      IsOpenImmersion.lift_fac _ _ _
    have hside : ∀ (B : T.affineOpens) (hAB : A0.1.1 ≤ B.1) (fB : Z ⟶ (q ⁻¹ᵁ B.1).toScheme)
        (hιB : ιWA ≫ (q ⁻¹ᵁ A0.1.1).ι = ιA ≫ fB ≫ (q ⁻¹ᵁ B.1).ι),
        (ιWA ≫ gU A0.1) ≫ tr hAB = (ιA ≫ fB) ≫ gU B := fun B hAB fB hιB =>
      hUniq B ((cancel_mono B.1.ι).mp (by
        calc ((ιWA ≫ gU A0.1) ≫ tr hAB) ≫ ploc B ≫ B.1.ι
            = ιWA ≫ gU A0.1 ≫ (tr hAB ≫ ploc B) ≫ B.1.ι := by simp only [Category.assoc]
          _ = (ιWA ≫ (gU A0.1 ≫ ploc A0.1) ≫ A0.1.1.ι) := by
              rw [htr_p, Category.assoc, T.homOfLE_ι]; simp only [Category.assoc]
          _ = (ιWA ≫ (q ⁻¹ᵁ A0.1.1).ι) ≫ q := by rw [hgUp, hqU, Category.assoc]
          _ = ιA ≫ fB ≫ (gU B ≫ ploc B) ≫ B.1.ι := by
              rw [hιB, hgUp, hqU]; simp only [Category.assoc]
          _ = ((ιA ≫ fB) ≫ gU B) ≫ ploc B ≫ B.1.ι := by simp only [Category.assoc]))
        ((res_comp (ιWA ≫ gU A0.1) (tr hAB) _ _).symm.trans
          ((res_heq rfl (htr_pi _)
            (htr_e hAB)).trans ((res_comp ιWA (gU A0.1) _ _).symm.trans
              ((res_heq rfl (by rw [← Category.assoc (gU A0.1), hgUp, hqU]) (hgUe A0.1)).trans
                ((res_comp ιWA _ q s).trans
                  ((res_heq (hιB.trans (Category.assoc _ _ _).symm) rfl HEq.rfl).trans
                    ((res_comp (ιA ≫ fB) _ q s).symm.trans
                      ((res_heq rfl
                        (by rw [← hqU, ← hgUp, Category.assoc (gU B)]) (hgUe B).symm).trans
                        (res_comp (ιA ≫ fB) (gU B) _ _)))))))))
    have h1 := hside U A0.2.1 f1 hιWA
    have h2 := hside V A0.2.2 f2 (hιWA.trans (congrArg (ιA ≫ ·) hf12))
    change ιA ≫ f1 ≫ gU U ≫ jP U = ιA ≫ f2 ≫ gU V ≫ jP V
    calc ιA ≫ f1 ≫ gU U ≫ jP U
        = ((ιA ≫ f1) ≫ gU U) ≫ jP U := by simp only [Category.assoc]
      _ = (ιWA ≫ gU A0.1) ≫ tr A0.2.1 ≫ jP U := by rw [← h1, Category.assoc]
      _ = (ιWA ≫ gU A0.1) ≫ tr A0.2.2 ≫ jP V := by rw [hjw A0.2.1, hjw A0.2.2]
      _ = ((ιA ≫ f2) ≫ gU V) ≫ jP V := by rw [← Category.assoc, h2]
      _ = ιA ≫ f2 ≫ gU V ≫ jP V := by simp only [Category.assoc]
  let g : W ⟶ P := Wcov.glueMorphisms (fun U => gU U ≫ jP U) hgGlue
  have hgfac : ∀ U : Wcov.I₀, Wcov.f U ≫ g = gU U ≫ jP U :=
    fun U => Wcov.ι_glueMorphisms _ hgGlue U
  have hgp : g ≫ p = q := Wcov.hom_ext _ _ fun U =>
    ((Category.assoc (Wcov.f U) g p).symm.trans
      (congrArg (· ≫ p) (hgfac U))).trans
      ((Category.assoc (gU U) (jP U) p).trans
        ((congrArg (gU U ≫ ·) (hpb U).w.symm).trans
          ((Category.assoc (gU U) (ploc U) _).symm.trans
            ((congrArg (· ≫ _) (hgUp U)).trans (hqU U)))))
  have hge : res g p eP ≍ s :=
    heq_open hgp _ _ Wcov.X Wcov.f (fun _ => inferInstance)
      (fun w => by
        obtain ⟨U, hU, hw, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
          (TopologicalSpace.Opens.mem_top (q.base w))
        exact ⟨⟨U, hU⟩, ⟨w, hw⟩, rfl⟩)
      fun U => (res_comp (Wcov.f U) g p eP).trans
        ((res_heq (hgfac U) rfl HEq.rfl).trans ((res_comp (gU U) (jP U) p eP).symm.trans
          ((res_heq rfl (hpb U).w.symm (hePh U)).trans (hgUe U))))
  refine ⟨g, ⟨hgp, hge⟩, fun g' ⟨hg'p, hg'e⟩ => Wcov.hom_ext _ _ fun U => ?_⟩
  rw [hgfac U]
  let g'U : (q ⁻¹ᵁ U.1).toScheme ⟶ Ploc U :=
    (hpb U).lift (qU U) (Wcov.f U ≫ g') (by
      change qU U ≫ U.1.ι = (q ⁻¹ᵁ U.1).ι ≫ g' ≫ p; rw [hqU U, hg'p])
  have hg'Uj : g'U ≫ jP U = Wcov.f U ≫ g' := IsPullback.lift_snd _ _ _ _
  have hg'Up : g'U ≫ ploc U = qU U := IsPullback.lift_fst _ _ _ _
  have hgg : g'U = gU U := hUniq U (hg'Up.trans (hgUp U).symm)
    ((res_heq rfl (hpb U).w (hePh U).symm).trans ((res_comp g'U (jP U) p eP).trans
      ((res_heq hg'Uj rfl HEq.rfl).trans ((res_comp (Wcov.f U) g' p eP).symm.trans
        ((res_heq rfl hg'p hg'e).trans (hgUe U).symm)))))
  rw [← hg'Uj, hgg]

/-- The base point `Spec ℂ` as a `ℂ`-scheme. -/
private noncomputable def ptC : ComplexScheme := Over.mk (𝟙 BaseScheme)

/-- Unique point of `BaseScheme = Spec ℂ`. -/
private noncomputable def basePt : BaseScheme :=
  (⊥ : PrimeSpectrum ℂ)

private lemma baseScheme_subsingleton : Subsingleton BaseScheme := by
  change Subsingleton (PrimeSpectrum ℂ)
  infer_instance

/-- Weak Hilbert Nullstellensatz over `ℂ`: every nontrivial finite-type `ℂ`-algebra admits a
`ℂ`-algebra homomorphism to `ℂ`. -/
private lemma exists_algHom_to_complex {B : Type} [CommRing B] [Algebra ℂ B]
    [Nontrivial B] [Algebra.FiniteType ℂ B] :
    Nonempty (B →ₐ[ℂ] ℂ) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let _ : Ideal.IsMaximal m := hm
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  have _ : Module.Finite ℂ (B ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ m)
  have hbij : Function.Bijective (algebraMap ℂ (B ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : ℂ ≃ₐ[ℂ] B ⧸ m := AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ m)) hbij
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)⟩

/-- Every nonempty `ℂ`-scheme locally of finite type over `Spec ℂ` admits a `ℂ`-point `ptC ⟶ Z`. -/
private lemma exists_complex_point (Z : ComplexScheme) [LocallyOfFiniteType Z.hom]
    [hne : Nonempty Z.left] :
    Nonempty (ptC ⟶ Z) := by
  obtain ⟨z⟩ := hne
  obtain ⟨U, hUaff, hzU, _⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.left.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top z)
  let Uo : Z.left.Opens := U
  change IsAffineOpen Uo at hUaff
  let R : CommRingCat.{0} := Γ(Z.left, Uo)
  let _ : Algebra ℂ R :=
    ((Z.left.presheaf.map (homOfLE (le_top : Uo ≤ ⊤)).op).hom.comp
      (Z.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)).toAlgebra
  have hneU : Nonempty U := ⟨⟨z, hzU⟩⟩
  have hneSpec : Nonempty (Spec R) := Nonempty.map hUaff.isoSpec.hom.base hneU
  have _ : Nontrivial R :=
    (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mp hneSpec
  have hmap : Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
      hUaff.fromSpec ≫ Z.hom := by
    have h1 : CommRingCat.ofHom (algebraMap ℂ R) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ Z.hom.appTop ≫
          Z.left.presheaf.map (homOfLE (le_top : Uo ≤ ⊤)).op := rfl
    have hfr : Spec.map (Z.left.presheaf.map (homOfLE (le_top : Uo ≤ ⊤)).op) =
        hUaff.fromSpec ≫ Z.left.toSpecΓ := by
      have ht := Scheme.toSpecΓ_naturality hUaff.fromSpec
      have happ : hUaff.fromSpec.appTop =
          Z.left.presheaf.map (homOfLE (le_top : Uo ≤ ⊤)).op ≫ (Scheme.ΓSpecIso R).inv := by
        exact IsAffineOpen.fromSpec_app_of_le hUaff ⊤ (le_top : Uo ≤ ⊤)
      rw [happ, Spec.map_comp, ← Category.assoc] at ht
      have htri : (Spec R).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso R).inv = 𝟙 (Spec R) :=
        ΓSpec.adjunction.right_triangle_components (Opposite.op R)
      rw [htri, Category.id_comp] at ht
      exact ht.symm
    calc Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
        = (Spec.map (Z.left.presheaf.map (homOfLE (le_top : Uo ≤ ⊤)).op) ≫
            Spec.map Z.hom.appTop) ≫
            Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
          rw [h1, Spec.map_comp, Spec.map_comp, Category.assoc]
      _ = hUaff.fromSpec ≫ (Z.left.toSpecΓ ≫ Spec.map Z.hom.appTop) ≫
            Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
          simp only [hfr, Category.assoc]
      _ = hUaff.fromSpec ≫ Z.hom ≫
            (BaseScheme.toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv) := by
          rw [← Scheme.toSpecΓ_naturality, Category.assoc]
      _ = hUaff.fromSpec ≫ Z.hom := by
          have htri : BaseScheme.toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv =
              𝟙 BaseScheme :=
            ΓSpec.adjunction.right_triangle_components (Opposite.op (CommRingCat.of ℂ))
          rw [htri, Category.comp_id]
  have hLFT : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) := by
    rw [hmap]; infer_instance
  have hFT : Algebra.FiniteType ℂ R := by
    rw [← RingHom.finiteType_algebraMap]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hLFT
  have _ : Algebra.FiniteType ℂ R := hFT
  obtain ⟨φ⟩ := exists_algHom_to_complex (B := R)
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hUaff.fromSpec) ?_⟩
  dsimp [ptC]
  rw [Category.assoc, ← hmap, ← Spec.map_comp]
  have hcomp : CommRingCat.ofHom (algebraMap ℂ R) ≫ CommRingCat.ofHom φ.toRingHom =
      𝟙 (CommRingCat.of ℂ) := by
    ext c; exact φ.commutes c
  change Spec.map (CommRingCat.ofHom (algebraMap ℂ R) ≫ CommRingCat.ofHom φ.toRingHom) =
    𝟙 BaseScheme
  rw [hcomp, Spec.map_id]

/-- If `P : ComplexScheme` is finite over `Spec ℂ`, then `P.left` is finite and every singleton in
`P.left` is closed. -/
private lemma finite_and_t1_of_isFinite_over_C (P : ComplexScheme) [IsFinite P.hom] :
    Finite P.left ∧ T1Space P.left := by
  have _ : IsAffine P.left := isAffine_of_isAffineHom P.hom
  let A : CommRingCat.{0} := Γ(P.left, ⊤)
  let φ : CommRingCat.of ℂ ⟶ A := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ P.hom.appTop
  let _ : Algebra ℂ A := φ.hom.toAlgebra
  have hfin_app : P.hom.appTop.hom.Finite :=
    IsFinite.finite_app (f := P.hom) ⊤ (isAffineOpen_top BaseScheme)
  have hfin_iso : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.Finite :=
    RingHom.Finite.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm.surjective
  have hfinφ : φ.hom.Finite := RingHom.Finite.comp hfin_app hfin_iso
  have _ : Module.Finite ℂ A := RingHom.finite_algebraMap.mp hfinφ
  have _ : IsArtinianRing A :=
    ⟨InvImage.wf (fun I : Ideal A => I.restrictScalars ℂ) (inferInstance : IsArtinian ℂ A).wf⟩
  have hfinSpec : Finite (PrimeSpectrum A) := inferInstance
  have ht1Spec : T1Space (PrimeSpectrum A) := ⟨fun q => by
    have hm : q.asIdeal.IsMaximal := inferInstance
    have hset : ({q} : Set (PrimeSpectrum A)) = PrimeSpectrum.zeroLocus (q.asIdeal : Set A) :=
      Set.ext fun x => ⟨by rintro rfl _ ha; exact ha,
        fun hx => PrimeSpectrum.ext (hm.eq_of_le x.isPrime.ne_top hx).symm⟩
    rw [hset]; exact PrimeSpectrum.isClosed_zeroLocus _⟩
  let homeo : P.left ≃ₜ PrimeSpectrum A :=
    TopCat.homeoOfIso (Scheme.forgetToTop.mapIso P.left.isoSpec)
  exact ⟨Finite.of_equiv (PrimeSpectrum A) homeo.toEquiv.symm,
    homeo.symm.t1Space⟩

/-- Constant-orbit rigidity: if `G = Spec D` is a connected affine `ℂ`-scheme whose coordinate ring
`D` is an integral domain, `Y` is a finite `T₁` `ℂ`-scheme, `y₀ : ptC ⟶ Y` is a `ℂ`-point,
`e₁ : ptC ⟶ G` is a `ℂ`-point, and `orb : G ⟶ Y` satisfies `e₁ ≫ orb = y₀`, then
`orb = Over.homMk G.hom rfl ≫ y₀`! -/
private lemma orbit_eq_const_of_domain {D : Type} [CommRing D] [Algebra ℂ D] [IsDomain D]
    (Y : ComplexScheme) (hFin : Finite Y.left) (hT1 : T1Space Y.left)
    (y₀ : ptC ⟶ Y)
    (e₁ : ptC ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ D))))
    (orb : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ D))) ⟶ Y)
    (he₁ : e₁ ≫ orb = y₀) :
    orb =
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap ℂ D))) (Category.comp_id _) ≫ y₀ := by
  let G : ComplexScheme := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ D)))
  let πG : G ⟶ ptC := Over.homMk G.hom (Category.comp_id _)
  have _ : Finite Y.left := hFin
  have _ : T1Space Y.left := hT1
  have _ : DiscreteTopology Y.left := Finite.instDiscreteTopology
  have _ : ConnectedSpace G.left := by
    change ConnectedSpace (PrimeSpectrum D); infer_instance
  let ypt : Y.left := y₀.left.base basePt
  have hconst : ∀ g : G.left, orb.left.base g = ypt := by
    intro g
    have hg0 : orb.left.base (e₁.left.base basePt) = ypt :=
      congrArg (fun m : ptC ⟶ Y => m.left.base basePt) he₁
    exact (isPreconnected_univ.constant (Y := Y.left) orb.left.continuous.continuousOn
      (Set.mem_univ g) (Set.mem_univ (e₁.left.base basePt))).trans hg0
  have hconst2 : ∀ g : G.left, (πG ≫ y₀).left.base g = ypt := by
    intro g
    change y₀.left.base (πG.left.base g) = y₀.left.base basePt
    exact congrArg y₀.left.base (@Subsingleton.elim BaseScheme baseScheme_subsingleton _ _)
  -- Factor both `orb.left` and `(πG ≫ y₀).left` through an affine open `U ⊆ Y.left` around `ypt`!
  obtain ⟨U, hUaff, hyU, _⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.left.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top ypt)
  let Uy : Y.left.Opens := U
  change IsAffineOpen Uy at hUaff
  have hrg1 : Set.range orb.left.base ⊆ (Uy : Set Y.left) := by
    rintro _ ⟨g, rfl⟩; rw [hconst g]; exact hyU
  have hrg2 : Set.range y₀.left.base ⊆ (Uy : Set Y.left) := by
    rintro _ ⟨p, rfl⟩
    have hp : p = basePt := @Subsingleton.elim BaseScheme baseScheme_subsingleton _ _
    rw [hp]; exact hyU
  let f₁ : G.left ⟶ Spec Γ(Y.left, Uy) :=
    IsOpenImmersion.lift Uy.ι orb.left (by rwa [Scheme.Opens.range_ι]) ≫
    hUaff.isoSpec.hom
  let f₀ : BaseScheme ⟶ Spec Γ(Y.left, Uy) :=
    IsOpenImmersion.lift Uy.ι y₀.left (by rwa [Scheme.Opens.range_ι]) ≫ hUaff.isoSpec.hom
  have hf₁ : f₁ ≫ hUaff.isoSpec.inv ≫ Uy.ι = orb.left := by
    dsimp [f₁]; change _ ≫ (hUaff.isoSpec.hom ≫ hUaff.isoSpec.inv) ≫ Uy.ι = _
    rw [Iso.hom_inv_id, Category.id_comp, IsOpenImmersion.lift_fac]
  have hf₀ : f₀ ≫ hUaff.isoSpec.inv ≫ Uy.ι = y₀.left := by
    have hfac : IsOpenImmersion.lift Uy.ι y₀.left (by rwa [Scheme.Opens.range_ι]) ≫ Uy.ι =
        y₀.left := IsOpenImmersion.lift_fac _ _ _
    dsimp [f₀]
    have hi : hUaff.isoSpec.hom ≫ hUaff.isoSpec.inv ≫ Uy.ι = Uy.ι :=
      Iso.hom_inv_id_assoc hUaff.isoSpec Uy.ι
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi).trans hfac)
  suffices hfeq : f₁ = G.hom ≫ f₀ by
    ext1
    change orb.left = G.hom ≫ y₀.left
    rw [← hf₁, hfeq, Category.assoc, hf₀]
  -- Reduce `f₁ = G.hom ≫ f₀` to equality of ring homs `Γ(Y.left, Uy) ⟶ CommRingCat.of D`!
  let R : CommRingCat.{0} := Γ(Y.left, Uy)
  obtain ⟨ψ₁, hψ₁⟩ := Spec.map_surjective f₁
  obtain ⟨ψ₀, hψ₀⟩ := Spec.map_surjective f₀
  rw [← hψ₁, ← hψ₀]
  change Spec.map ψ₁ = Spec.map (CommRingCat.ofHom (algebraMap ℂ D)) ≫ Spec.map ψ₀
  rw [← Spec.map_comp]
  congr 1
  -- Establish `ℂ`-algebra compatibility and kernel equality via the generic point `(⊥ : Spec D)`!
  have hconst_f1 : ∀ q : PrimeSpectrum D,
      PrimeSpectrum.comap ψ₁.hom q = PrimeSpectrum.comap ψ₀.hom basePt := by
    intro q
    apply (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso hUaff.isoSpec.symm)).injective
    apply Subtype.val_injective
    have h1 : Uy.ι.base (hUaff.isoSpec.inv.base ((Spec.map ψ₁).base q)) = orb.left.base q := by
      rw [hψ₁]; exact congrFun (congrArg (fun m => m.base) hf₁) q
    have h2 : Uy.ι.base (hUaff.isoSpec.inv.base ((Spec.map ψ₀).base basePt)) = ypt := by
      rw [hψ₀]; exact congrFun (congrArg (fun m => m.base) hf₀) basePt
    exact h1.trans ((hconst q).trans h2.symm)
  have hker : ∀ r : R, ψ₀.hom r = 0 → ψ₁.hom r = 0 := by
    intro r hr
    have hbot := hconst_f1 (⊥ : PrimeSpectrum D)
    have hmem : r ∈ (PrimeSpectrum.comap ψ₀.hom basePt).asIdeal := hr
    rw [← hbot] at hmem
    exact hmem
  let cMap : CommRingCat.of ℂ ⟶ R :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (hUaff.isoSpec.inv ≫ Uy.ι ≫ Y.hom).appTop ≫
      (Scheme.ΓSpecIso R).hom
  have hα : ∀ {E : CommRingCat.{0}} (ψ : R ⟶ E) (α : CommRingCat.of ℂ ⟶ E),
      Spec.map ψ ≫ hUaff.isoSpec.inv ≫ Uy.ι ≫ Y.hom = Spec.map α →
      ∀ c : ℂ, ψ.hom (cMap.hom c) = α.hom c := by
    intro E ψ α h c
    have htop := congrArg (fun m => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ m.appTop ≫
      (Scheme.ΓSpecIso E).hom) h
    have hrhs : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (Spec.map α).appTop ≫
        (Scheme.ΓSpecIso E).hom = α := by
      rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality α, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have hlhs : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        (Spec.map ψ ≫ hUaff.isoSpec.inv ≫ Uy.ι ≫ Y.hom).appTop ≫
        (Scheme.ΓSpecIso E).hom = cMap ≫ ψ := by
      rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc,
        Scheme.ΓSpecIso_naturality ψ]
      simp only [Category.assoc]
    rw [hlhs, hrhs] at htop
    exact congrArg (fun k => k.hom c) htop
  have hw1 : Spec.map ψ₁ ≫ hUaff.isoSpec.inv ≫ Uy.ι ≫ Y.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ D)) := by
    rw [hψ₁, ← Category.assoc (hUaff.isoSpec.inv), ← Category.assoc f₁, hf₁]
    exact Over.w orb
  have hw0 : Spec.map ψ₀ ≫ hUaff.isoSpec.inv ≫ Uy.ι ≫ Y.hom =
      Spec.map (𝟙 (CommRingCat.of ℂ)) := by
    rw [hψ₀, Spec.map_id, ← Category.assoc (hUaff.isoSpec.inv), ← Category.assoc f₀, hf₀]
    exact Over.w y₀
  ext r
  let s : R := cMap.hom (ψ₀.hom r)
  have hsub : ψ₀.hom (r - s) = 0 := by
    rw [map_sub, hα ψ₀ (𝟙 (CommRingCat.of ℂ)) hw0 (ψ₀.hom r)]; exact sub_self _
  have h10 : ψ₁.hom (r - s) = 0 := hker (r - s) hsub
  rw [map_sub, sub_eq_zero] at h10
  exact h10.trans (hα ψ₁ (CommRingCat.ofHom (algebraMap ℂ D)) hw1 (ψ₀.hom r))

/-
Section 5: The Deligne-Mumford stack `B μ₂` over `Spec ℂ`, its affine & global finite-etale
representability, the linear algebraic group `𝔾_m = GL_{1,ℂ}`, the Kummer action of `𝔾_m` on
`B μ₂`, and the disproof of equivariant Chow's lemma (`OMA.disproof`).
-/

/-- Sections of `μ₂` over a scheme `W`: global functions `ζ ∈ Γ(W, ⊤)` with `ζ ^ 2 = 1`. -/
private def Mu2Sec (W : Scheme.{0}) : Type :=
  {ζ : Γ(W, ⊤) // ζ ^ 2 = 1}

private noncomputable def mu2One (W : Scheme.{0}) : Mu2Sec W :=
  ⟨1, one_pow 2⟩

private noncomputable def mu2Mul {W : Scheme.{0}} (a b : Mu2Sec W) : Mu2Sec W :=
  ⟨a.1 * b.1, by rw [mul_pow, a.2, b.2, one_mul]⟩

private lemma mu2Mul_assoc {W : Scheme.{0}} (a b c : Mu2Sec W) :
    mu2Mul (mu2Mul a b) c = mu2Mul a (mu2Mul b c) :=
  Subtype.ext (mul_assoc a.1 b.1 c.1)

private lemma mu2One_mul {W : Scheme.{0}} (a : Mu2Sec W) : mu2Mul (mu2One W) a = a :=
  Subtype.ext (one_mul a.1)

private lemma mu2Mul_one {W : Scheme.{0}} (a : Mu2Sec W) : mu2Mul a (mu2One W) = a :=
  Subtype.ext (mul_one a.1)

private lemma mu2Mul_comm {W : Scheme.{0}} (a b : Mu2Sec W) : mu2Mul a b = mu2Mul b a :=
  Subtype.ext (mul_comm a.1 b.1)

private lemma mu2Mul_self {W : Scheme.{0}} (a : Mu2Sec W) : mu2Mul a a = mu2One W :=
  Subtype.ext ((sq a.1).symm.trans a.2)

private noncomputable def mu2Map {W₁ W₂ : Scheme.{0}} (k : W₁ ⟶ W₂) (a : Mu2Sec W₂) : Mu2Sec W₁ :=
  ⟨k.appTop.hom a.1, by rw [← map_pow, a.2, map_one]⟩

private lemma mu2Map_id {W : Scheme.{0}} (a : Mu2Sec W) : mu2Map (𝟙 W) a = a :=
  Subtype.ext (by
    change (Scheme.Hom.appTop (𝟙 W)).hom a.1 = a.1
    rw [Scheme.Hom.id_appTop]; rfl)

private lemma mu2Map_comp {W₁ W₂ W₃ : Scheme.{0}} (k₁ : W₁ ⟶ W₂) (k₂ : W₂ ⟶ W₃)
    (a : Mu2Sec W₃) : mu2Map (k₁ ≫ k₂) a = mu2Map k₁ (mu2Map k₂ a) :=
  Subtype.ext (by
    change (Scheme.Hom.appTop (k₁ ≫ k₂)).hom a.1 = k₁.appTop.hom (k₂.appTop.hom a.1)
    rw [Scheme.Hom.comp_appTop]; rfl)

private lemma mu2Map_one {W₁ W₂ : Scheme.{0}} (k : W₁ ⟶ W₂) :
    mu2Map k (mu2One W₂) = mu2One W₁ :=
  Subtype.ext (map_one k.appTop.hom)

private lemma mu2Map_mul {W₁ W₂ : Scheme.{0}} (k : W₁ ⟶ W₂) (a b : Mu2Sec W₂) :
    mu2Map k (mu2Mul a b) = mu2Mul (mu2Map k a) (mu2Map k b) :=
  Subtype.ext (map_mul k.appTop.hom a.1 b.1)

private lemma mu2Sec_sheaf {W : Scheme.{0}} {ι : Type} (V : ι → Scheme.{0}) (v : ∀ i, V i ⟶ W)
    (hEt : ∀ i, Etale (v i)) (hSurj : ∀ w : W, ∃ i y, (v i).base y = w)
    (si : ∀ i, Mu2Sec (V i))
    (hcomp : ∀ (i j : ι) (Z : Scheme.{0}) (a : Z ⟶ V i) (b : Z ⟶ V j),
      a ≫ v i = b ≫ v j → mu2Map a (si i) = mu2Map b (si j)) :
    ∃! s : Mu2Sec W, ∀ i, mu2Map (v i) s = si i := by
  obtain ⟨s₀, hs₀, huniq⟩ := globalSec_sheaf_of_etale V v hEt hSurj (fun i => (si i).1)
    (fun i j Z a b e => congrArg Subtype.val (hcomp i j Z a b e))
  have hsq : s₀ ^ 2 = 1 :=
    (globalSec_sheaf_of_etale V v hEt hSurj (fun _ => 1)
      (fun _ _ _ a b _ => by rw [map_one, map_one])).unique
      (fun i => by rw [map_pow, hs₀ i, (si i).2]) (fun i => map_one (v i).appTop.hom)
  exact ⟨⟨s₀, hsq⟩, fun i => Subtype.ext (hs₀ i),
    fun s hs => Subtype.ext (huniq s.1 fun i => congrArg Subtype.val (hs i))⟩

/-- An etale `μ₂`-torsor on `Over T` for a scheme `T`. -/
private structure Mu2Torsor (T : Scheme.{0}) : Type 1 where
  sec : ∀ {W : Scheme.{0}}, (W ⟶ T) → Type
  res : ∀ {W₁ W₂ : Scheme.{0}} (k : W₁ ⟶ W₂) (h : W₂ ⟶ T), sec h → sec (k ≫ h)
  act : ∀ {W : Scheme.{0}} (h : W ⟶ T), Mu2Sec W → sec h → sec h
  res_id : ∀ {W : Scheme.{0}} (h : W ⟶ T) (s : sec h), res (𝟙 W) h s ≍ s
  res_comp : ∀ {W₁ W₂ W₃ : Scheme.{0}} (k₁ : W₁ ⟶ W₂) (k₂ : W₂ ⟶ W₃) (h : W₃ ⟶ T)
    (s : sec h), res k₁ (k₂ ≫ h) (res k₂ h s) ≍ res (k₁ ≫ k₂) h s
  one_act : ∀ {W : Scheme.{0}} (h : W ⟶ T) (s : sec h), act h (mu2One W) s = s
  mul_act : ∀ {W : Scheme.{0}} (h : W ⟶ T) (a b : Mu2Sec W) (s : sec h),
    act h (mu2Mul a b) s = act h a (act h b s)
  res_act : ∀ {W₁ W₂ : Scheme.{0}} (k : W₁ ⟶ W₂) (h : W₂ ⟶ T) (a : Mu2Sec W₂) (s : sec h),
    res k h (act h a s) = act (k ≫ h) (mu2Map k a) (res k h s)
  free_trans : ∀ {W : Scheme.{0}} (h : W ⟶ T) (x y : sec h),
    ∃! ζ : Mu2Sec W, act h ζ x = y
  sheaf : ∀ {W : Scheme.{0}} (h : W ⟶ T) {ι : Type} (V : ι → Scheme.{0}) (v : ∀ i, V i ⟶ W),
    (∀ i, Etale (v i)) → (∀ w : W, ∃ i y, (v i).base y = w) →
    ∀ (si : ∀ i, sec (v i ≫ h)),
      (∀ (i j : ι) (Z : Scheme.{0}) (a : Z ⟶ V i) (b : Z ⟶ V j),
        a ≫ v i = b ≫ v j → res a (v i ≫ h) (si i) ≍ res b (v j ≫ h) (si j)) →
      ∃! s : sec h, ∀ i, res (v i) h s = si i
  loc_nonempty : ∀ t : T, ∃ (U : Scheme.{0}) (u : U ⟶ T) (y : U),
    Etale u ∧ u.base y = t ∧ Nonempty (sec u)

/-- Cast a section of `F : Mu2Torsor T` along an equality of structure morphisms. -/
private def secCast {T W : Scheme.{0}} (F : Mu2Torsor T) {h₁ h₂ : W ⟶ T} (e : h₁ = h₂)
    (s : F.sec h₁) : F.sec h₂ :=
  cast (congrArg F.sec e) s

private lemma secCast_heq {T W : Scheme.{0}} (F : Mu2Torsor T) {h₁ h₂ : W ⟶ T} (e : h₁ = h₂)
    (s : F.sec h₁) : secCast F e s ≍ s := by
  subst e; rfl

private lemma secCast_eq_iff {T W : Scheme.{0}} (F : Mu2Torsor T) {h₁ h₂ : W ⟶ T} (e : h₁ = h₂)
    (s₁ : F.sec h₁) (s₂ : F.sec h₂) : secCast F e s₁ = s₂ ↔ s₁ ≍ s₂ := by
  subst e; exact ⟨heq_of_eq, eq_of_heq⟩

private lemma secCast_act {T W : Scheme.{0}} (F : Mu2Torsor T) {h₁ h₂ : W ⟶ T} (e : h₁ = h₂)
    (a : Mu2Sec W) (s : F.sec h₁) : secCast F e (F.act h₁ a s) = F.act h₂ a (secCast F e s) := by
  subst e; rfl

private lemma mu2_res_heq {T W₁ W₂ : Scheme.{0}} (F : Mu2Torsor T) {k₁ k₂ : W₁ ⟶ W₂}
    {h₁ h₂ : W₂ ⟶ T} {s₁ : F.sec h₁} {s₂ : F.sec h₂}
    (ek : k₁ = k₂) (eh : h₁ = h₂) (es : s₁ ≍ s₂) :
    F.res k₁ h₁ s₁ ≍ F.res k₂ h₂ s₂ := by
  subst ek; subst eh; cases es; rfl

private lemma mu2_act_heq {T W : Scheme.{0}} (F : Mu2Torsor T) {h₁ h₂ : W ⟶ T}
    {a₁ a₂ : Mu2Sec W} {s₁ : F.sec h₁} {s₂ : F.sec h₂}
    (eh : h₁ = h₂) (ea : a₁ = a₂) (es : s₁ ≍ s₂) :
    F.act h₁ a₁ s₁ ≍ F.act h₂ a₂ s₂ := by
  subst eh; subst ea; cases es; rfl

/-- Restriction along `k : W₁ ⟶ W₂` combined with an equality `k ≫ h₂ = h₁`. -/
private def resEq {T W₁ W₂ : Scheme.{0}} (F : Mu2Torsor T) (k : W₁ ⟶ W₂) {h₂ : W₂ ⟶ T}
    {h₁ : W₁ ⟶ T} (e : k ≫ h₂ = h₁) (s : F.sec h₂) : F.sec h₁ :=
  secCast F e (F.res k h₂ s)

private lemma resEq_heq {T W₁ W₂ : Scheme.{0}} (F : Mu2Torsor T) (k : W₁ ⟶ W₂) {h₂ : W₂ ⟶ T}
    {h₁ : W₁ ⟶ T} (e : k ≫ h₂ = h₁) (s : F.sec h₂) : resEq F k e s ≍ F.res k h₂ s :=
  secCast_heq F e _

private lemma resEq_id {T W : Scheme.{0}} (F : Mu2Torsor T) {h : W ⟶ T} (s : F.sec h) :
    resEq F (𝟙 W) (Category.id_comp h) s = s :=
  eq_of_heq ((resEq_heq F _ _ s).trans (F.res_id h s))

private lemma resEq_comp {T W₁ W₂ W₃ : Scheme.{0}} (F : Mu2Torsor T) (k₁ : W₁ ⟶ W₂)
    (k₂ : W₂ ⟶ W₃) {h₃ : W₃ ⟶ T} {h₂ : W₂ ⟶ T} {h₁ : W₁ ⟶ T}
    (e₂ : k₂ ≫ h₃ = h₂) (e₁ : k₁ ≫ h₂ = h₁) (s : F.sec h₃) :
    resEq F k₁ e₁ (resEq F k₂ e₂ s) =
      resEq F (k₁ ≫ k₂) ((Category.assoc k₁ k₂ h₃).trans ((congrArg (k₁ ≫ ·) e₂).trans e₁)) s :=
  eq_of_heq <| (resEq_heq F k₁ e₁ _).trans <|
    (mu2_res_heq F rfl e₂.symm (resEq_heq F k₂ e₂ s)).trans <|
    (F.res_comp k₁ k₂ h₃ s).trans (resEq_heq F (k₁ ≫ k₂) _ s).symm

private lemma resEq_act {T W₁ W₂ : Scheme.{0}} (F : Mu2Torsor T) (k : W₁ ⟶ W₂) {h₂ : W₂ ⟶ T}
    {h₁ : W₁ ⟶ T} (e : k ≫ h₂ = h₁) (a : Mu2Sec W₂) (s : F.sec h₂) :
    resEq F k e (F.act h₂ a s) = F.act h₁ (mu2Map k a) (resEq F k e s) := by
  dsimp [resEq]; rw [F.res_act, secCast_act]

private lemma mu2_sec_locality {T W : Scheme.{0}} (F : Mu2Torsor T) {h : W ⟶ T}
    {ι : Type} (V : ι → Scheme.{0}) (v : ∀ i, V i ⟶ W)
    (hEt : ∀ i, Etale (v i)) (hSurj : ∀ w : W, ∃ i y, (v i).base y = w)
    {s₁ s₂ : F.sec h} (hloc : ∀ i, F.res (v i) h s₁ = F.res (v i) h s₂) : s₁ = s₂ :=
  (F.sheaf h V v hEt hSurj (fun i => F.res (v i) h s₁) (fun i j _ a b e =>
    (F.res_comp a (v i) h s₁).trans ((mu2_res_heq F e rfl HEq.rfl).trans
      (F.res_comp b (v j) h s₁).symm))).unique (fun _ => rfl) (fun i => (hloc i).symm)

/-- Pullback an etale cover `{u i : U i ⟶ T}` along `h : W ⟶ T`. -/
private lemma pullback_etale_cover {W T : Scheme.{0}} (h : W ⟶ T) {ι : Type}
    (U : ι → Scheme.{0}) (u : ∀ i, U i ⟶ T)
    (hEt : ∀ i, Etale (u i)) (hSurj : ∀ t : T, ∃ i y, (u i).base y = t) :
    (∀ i, Etale (Limits.pullback.fst h (u i))) ∧
      ∀ w : W, ∃ (i : ι) (z : ↑(Limits.pullback h (u i))),
        (Limits.pullback.fst h (u i)).base z = w :=
  ⟨fun i => have _ := hEt i; inferInstance, fun w => by
    obtain ⟨i, y, hy⟩ := hSurj (h.base w)
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback w y hy.symm
    exact ⟨i, z, hz⟩⟩

/-- Large morphism type between two `μ₂`-torsors over `T` (shown `Small.{0}` below). -/
private structure Mu2Hom {T : Scheme.{0}} (F G : Mu2Torsor T) : Type 1 where
  app : ∀ {W : Scheme.{0}} (h : W ⟶ T), F.sec h → G.sec h
  natural : ∀ {W₁ W₂ : Scheme.{0}} (k : W₁ ⟶ W₂) (h : W₂ ⟶ T) (s : F.sec h),
    app (k ≫ h) (F.res k h s) = G.res k h (app h s)
  equivar : ∀ {W : Scheme.{0}} (h : W ⟶ T) (a : Mu2Sec W) (s : F.sec h),
    app h (F.act h a s) = G.act h a (app h s)

private lemma mu2Hom_ext {T : Scheme.{0}} {F G : Mu2Torsor T} {α β : Mu2Hom F G}
    (h : ∀ {W : Scheme.{0}} (f : W ⟶ T) (s : F.sec f), α.app f s = β.app f s) : α = β := by
  cases α; cases β; congr; funext W f s; exact h f s

private lemma mu2Hom_secCast {T W : Scheme.{0}} {F G : Mu2Torsor T} (α : Mu2Hom F G)
    {h₁ h₂ : W ⟶ T} (e : h₁ = h₂) (s : F.sec h₁) :
    α.app h₂ (secCast F e s) = secCast G e (α.app h₁ s) := by
  subst e; rfl

private lemma mu2Hom_resEq {T W₁ W₂ : Scheme.{0}} {F G : Mu2Torsor T} (α : Mu2Hom F G)
    (k : W₁ ⟶ W₂) {h₂ : W₂ ⟶ T} {h₁ : W₁ ⟶ T} (e : k ≫ h₂ = h₁) (s : F.sec h₂) :
    α.app h₁ (resEq F k e s) = resEq G k e (α.app h₂ s) := by
  dsimp [resEq]; rw [mu2Hom_secCast, α.natural]

private def mu2HomId {T : Scheme.{0}} (F : Mu2Torsor T) : Mu2Hom F F where
  app := fun _ s => s
  natural := fun _ _ _ => rfl
  equivar := fun _ _ _ => rfl

private def mu2HomComp {T : Scheme.{0}} {F G H : Mu2Torsor T} (α : Mu2Hom F G)
    (β : Mu2Hom G H) : Mu2Hom F H where
  app := fun h s => β.app h (α.app h s)
  natural := fun k h s => by rw [α.natural, β.natural]
  equivar := fun h a s => by rw [α.equivar, β.equivar]

/-- Every morphism of `μ₂`-torsors is uniquely invertible at every stage. -/
private lemma mu2Hom_bijective {T W : Scheme.{0}} {F G : Mu2Torsor T} (α : Mu2Hom F G)
    (h : W ⟶ T) (y : G.sec h) : ∃! x : F.sec h, α.app h x = y := by
  have hinj : ∀ {Z : Scheme.{0}} (q : Z ⟶ T) {x₁ x₂ : F.sec q},
      α.app q x₁ = α.app q x₂ → x₁ = x₂ := fun {Z} q {x₁ x₂} heq => by
    obtain ⟨ζ, hζ, _⟩ := F.free_trans q x₁ x₂
    have h1 : G.act q ζ (α.app q x₁) = G.act q (mu2One Z) (α.app q x₁) := by
      rw [← α.equivar, hζ, G.one_act, heq]
    have hζ1 : ζ = mu2One Z := (G.free_trans q (α.app q x₁) _).unique h1 rfl
    rw [← hζ, hζ1, F.one_act]
  choose U u pt hEt hpt hne using F.loc_nonempty
  have hcov := pullback_etale_cover h U u hEt (fun t => ⟨t, pt t, hpt t⟩)
  let V : T → Scheme.{0} := fun t => Limits.pullback h (u t)
  let v : ∀ t : T, V t ⟶ W := fun t => Limits.pullback.fst h (u t)
  have hloc : ∀ t : T, ∃ x : F.sec (v t ≫ h), α.app (v t ≫ h) x = G.res (v t) h y := fun t => by
    let x₀ : F.sec (v t ≫ h) :=
      resEq F (Limits.pullback.snd h (u t)) (Limits.pullback.condition.symm) (hne t).some
    obtain ⟨ζ, hζ, _⟩ := G.free_trans (v t ≫ h) (α.app (v t ≫ h) x₀) (G.res (v t) h y)
    exact ⟨F.act (v t ≫ h) ζ x₀, by rw [α.equivar, hζ]⟩
  choose xi hxi using hloc
  obtain ⟨x, hx, _⟩ := F.sheaf h V v hcov.1 hcov.2 xi fun i j Z a b e => by
    have h1 : α.app (a ≫ v i ≫ h) (F.res a (v i ≫ h) (xi i)) =
        G.res a (v i ≫ h) (G.res (v i) h y) := by rw [α.natural, hxi i]
    have h2 : α.app (b ≫ v j ≫ h) (F.res b (v j ≫ h) (xi j)) =
        G.res b (v j ≫ h) (G.res (v j) h y) := by rw [α.natural, hxi j]
    have he' : a ≫ v i ≫ h = b ≫ v j ≫ h := by
      rw [← Category.assoc, e, Category.assoc]
    have hG : G.res a (v i ≫ h) (G.res (v i) h y) ≍ G.res b (v j ≫ h) (G.res (v j) h y) :=
      (G.res_comp a (v i) h y).trans ((mu2_res_heq G e rfl HEq.rfl).trans
        (G.res_comp b (v j) h y).symm)
    rw [← secCast_eq_iff F he']
    apply hinj (b ≫ v j ≫ h)
    rw [mu2Hom_secCast, h1, h2]
    exact (secCast_eq_iff G he' _ _).mpr hG
  refine ⟨x, ?_, fun x' hx' => hinj h (hx'.trans ?_)⟩
  · refine mu2_sec_locality G V v hcov.1 hcov.2 fun t => ?_
    rw [← α.natural, hx t, hxi t]
  · refine (mu2_sec_locality G V v hcov.1 hcov.2 fun t => ?_).symm
    rw [← α.natural, hx t, hxi t]

private noncomputable def mu2HomInv {T : Scheme.{0}} {F G : Mu2Torsor T} (α : Mu2Hom F G) :
    Mu2Hom G F where
  app := fun h y => (mu2Hom_bijective α h y).choose
  natural := fun k h y => ((mu2Hom_bijective α (k ≫ h) (G.res k h y)).choose_spec.2
    (F.res k h (mu2Hom_bijective α h y).choose)
    ((α.natural k h _).trans (congrArg (G.res k h) (mu2Hom_bijective α h y).choose_spec.1))).symm
  equivar := fun h a y => ((mu2Hom_bijective α h (G.act h a y)).choose_spec.2
    (F.act h a (mu2Hom_bijective α h y).choose)
    ((α.equivar h a _).trans (congrArg (G.act h a) (mu2Hom_bijective α h y).choose_spec.1))).symm

private lemma mu2Hom_comp_inv {T : Scheme.{0}} {F G : Mu2Torsor T} (α : Mu2Hom F G) :
    mu2HomComp α (mu2HomInv α) = mu2HomId F :=
  mu2Hom_ext fun h x => ((mu2Hom_bijective α h (α.app h x)).choose_spec.2 x rfl).symm

private lemma mu2Hom_inv_comp {T : Scheme.{0}} {F G : Mu2Torsor T} (α : Mu2Hom F G) :
    mu2HomComp (mu2HomInv α) α = mu2HomId G :=
  mu2Hom_ext fun h y => (mu2Hom_bijective α h y).choose_spec.1

/-- Locality for `Mu2Hom` over any etale cover. -/
private lemma mu2Hom_eq_of_cover {T : Scheme.{0}} {F G : Mu2Torsor T} {ι : Type}
    (U : ι → Scheme.{0}) (u : ∀ i, U i ⟶ T)
    (hEt : ∀ i, Etale (u i)) (hSurj : ∀ t : T, ∃ i y, (u i).base y = t)
    {α β : Mu2Hom F G}
    (h : ∀ (i : ι) {W : Scheme.{0}} (p : W ⟶ U i) (s : F.sec (p ≫ u i)),
      α.app (p ≫ u i) s = β.app (p ≫ u i) s) : α = β :=
  mu2Hom_ext fun {W} f s => by
    have hcov := pullback_etale_cover f U u hEt hSurj
    refine mu2_sec_locality G _ _ hcov.1 hcov.2 fun i => ?_
    rw [← α.natural, ← β.natural]
    have e : Limits.pullback.fst f (u i) ≫ f = Limits.pullback.snd f (u i) ≫ u i :=
      Limits.pullback.condition
    have hc : secCast G e (α.app _ (F.res (Limits.pullback.fst f (u i)) f s)) =
        secCast G e (β.app _ (F.res (Limits.pullback.fst f (u i)) f s)) := by
      rw [← mu2Hom_secCast α e, ← mu2Hom_secCast β e, h i]
    exact eq_of_heq ((secCast_heq G e _).symm.trans ((heq_of_eq hc).trans (secCast_heq G e _)))

/-- `Mu2Hom F G` is `Small.{0}`: a morphism is determined by its transition elements on a common
`T`-indexed trivializing etale cover. -/
private lemma mu2Hom_small {T : Scheme.{0}} (F G : Mu2Torsor T) : Small.{0} (Mu2Hom F G) := by
  choose U₁ u₁ y₁ hEt₁ hy₁ hne₁ using F.loc_nonempty
  choose U₂ u₂ y₂ hEt₂ hy₂ hne₂ using G.loc_nonempty
  let V : T → Scheme.{0} := fun t => Limits.pullback (u₁ t) (u₂ t)
  let v : ∀ t : T, V t ⟶ T := fun t => Limits.pullback.fst (u₁ t) (u₂ t) ≫ u₁ t
  have hvEt : ∀ t : T, Etale (v t) := fun t => by
    have _ := hEt₁ t; have _ := hEt₂ t; dsimp [v]; infer_instance
  have hvSurj : ∀ t : T, ∃ (i : T) (z : V i), (v i).base z = t := fun t => by
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback (y₁ t) (y₂ t)
      ((hy₁ t).trans (hy₂ t).symm)
    exact ⟨t, z, by
      change (u₁ t).base ((Limits.pullback.fst (u₁ t) (u₂ t)).base z) = t; rw [hz, hy₁]⟩
  let xF : ∀ t : T, F.sec (v t) := fun t => F.res _ (u₁ t) (hne₁ t).some
  let xG : ∀ t : T, G.sec (v t) := fun t =>
    resEq G (Limits.pullback.snd (u₁ t) (u₂ t)) Limits.pullback.condition.symm (hne₂ t).some
  let enc : Mu2Hom F G → ∀ t : T, Mu2Sec (V t) :=
    fun α t => (G.free_trans (v t) (xG t) (α.app (v t) (xF t))).choose
  refine small_of_injective (f := enc) fun α β henc => ?_
  refine mu2Hom_eq_of_cover V v hvEt hvSurj fun t {W} p s => ?_
  have hαβ : α.app (v t) (xF t) = β.app (v t) (xF t) := by
    have h1 := (G.free_trans (v t) (xG t) (α.app (v t) (xF t))).choose_spec.1
    have h2 := (G.free_trans (v t) (xG t) (β.app (v t) (xF t))).choose_spec.1
    have he : enc α t = enc β t := congrFun henc t
    exact h1.symm.trans ((congrArg (fun a => G.act (v t) a (xG t)) he).trans h2)
  obtain ⟨ζ, rfl, _⟩ := F.free_trans (p ≫ v t) (F.res p (v t) (xF t)) s
  rw [α.equivar, β.equivar, α.natural, β.natural, hαβ]

/-- Strict pullback of a `μ₂`-torsor along `f : T₁ ⟶ T₂`. -/
private noncomputable def pullMu2 {T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₂) (F : Mu2Torsor T₂) :
    Mu2Torsor T₁ where
  sec := fun h => F.sec (h ≫ f)
  res := fun k h s => secCast F (Category.assoc k h f).symm (F.res k (h ≫ f) s)
  act := fun h a s => F.act (h ≫ f) a s
  res_id := fun h s => (secCast_heq F _ _).trans (F.res_id (h ≫ f) s)
  res_comp := fun k₁ k₂ h s =>
    (secCast_heq F _ _).trans <|
      (mu2_res_heq F rfl (Category.assoc k₂ h f) (secCast_heq F _ _)).trans <|
      (F.res_comp k₁ k₂ (h ≫ f) s).trans (secCast_heq F _ _).symm
  one_act := fun h s => F.one_act (h ≫ f) s
  mul_act := fun h a b s => F.mul_act (h ≫ f) a b s
  res_act := fun k h a s => by rw [F.res_act, secCast_act]
  free_trans := fun h x y => F.free_trans (h ≫ f) x y
  sheaf := fun {W} h {ι} V v hEt hSurj si hcomp => by
    let si' : ∀ i, F.sec (v i ≫ h ≫ f) := fun i => secCast F (Category.assoc (v i) h f) (si i)
    obtain ⟨s, hs, huniq⟩ := F.sheaf (h ≫ f) V v hEt hSurj si' fun i j Z a b e => by
      have hi : F.res a (v i ≫ h ≫ f) (si' i) ≍
          secCast F (Category.assoc a (v i ≫ h) f).symm (F.res a ((v i ≫ h) ≫ f) (si i)) :=
        (mu2_res_heq F rfl (Category.assoc (v i) h f).symm (secCast_heq F _ _)).trans
          (secCast_heq F _ _).symm
      have hj : F.res b (v j ≫ h ≫ f) (si' j) ≍
          secCast F (Category.assoc b (v j ≫ h) f).symm (F.res b ((v j ≫ h) ≫ f) (si j)) :=
        (mu2_res_heq F rfl (Category.assoc (v j) h f).symm (secCast_heq F _ _)).trans
          (secCast_heq F _ _).symm
      exact hi.trans ((hcomp i j Z a b e).trans hj.symm)
    refine ⟨s, fun i => eq_of_heq <| (secCast_heq F (Category.assoc (v i) h f).symm _).trans <|
        (heq_of_eq (hs i)).trans (secCast_heq F (Category.assoc (v i) h f) (si i)),
      fun s' hs' => huniq s' fun i => eq_of_heq <|
        (secCast_heq F (Category.assoc (v i) h f).symm _).symm.trans <|
        (heq_of_eq (hs' i)).trans (secCast_heq F (Category.assoc (v i) h f) (si i)).symm⟩
  loc_nonempty := fun t => by
    obtain ⟨U, u, y, hEt, hy, ⟨s₀⟩⟩ := F.loc_nonempty (f.base t)
    have _ := hEt
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback t y hy.symm
    exact ⟨Limits.pullback f u, Limits.pullback.fst f u, z, inferInstance, hz,
      ⟨resEq F (Limits.pullback.snd f u) Limits.pullback.condition.symm s₀⟩⟩

private def pullMu2Hom {T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₂) {F G : Mu2Torsor T₂}
    (α : Mu2Hom F G) : Mu2Hom (pullMu2 f F) (pullMu2 f G) where
  app := fun h s => α.app (h ≫ f) s
  natural := fun k h s =>
    (mu2Hom_secCast α (Category.assoc k h f).symm (F.res k (h ≫ f) s)).trans
      (congrArg (secCast G (Category.assoc k h f).symm) (α.natural k (h ≫ f) s))
  equivar := fun h a s => α.equivar (h ≫ f) a s

/-- Gluing helper for `Mu2Hom` along an etale cover. -/
private lemma mu2Hom_glue_exists {T : Scheme.{0}} {F G : Mu2Torsor T} {ι : Type}
    (U : ι → Scheme.{0}) (u : ∀ i, U i ⟶ T)
    (hEt : ∀ i, Etale (u i)) (hSurj : ∀ t : T, ∃ i y, (u i).base y = t)
    (αi : ∀ i, Mu2Hom (pullMu2 (u i) F) (pullMu2 (u i) G))
    (hcomp : ∀ (i j : ι) (Z : Scheme.{0}) (p₁ : Z ⟶ U i) (p₂ : Z ⟶ U j)
      (e : p₁ ≫ u i = p₂ ≫ u j) (s : F.sec (p₁ ≫ u i)),
      secCast G e ((αi i).app p₁ s) = (αi j).app p₂ (secCast F e s)) :
    ∃ β : Mu2Hom F G, ∀ i, pullMu2Hom (u i) β = αi i := by
  have hex : ∀ {W : Scheme.{0}} (h : W ⟶ T) (s : F.sec h),
      ∃! y : G.sec h, ∀ i : ι,
        G.res (Limits.pullback.fst h (u i)) h y =
          secCast G Limits.pullback.condition.symm
            ((αi i).app (Limits.pullback.snd h (u i))
              (resEq F (Limits.pullback.fst h (u i)) Limits.pullback.condition s)) :=
    fun {W} h s => by
      have hcov := pullback_etale_cover h U u hEt hSurj
      refine G.sheaf h _ _ hcov.1 hcov.2 _ fun i j Z a b e => ?_
      let p₁ : Z ⟶ U i := a ≫ Limits.pullback.snd h (u i)
      let p₂ : Z ⟶ U j := b ≫ Limits.pullback.snd h (u j)
      have e₁ : a ≫ Limits.pullback.fst h (u i) ≫ h = p₁ ≫ u i := by
        simp only [p₁, Category.assoc, Limits.pullback.condition]
      have e₂ : b ≫ Limits.pullback.fst h (u j) ≫ h = p₂ ≫ u j := by
        simp only [p₂, Category.assoc, Limits.pullback.condition]
      have ep : p₁ ≫ u i = p₂ ≫ u j := e₁.symm.trans
        ((by rw [← Category.assoc, e, Category.assoc] :
          a ≫ Limits.pullback.fst h (u i) ≫ h = b ≫ Limits.pullback.fst h (u j) ≫ h).trans e₂)
      have hside : ∀ (l : ι) (c : Z ⟶ Limits.pullback h (u l)),
          G.res c _ (secCast G Limits.pullback.condition.symm
            ((αi l).app (Limits.pullback.snd h (u l))
              (resEq F (Limits.pullback.fst h (u l)) Limits.pullback.condition s))) ≍
          (αi l).app (c ≫ Limits.pullback.snd h (u l))
            (resEq F (c ≫ Limits.pullback.fst h (u l))
              (by simp only [Category.assoc, Limits.pullback.condition]) s) := fun l c => by
        have hnat := (αi l).natural c (Limits.pullback.snd h (u l))
          (resEq F (Limits.pullback.fst h (u l)) Limits.pullback.condition s)
        have harg : (pullMu2 (u l) F).res c (Limits.pullback.snd h (u l))
            (resEq F (Limits.pullback.fst h (u l)) Limits.pullback.condition s) =
            resEq F (c ≫ Limits.pullback.fst h (u l))
              (by simp only [Category.assoc, Limits.pullback.condition]) s :=
          eq_of_heq <| (secCast_heq F (Category.assoc c _ (u l)).symm _).trans <|
            (mu2_res_heq F rfl Limits.pullback.condition.symm (resEq_heq F _ _ s)).trans <|
            (F.res_comp c _ h s).trans (resEq_heq F _ _ s).symm
        rw [harg] at hnat
        exact (mu2_res_heq G rfl Limits.pullback.condition (secCast_heq G _ _)).trans
          ((secCast_heq G (Category.assoc c _ (u l)).symm _).symm.trans (heq_of_eq hnat.symm))
      have hM : (αi i).app p₁ (resEq F (a ≫ Limits.pullback.fst h (u i))
            (by rw [Category.assoc]; exact e₁) s) ≍
          (αi j).app p₂ (resEq F (b ≫ Limits.pullback.fst h (u j))
            (by rw [Category.assoc]; exact e₂) s) := by
        have hfc := hcomp i j Z p₁ p₂ ep (resEq F (a ≫ Limits.pullback.fst h (u i))
          (by rw [Category.assoc]; exact e₁) s)
        have hs' : secCast F ep (resEq F (a ≫ Limits.pullback.fst h (u i))
            (by rw [Category.assoc]; exact e₁) s) =
            resEq F (b ≫ Limits.pullback.fst h (u j))
              (by rw [Category.assoc]; exact e₂) s :=
          eq_of_heq <| (secCast_heq F ep _).trans <| (resEq_heq F _ _ s).trans <|
            (mu2_res_heq F e rfl HEq.rfl).trans (resEq_heq F _ _ s).symm
        rw [hs'] at hfc
        exact (secCast_heq G ep _).symm.trans (heq_of_eq hfc)
      exact (hside i a).trans (hM.trans (hside j b).symm)
  let β : Mu2Hom F G :=
    { app := fun h s => (hex h s).choose
      natural := fun {W₁ W₂} k h s => by
        symm
        refine (hex (k ≫ h) (F.res k h s)).choose_spec.2 (G.res k h (hex h s).choose) fun i => ?_
        let m : Limits.pullback (k ≫ h) (u i) ⟶ Limits.pullback h (u i) :=
          Limits.pullback.lift (Limits.pullback.fst (k ≫ h) (u i) ≫ k)
            (Limits.pullback.snd (k ≫ h) (u i)) (by simp [Limits.pullback.condition])
        have hm1 : m ≫ Limits.pullback.fst h (u i) = Limits.pullback.fst (k ≫ h) (u i) ≫ k :=
          Limits.pullback.lift_fst _ _ _
        have hm2 : m ≫ Limits.pullback.snd h (u i) = Limits.pullback.snd (k ≫ h) (u i) :=
          Limits.pullback.lift_snd _ _ _
        have hsp := congrArg (G.res m _) ((hex h s).choose_spec.1 i)
        have hL : G.res (Limits.pullback.fst (k ≫ h) (u i)) (k ≫ h)
            (G.res k h (hex h s).choose) ≍
            G.res m _ (G.res (Limits.pullback.fst h (u i)) h (hex h s).choose) :=
          (G.res_comp _ k h _).trans ((mu2_res_heq G hm1.symm rfl HEq.rfl).trans
            (G.res_comp m _ h _).symm)
        have hnat := (αi i).natural m (Limits.pullback.snd h (u i))
          (resEq F (Limits.pullback.fst h (u i)) Limits.pullback.condition s)
        have hR : G.res m _ (secCast G Limits.pullback.condition.symm
            ((αi i).app (Limits.pullback.snd h (u i))
              (resEq F (Limits.pullback.fst h (u i)) Limits.pullback.condition s))) ≍
            secCast G Limits.pullback.condition.symm
              ((αi i).app (Limits.pullback.snd (k ≫ h) (u i))
                (resEq F (Limits.pullback.fst (k ≫ h) (u i)) Limits.pullback.condition
                  (F.res k h s))) := by
          refine (mu2_res_heq G rfl Limits.pullback.condition (secCast_heq G _ _)).trans ?_
          refine (secCast_heq G (Category.assoc m _ (u i)).symm _).symm.trans
            ((heq_of_eq hnat.symm).trans ?_)
          refine HEq.trans ?_ (secCast_heq G Limits.pullback.condition.symm _).symm
          have hs' : (pullMu2 (u i) F).res m (Limits.pullback.snd h (u i))
              (resEq F (Limits.pullback.fst h (u i)) Limits.pullback.condition s) ≍
              resEq F (Limits.pullback.fst (k ≫ h) (u i)) Limits.pullback.condition
                (F.res k h s) :=
            (secCast_heq F (Category.assoc m _ (u i)).symm _).trans <|
              (mu2_res_heq F rfl Limits.pullback.condition.symm (resEq_heq F _ _ s)).trans <|
              (F.res_comp m _ h s).trans <| (mu2_res_heq F hm1 rfl HEq.rfl).trans <|
              (F.res_comp _ k h s).symm.trans (resEq_heq F _ _ _).symm
          have happ_heq : ∀ (q₁ q₂ : Limits.pullback (k ≫ h) (u i) ⟶ U i) (eq : q₁ = q₂)
              (s₁ : F.sec (q₁ ≫ u i)) (s₂ : F.sec (q₂ ≫ u i)),
              s₁ ≍ s₂ → (αi i).app q₁ s₁ ≍ (αi i).app q₂ s₂ := by
            rintro _ _ rfl _ _ hs; cases hs; rfl
          exact happ_heq _ _ hm2 _ _ hs'
        exact eq_of_heq (hL.trans ((heq_of_eq hsp).trans hR))
      equivar := fun {W} h a s => by
        symm
        refine (hex h (F.act h a s)).choose_spec.2 (G.act h a (hex h s).choose) fun i => ?_
        rw [G.res_act, (hex h s).choose_spec.1]
        refine (secCast_act G (Limits.pullback.condition (f := h) (g := u i)).symm
          (mu2Map _ a) _).symm.trans (congrArg (secCast G _) ?_)
        have hra := resEq_act F (Limits.pullback.fst h (u i))
          (Limits.pullback.condition (f := h) (g := u i)) a s
        exact ((αi i).equivar (Limits.pullback.snd h (u i)) _ _).symm.trans
          (congrArg ((αi i).app (Limits.pullback.snd h (u i))) hra.symm) }
  refine ⟨β, fun i => mu2Hom_ext fun {W} p s => ?_⟩
  let l : W ⟶ Limits.pullback (p ≫ u i) (u i) :=
    Limits.pullback.lift (𝟙 W) p (Category.id_comp _)
  have hl1 : l ≫ Limits.pullback.fst (p ≫ u i) (u i) = 𝟙 W := Limits.pullback.lift_fst _ _ _
  have hl2 : l ≫ Limits.pullback.snd (p ≫ u i) (u i) = p := Limits.pullback.lift_snd _ _ _
  have hsp := congrArg (G.res l _) ((hex (p ≫ u i) s).choose_spec.1 i)
  have hL : G.res l _ (G.res _ _ (hex (p ≫ u i) s).choose) ≍ (hex (p ≫ u i) s).choose :=
    (G.res_comp l _ _ _).trans ((mu2_res_heq G hl1 rfl HEq.rfl).trans (G.res_id _ _))
  have hnat := (αi i).natural l (Limits.pullback.snd (p ≫ u i) (u i))
    (resEq F (Limits.pullback.fst (p ≫ u i) (u i)) Limits.pullback.condition s)
  have hR : G.res l _ (secCast G Limits.pullback.condition.symm
      ((αi i).app (Limits.pullback.snd (p ≫ u i) (u i))
        (resEq F (Limits.pullback.fst (p ≫ u i) (u i)) Limits.pullback.condition s))) ≍
      (αi i).app p s := by
    refine (mu2_res_heq G rfl Limits.pullback.condition (secCast_heq G _ _)).trans ?_
    refine (secCast_heq G (Category.assoc l _ (u i)).symm _).symm.trans
      ((heq_of_eq hnat.symm).trans ?_)
    have h2 : (pullMu2 (u i) F).res l (Limits.pullback.snd (p ≫ u i) (u i))
        (resEq F (Limits.pullback.fst (p ≫ u i) (u i)) Limits.pullback.condition s) ≍ s :=
      (secCast_heq F (Category.assoc l _ (u i)).symm _).trans <|
        (mu2_res_heq F rfl Limits.pullback.condition.symm (resEq_heq F _ _ s)).trans <|
        (F.res_comp l _ _ s).trans ((mu2_res_heq F hl1 rfl HEq.rfl).trans (F.res_id _ s))
    have happ_heq : ∀ (q₁ q₂ : W ⟶ U i) (eq : q₁ = q₂)
        (s₁ : F.sec (q₁ ≫ u i)) (s₂ : F.sec (q₂ ≫ u i)),
        s₁ ≍ s₂ → (αi i).app q₁ s₁ ≍ (αi i).app q₂ s₂ := by
      rintro _ _ rfl _ _ hs; cases hs; rfl
    exact happ_heq _ _ hl2 _ _ h2
  exact eq_of_heq (hL.symm.trans ((heq_of_eq hsp).trans hR))

/-- Action of `a : Mu2Sec T` on `α : Mu2Hom F G`. -/
private noncomputable def mu2HomAct {T : Scheme.{0}} {F G : Mu2Torsor T} (a : Mu2Sec T)
    (α : Mu2Hom F G) : Mu2Hom F G where
  app := fun h s => G.act h (mu2Map h a) (α.app h s)
  natural := fun k h s => by rw [α.natural, G.res_act, ← mu2Map_comp]
  equivar := fun h b s => by
    rw [α.equivar, ← G.mul_act, mu2Mul_comm, G.mul_act]

private lemma mu2Hom_free_trans {T : Scheme.{0}} {F G : Mu2Torsor T} (α β : Mu2Hom F G) :
    ∃! a : Mu2Sec T, mu2HomAct a α = β := by
  choose U u y hEt hy hne using F.loc_nonempty
  have hSurj : ∀ t : T, ∃ i z, (u i).base z = t := fun t => ⟨t, y t, hy t⟩
  let s₀ : ∀ t : T, F.sec (u t) := fun t => (hne t).some
  let ai : ∀ t : T, Mu2Sec (U t) :=
    fun t => (G.free_trans (u t) (α.app (u t) (s₀ t)) (β.app (u t) (s₀ t))).choose
  have hai : ∀ t : T, G.act (u t) (ai t) (α.app (u t) (s₀ t)) = β.app (u t) (s₀ t) :=
    fun t => (G.free_trans (u t) (α.app (u t) (s₀ t)) (β.app (u t) (s₀ t))).choose_spec.1
  have hai_all : ∀ (t : T) {Z : Scheme.{0}} (p : Z ⟶ U t) (s : F.sec (p ≫ u t)),
      G.act (p ≫ u t) (mu2Map p (ai t)) (α.app (p ≫ u t) s) = β.app (p ≫ u t) s :=
    fun t {Z} p s => by
      obtain ⟨ζ, rfl, _⟩ := F.free_trans (p ≫ u t) (F.res p (u t) (s₀ t)) s
      rw [α.equivar, β.equivar, α.natural, β.natural, ← G.mul_act, mu2Mul_comm, G.mul_act,
        ← G.res_act, hai t]
  obtain ⟨a, ha, huniq⟩ := mu2Sec_sheaf U u hEt hSurj ai fun i j Z p₁ p₂ e => by
    let x : F.sec (p₁ ≫ u i) := F.res p₁ (u i) (s₀ i)
    apply (G.free_trans (p₁ ≫ u i) (α.app (p₁ ≫ u i) x) (β.app (p₁ ≫ u i) x)).unique
    · exact hai_all i p₁ x
    · have hj := hai_all j p₂ (secCast F e x)
      rw [mu2Hom_secCast, mu2Hom_secCast, ← secCast_act] at hj
      exact eq_of_heq ((secCast_heq G e _).symm.trans ((heq_of_eq hj).trans (secCast_heq G e _)))
  refine ⟨a, ?_, fun a' ha' => huniq a' fun t => ?_⟩
  · refine mu2Hom_eq_of_cover U u hEt hSurj fun t {Z} p s => ?_
    change G.act (p ≫ u t) (mu2Map (p ≫ u t) a) (α.app (p ≫ u t) s) = β.app (p ≫ u t) s
    rw [mu2Map_comp, ha t]; exact hai_all t p s
  · apply (G.free_trans (u t) (α.app (u t) (s₀ t)) (β.app (u t) (s₀ t))).unique
    · have hc := congrArg (fun m => m.app (u t) (s₀ t)) ha'
      exact hc
    · exact hai t

/-- The trivial `μ₂`-torsor over `T`. -/
private noncomputable def trivTorsor (T : Scheme.{0}) : Mu2Torsor T where
  sec := fun {W} _ => Mu2Sec W
  res := fun k _ s => mu2Map k s
  act := fun _ a s => mu2Mul a s
  res_id := fun _ s => heq_of_eq (mu2Map_id s)
  res_comp := fun k₁ k₂ _ s => heq_of_eq (mu2Map_comp k₁ k₂ s).symm
  one_act := fun _ s => mu2One_mul s
  mul_act := fun _ a b s => mu2Mul_assoc a b s
  res_act := fun k _ a s => mu2Map_mul k a s
  free_trans := fun _ x y =>
    ⟨mu2Mul y x, by dsimp; rw [mu2Mul_assoc, mu2Mul_self, mu2Mul_one],
      fun ζ (hζ : mu2Mul ζ x = y) => by rw [← hζ, mu2Mul_assoc, mu2Mul_self, mu2Mul_one]⟩
  sheaf := fun {_} _ {_} V v hEt hSurj si hcomp =>
    mu2Sec_sheaf V v hEt hSurj si fun i j Z a b e => eq_of_heq (hcomp i j Z a b e)
  loc_nonempty := fun t => ⟨T, 𝟙 T, t, inferInstance, rfl, ⟨mu2One T⟩⟩

/-- A global section `s₀ : F.sec (𝟙 T)` induces an isomorphism `trivTorsor T → F`. -/
private noncomputable def mu2HomOfSec {T : Scheme.{0}} (F : Mu2Torsor T) (s₀ : F.sec (𝟙 T)) :
    Mu2Hom (trivTorsor T) F where
  app := fun h a => F.act h a (resEq F h (Category.comp_id h) s₀)
  natural := fun k h a => by
    refine Eq.trans ?_ (F.res_act k h a (resEq F h (Category.comp_id h) s₀)).symm
    refine congrArg (F.act (k ≫ h) (mu2Map k a)) ?_
    exact eq_of_heq <| (resEq_heq F (k ≫ h) _ s₀).trans <|
      (F.res_comp k h (𝟙 T) s₀).symm.trans
      (mu2_res_heq F rfl (Category.comp_id h).symm (resEq_heq F h _ s₀).symm)
  equivar := fun h a b => F.mul_act h a b _

/-- Restriction of `α : Mu2Hom (pullMu2 h F) (pullMu2 h G)` along `k : W₁ ⟶ W₂`. -/
private def isomPbHom {T W₁ W₂ : Scheme.{0}} {F G : Mu2Torsor T} (k : W₁ ⟶ W₂) (h : W₂ ⟶ T)
    (α : Mu2Hom (pullMu2 h F) (pullMu2 h G)) :
    Mu2Hom (pullMu2 (k ≫ h) F) (pullMu2 (k ≫ h) G) where
  app := fun m s =>
    secCast G (Category.assoc m k h).symm (α.app (m ≫ k) (secCast F (Category.assoc m k h) s))
  natural := fun l m s => by
    have hn := α.natural l (m ≫ k) (secCast F (Category.assoc m k h) s)
    have harg : secCast F (Category.assoc (l ≫ m) k h)
        (secCast F (Category.assoc l m (k ≫ h)).symm (F.res l (m ≫ k ≫ h) s)) =
        (pullMu2 h F).res l (m ≫ k) (secCast F (Category.assoc m k h) s) :=
      eq_of_heq <| (secCast_heq F _ _).trans <| (secCast_heq F _ _).trans <|
        (mu2_res_heq F rfl (Category.assoc m k h).symm (secCast_heq F _ s).symm).trans
        (secCast_heq F (Category.assoc l (m ≫ k) h).symm _).symm
    exact (congrArg (fun t => secCast G (Category.assoc (l ≫ m) k h).symm
        (α.app ((l ≫ m) ≫ k) t)) harg).trans
      ((congrArg (secCast G (Category.assoc (l ≫ m) k h).symm) hn).trans
        (eq_of_heq <| (secCast_heq G _ _).trans <|
          (secCast_heq G (Category.assoc l (m ≫ k) h).symm _).trans <|
          (mu2_res_heq G rfl (Category.assoc m k h) (secCast_heq G _ _).symm).trans
          (secCast_heq G (Category.assoc l m (k ≫ h)).symm _).symm))
  equivar := fun m a s => by
    have h1 := secCast_act F (Category.assoc m k h) a s
    exact (congrArg (fun t => secCast G (Category.assoc m k h).symm (α.app (m ≫ k) t)) h1).trans
      ((congrArg (secCast G (Category.assoc m k h).symm) (α.equivar (m ≫ k) a _)).trans
        (secCast_act G (Category.assoc m k h).symm a _))

/-- The `μ₂`-torsor `Isom(F, G)` of `μ₂`-torsor morphisms `F → G` over `T`. -/
private noncomputable def isomTorsor {T : Scheme.{0}} (F G : Mu2Torsor T) : Mu2Torsor T :=
  have hsm : ∀ {W : Scheme.{0}} (h : W ⟶ T), Small.{0} (Mu2Hom (pullMu2 h F) (pullMu2 h G)) :=
    fun h => mu2Hom_small (pullMu2 h F) (pullMu2 h G)
  let eqv : ∀ {W : Scheme.{0}} (h : W ⟶ T),
      Mu2Hom (pullMu2 h F) (pullMu2 h G) ≃ Shrink.{0} (Mu2Hom (pullMu2 h F) (pullMu2 h G)) :=
    fun h => @equivShrink _ (hsm h)
  let pb : ∀ {W₁ W₂ : Scheme.{0}} (k : W₁ ⟶ W₂) (h : W₂ ⟶ T),
      Mu2Hom (pullMu2 h F) (pullMu2 h G) → Mu2Hom (pullMu2 (k ≫ h) F) (pullMu2 (k ≫ h) G) :=
    fun k h α => isomPbHom k h α
  { sec := fun h => @Shrink.{0} _ (hsm h)
    res := fun k h x => eqv (k ≫ h) (pb k h ((eqv h).symm x))
    act := fun h a x => eqv h (mu2HomAct a ((eqv h).symm x))
    res_id := fun {W} h x => by
      have hid : ∀ (h₁ h₂ : W ⟶ T) (eh : h₁ = h₂) (k : W ⟶ W) (ek : k = 𝟙 W)
          (eh' : k ≫ h₂ = h₁) (y : @Shrink.{0} _ (hsm h₂)),
          eqv (k ≫ h₂) (pb k h₂ ((eqv h₂).symm y)) ≍ y := by
        rintro h _ rfl _ rfl eh' y
        suffices eqv (𝟙 W ≫ h) (pb (𝟙 W) h ((eqv h).symm y)) =
            cast (congrArg (fun q => @Shrink.{0} _ (hsm q)) eh'.symm) y by
          exact (heq_of_eq this).trans (cast_heq _ y)
        apply (eqv (𝟙 W ≫ h)).symm.injective
        rw [(eqv (𝟙 W ≫ h)).symm_apply_apply]
        refine mu2Hom_ext fun {Z} m s => ?_
        dsimp only [pb]
        have hcomp : ∀ (q : W ⟶ T) (eq : q = h) (z : @Shrink.{0} _ (hsm h))
            (s' : F.sec (m ≫ q)),
            ((eqv q).symm (cast (congrArg (fun r => @Shrink.{0} _ (hsm r)) eq.symm) z)).app m s' =
              secCast G (congrArg (m ≫ ·) eq.symm)
                (((eqv h).symm z).app m (secCast F (congrArg (m ≫ ·) eq) s')) := by
          rintro _ rfl z s'; rfl
        rw [hcomp (𝟙 W ≫ h) eh' y s]
        have em : m ≫ 𝟙 W = m := Category.comp_id m
        have happ_h : ∀ (m' : Z ⟶ W) (em' : m' = m) (s₁ : F.sec (m' ≫ h)) (s₂ : F.sec (m ≫ h)),
            s₁ ≍ s₂ → ((eqv h).symm y).app m' s₁ ≍ ((eqv h).symm y).app m s₂ := by
          rintro _ rfl _ _ hs; cases hs; rfl
        exact eq_of_heq <| (secCast_heq G (Category.assoc m (𝟙 W) h).symm _).trans <|
          (happ_h (m ≫ 𝟙 W) em (secCast F (Category.assoc m (𝟙 W) h) s)
            (secCast F (congrArg (m ≫ ·) eh') s)
            ((secCast_heq F _ s).trans (secCast_heq F _ s).symm)).trans
          (secCast_heq G (congrArg (m ≫ ·) eh'.symm) _).symm
      exact hid h h rfl (𝟙 W) rfl (Category.id_comp h) x
    res_comp := fun {W₁ W₂ W₃} k₁ k₂ h x => by
      have hrc : ∀ (q₁ q₂ : W₁ ⟶ T) (eq : q₁ = q₂)
          (α : Mu2Hom (pullMu2 q₁ F) (pullMu2 q₁ G))
          (β : Mu2Hom (pullMu2 q₂ F) (pullMu2 q₂ G)),
          (∀ {Z : Scheme.{0}} (m : Z ⟶ W₁) (s : F.sec (m ≫ q₁)),
            secCast G (congrArg (m ≫ ·) eq) (α.app m s) =
              β.app m (secCast F (congrArg (m ≫ ·) eq) s)) →
          eqv q₁ α ≍ eqv q₂ β := by
        rintro q _ rfl α β hαβ
        exact heq_of_eq (congrArg (eqv q) (mu2Hom_ext fun m s => hαβ m s))
      have hsym : (eqv (k₂ ≫ h)).symm (eqv (k₂ ≫ h) (pb k₂ h ((eqv h).symm x))) =
          pb k₂ h ((eqv h).symm x) := Equiv.symm_apply_apply _ _
      rw [hsym]
      refine hrc _ _ (Category.assoc k₁ k₂ h).symm _ _ fun {Z} m s => ?_
      dsimp only [pb, isomPbHom]
      have em : (m ≫ k₁) ≫ k₂ = m ≫ k₁ ≫ k₂ := Category.assoc m k₁ k₂
      have happ_heq : ∀ (m₁ m₂ : Z ⟶ W₃) (em' : m₁ = m₂)
          (s₁ : F.sec (m₁ ≫ h)) (s₂ : F.sec (m₂ ≫ h)),
          s₁ ≍ s₂ → ((eqv h).symm x).app m₁ s₁ ≍ ((eqv h).symm x).app m₂ s₂ := by
        rintro _ _ rfl _ _ hs; cases hs; rfl
      exact eq_of_heq <| (secCast_heq G _ _).trans <| (secCast_heq G _ _).trans <|
        (secCast_heq G _ _).trans <|
        (happ_heq _ _ em _ _
          ((secCast_heq F _ _).trans <| (secCast_heq F _ s).trans <|
            (secCast_heq F _ s).symm.trans (secCast_heq F _ _).symm)).trans
        (secCast_heq G _ _).symm
    one_act := fun {W} h x => by
      have : mu2HomAct (mu2One W) ((eqv h).symm x) = (eqv h).symm x :=
        mu2Hom_ext fun m s => by
          dsimp [mu2HomAct]; rw [mu2Map_one]; exact G.one_act (m ≫ h) _
      exact (congrArg (eqv h) this).trans ((eqv h).apply_symm_apply x)
    mul_act := fun h a b x => by
      apply congrArg (eqv h)
      rw [(eqv h).symm_apply_apply]
      refine mu2Hom_ext fun m s => ?_
      dsimp [mu2HomAct]; rw [mu2Map_mul]; exact G.mul_act (m ≫ h) _ _ _
    res_act := fun k h a x => by
      apply congrArg (eqv (k ≫ h))
      rw [(eqv h).symm_apply_apply, (eqv (k ≫ h)).symm_apply_apply]
      refine mu2Hom_ext fun m s => ?_
      dsimp [pb, mu2HomAct]
      exact (secCast_act G (Category.assoc m k h).symm _ _).trans
        (by rw [mu2Map_comp]; rfl)
    free_trans := fun h x y => by
      obtain ⟨a, ha, huniq⟩ := mu2Hom_free_trans ((eqv h).symm x) ((eqv h).symm y)
      exact ⟨a, (congrArg (eqv h) ha).trans ((eqv h).apply_symm_apply y),
        fun a' ha' => huniq a' ((eqv h).injective
          (ha'.trans ((eqv h).apply_symm_apply y).symm))⟩
    sheaf := fun {W} h {ι} V v hEt hSurj si hcomp => by
      have hrc : ∀ {Q : Scheme.{0}} (q₁ q₂ : Q ⟶ T) (eq : q₁ = q₂)
          (α : Mu2Hom (pullMu2 q₁ F) (pullMu2 q₁ G))
          (β : Mu2Hom (pullMu2 q₂ F) (pullMu2 q₂ G)),
          eqv q₁ α ≍ eqv q₂ β →
          ∀ {Z : Scheme.{0}} (m : Z ⟶ Q) (s : F.sec (m ≫ q₁)),
            secCast G (congrArg (m ≫ ·) eq) (α.app m s) =
              β.app m (secCast F (congrArg (m ≫ ·) eq) s) := by
        rintro Q q _ rfl α β hαβ Z m s
        have he : α = β := (eqv q).injective (eq_of_heq hαβ)
        rw [he]; rfl
      let αi : ∀ i, Mu2Hom (pullMu2 (v i) (pullMu2 h F)) (pullMu2 (v i) (pullMu2 h G)) :=
        fun i =>
          { app := fun m s =>
              secCast G (Category.assoc m (v i) h)
                (((eqv (v i ≫ h)).symm (si i)).app m
                  (secCast F (Category.assoc m (v i) h).symm s))
            natural := fun l m s => by
              have hn := ((eqv (v i ≫ h)).symm (si i)).natural l m
                (secCast F (Category.assoc m (v i) h).symm s)
              have harg : (pullMu2 (v i ≫ h) F).res l m
                  (secCast F (Category.assoc m (v i) h).symm s) =
                  secCast F (Category.assoc (l ≫ m) (v i) h).symm
                    ((pullMu2 (v i) (pullMu2 h F)).res l m s) :=
                eq_of_heq <|
                  (secCast_heq F (Category.assoc l m (v i ≫ h)).symm _).trans <|
                  (mu2_res_heq F rfl (Category.assoc m (v i) h) (secCast_heq F _ s)).trans <|
                  (secCast_heq F (Category.assoc l (m ≫ v i) h).symm _).symm.trans <|
                  (secCast_heq F (congrArg (· ≫ h) (Category.assoc l m (v i)).symm) _).symm.trans
                  (secCast_heq F (Category.assoc (l ≫ m) (v i) h).symm _).symm
              exact (congrArg (fun t => secCast G (Category.assoc (l ≫ m) (v i) h)
                  (((eqv (v i ≫ h)).symm (si i)).app (l ≫ m) t)) harg.symm).trans
                ((congrArg (secCast G (Category.assoc (l ≫ m) (v i) h)) hn).trans
                  (eq_of_heq <| (secCast_heq G _ _).trans <|
                    (secCast_heq G (Category.assoc l m (v i ≫ h)).symm _).trans <|
                    (mu2_res_heq G rfl (Category.assoc m (v i) h).symm
                      (secCast_heq G _ _).symm).trans <|
                    (secCast_heq G (Category.assoc l (m ≫ v i) h).symm _).symm.trans
                    (secCast_heq G (congrArg (· ≫ h) (Category.assoc l m (v i)).symm) _).symm))
            equivar := fun m a s => by
              have h1 := secCast_act F (Category.assoc m (v i) h).symm a s
              exact (congrArg (fun t => secCast G (Category.assoc m (v i) h)
                (((eqv (v i ≫ h)).symm (si i)).app m t)) h1).trans
                ((congrArg (secCast G (Category.assoc m (v i) h))
                  (((eqv (v i ≫ h)).symm (si i)).equivar m a _)).trans
                  (secCast_act G (Category.assoc m (v i) h) a _)) }
      have hαcomp : ∀ (i j : ι) (Z : Scheme.{0}) (a : Z ⟶ V i) (b : Z ⟶ V j)
          (e : a ≫ v i = b ≫ v j) (s : F.sec ((a ≫ v i) ≫ h)),
          secCast G (congrArg (· ≫ h) e) ((αi i).app a s) =
            (αi j).app b (secCast F (congrArg (· ≫ h) e) s) := fun i j Z a b e s => by
        have hc := hcomp i j Z a b e
        have he' : a ≫ v i ≫ h = b ≫ v j ≫ h := by rw [← Category.assoc, e, Category.assoc]
        have heZ : (a ≫ v i) ≫ h = 𝟙 Z ≫ a ≫ v i ≫ h := by
          rw [Category.id_comp, Category.assoc]
        have hm := hrc _ _ he' (pb a (v i ≫ h) ((eqv (v i ≫ h)).symm (si i)))
          (pb b (v j ≫ h) ((eqv (v j ≫ h)).symm (si j))) hc (𝟙 Z) (secCast F heZ s)
        have h1 : ∀ {Q : Scheme.{0}} (q : Z ⟶ Q) (r : Q ⟶ T)
            (γ : Mu2Hom (pullMu2 r F) (pullMu2 r G)) (s₁ : F.sec (𝟙 Z ≫ q ≫ r))
            (s₂ : F.sec (q ≫ r)), s₁ ≍ s₂ → (pb q r γ).app (𝟙 Z) s₁ ≍ γ.app q s₂ := by
          intro Q q r γ s₁ s₂ hs
          refine (secCast_heq G (Category.assoc (𝟙 Z) q r).symm _).trans ?_
          have hq : 𝟙 Z ≫ q = q := Category.id_comp q
          have : ∀ (q' : Z ⟶ Q) (hq' : q' = q) (t₁ : F.sec (q' ≫ r)) (t₂ : F.sec (q ≫ r)),
              t₁ ≍ t₂ → γ.app q' t₁ ≍ γ.app q t₂ := by
            rintro _ rfl _ _ ht; cases ht; rfl
          exact this (𝟙 Z ≫ q) hq _ _ ((secCast_heq F _ _).trans hs)
        have hL := h1 a (v i ≫ h) ((eqv (v i ≫ h)).symm (si i))
          (secCast F heZ s) (secCast F (Category.assoc a (v i) h).symm s)
          ((secCast_heq F heZ s).trans (secCast_heq F _ s).symm)
        have hR := h1 b (v j ≫ h) ((eqv (v j ≫ h)).symm (si j))
          (secCast F (congrArg (𝟙 Z ≫ ·) he') (secCast F heZ s))
          (secCast F (Category.assoc b (v j) h).symm (secCast F (congrArg (· ≫ h) e) s))
          ((secCast_heq F _ _).trans <| (secCast_heq F heZ s).trans <|
            (secCast_heq F _ s).symm.trans (secCast_heq F _ _).symm)
        exact eq_of_heq <| (secCast_heq G _ _).trans <|
          (secCast_heq G (Category.assoc a (v i) h) _).trans <|
          hL.symm.trans <| (secCast_heq G (congrArg (𝟙 Z ≫ ·) he') _).symm.trans <|
          (heq_of_eq hm).trans <| hR.trans (secCast_heq G (Category.assoc b (v j) h) _).symm
      obtain ⟨β, hβ⟩ := mu2Hom_glue_exists V v hEt hSurj αi hαcomp
      have hres : ∀ (γ : Mu2Hom (pullMu2 h F) (pullMu2 h G)) (i : ι),
          pb (v i) h γ = (eqv (v i ≫ h)).symm (si i) ↔ pullMu2Hom (v i) γ = αi i :=
        fun γ i => ⟨fun hp => mu2Hom_ext fun m s => by
            have hpa := congrArg
              (fun δ => δ.app m (secCast F (Category.assoc m (v i) h).symm s)) hp
            dsimp [pb, pullMu2Hom, αi] at hpa ⊢
            have hss : secCast F (Category.assoc m (v i) h)
                (secCast F (Category.assoc m (v i) h).symm s) = s :=
              eq_of_heq ((secCast_heq F _ _).trans (secCast_heq F _ s))
            exact (congrArg (fun t => γ.app (m ≫ v i) t) hss.symm).trans
              (eq_of_heq ((secCast_heq G (Category.assoc m (v i) h).symm
                (γ.app (m ≫ v i) (secCast F (Category.assoc m (v i) h)
                  (secCast F (Category.assoc m (v i) h).symm s)))).symm.trans
                ((heq_of_eq hpa).trans
                  (secCast_heq G (Category.assoc m (v i) h)
                    (((eqv (v i ≫ h)).symm (si i)).app m
                      (secCast F (Category.assoc m (v i) h).symm s))).symm))),
          fun hp => mu2Hom_ext fun m s => by
            have hpa := congrArg
              (fun δ => δ.app m (secCast F (Category.assoc m (v i) h) s)) hp
            dsimp [pb, pullMu2Hom, αi] at hpa ⊢
            have hss : secCast F (Category.assoc m (v i) h).symm
                (secCast F (Category.assoc m (v i) h) s) = s :=
              eq_of_heq ((secCast_heq F _ _).trans (secCast_heq F _ s))
            exact (congrArg (secCast G (Category.assoc m (v i) h).symm) hpa).trans
              (eq_of_heq ((secCast_heq G _ _).trans ((secCast_heq G _ _).trans
                (heq_of_eq (congrArg (((eqv (v i ≫ h)).symm (si i)).app m) hss)))))⟩
      refine ⟨eqv h β, fun i => ?_, fun x hx => ?_⟩
      · apply (eqv (v i ≫ h)).symm.injective
        rw [(eqv h).symm_apply_apply, (eqv (v i ≫ h)).symm_apply_apply]
        exact (hres β i).mpr (hβ i)
      · apply (eqv h).symm.injective
        rw [(eqv h).symm_apply_apply]
        refine mu2Hom_eq_of_cover V v hEt hSurj fun i {Z} m s => ?_
        have hxi : pullMu2Hom (v i) ((eqv h).symm x) = αi i :=
          (hres _ i).mp ((eqv (v i ≫ h)).injective
            ((hx i).trans ((eqv (v i ≫ h)).apply_symm_apply (si i)).symm))
        exact congrArg (fun δ => δ.app m s) (hxi.trans (hβ i).symm)
    loc_nonempty := fun t => by
      obtain ⟨U₁, u₁, y₁, hEt₁, hy₁, ⟨s₁⟩⟩ := F.loc_nonempty t
      obtain ⟨U₂, u₂, y₂, hEt₂, hy₂, ⟨s₂⟩⟩ := G.loc_nonempty t
      have _ := hEt₁; have _ := hEt₂
      let U := Limits.pullback u₁ u₂
      let u : U ⟶ T := Limits.pullback.fst u₁ u₂ ≫ u₁
      obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback y₁ y₂ (hy₁.trans hy₂.symm)
      have huEt : Etale u := inferInstance
      have huz : u.base z = t := by
        change u₁.base ((Limits.pullback.fst u₁ u₂).base z) = t; rw [hz, hy₁]
      let x₁ : (pullMu2 u F).sec (𝟙 U) :=
        resEq F (Limits.pullback.fst u₁ u₂) (Category.id_comp u).symm s₁
      let x₂ : (pullMu2 u G).sec (𝟙 U) :=
        resEq G (Limits.pullback.snd u₁ u₂)
          (Limits.pullback.condition.symm.trans (Category.id_comp u).symm) s₂
      exact ⟨U, u, z, huEt, huz,
        ⟨eqv u (mu2HomComp (mu2HomInv (mu2HomOfSec (pullMu2 u F) x₁))
          (mu2HomOfSec (pullMu2 u G) x₂))⟩⟩ }

private noncomputable def isomTorsorEquiv {T W : Scheme.{0}} (F G : Mu2Torsor T) (h : W ⟶ T) :
    Mu2Hom (pullMu2 h F) (pullMu2 h G) ≃ (isomTorsor F G).sec h :=
  @equivShrink _ (mu2Hom_small (pullMu2 h F) (pullMu2 h G))

private lemma isomTorsor_res_apply {T W₁ W₂ : Scheme.{0}} (F G : Mu2Torsor T)
    (k : W₁ ⟶ W₂) (h : W₂ ⟶ T) (α : Mu2Hom (pullMu2 h F) (pullMu2 h G))
    {Z : Scheme.{0}} (m : Z ⟶ W₁) (s : F.sec (m ≫ k ≫ h)) :
    ((isomTorsorEquiv F G (k ≫ h)).symm ((isomTorsor F G).res k h (isomTorsorEquiv F G h α))).app
        m s =
      secCast G (Category.assoc m k h).symm
        (α.app (m ≫ k) (secCast F (Category.assoc m k h) s)) := by
  let e1 := isomTorsorEquiv F G h
  let e2 := isomTorsorEquiv F G (k ≫ h)
  have h1 : e2.symm ((isomTorsor F G).res k h (e1 α)) = isomPbHom k h α := by
    change e2.symm (e2 (isomPbHom k h (e1.symm (e1 α)))) = isomPbHom k h α
    rw [e2.symm_apply_apply, e1.symm_apply_apply]
  exact congrArg (fun γ => γ.app m s) h1

private lemma isomTorsor_act_apply {T W : Scheme.{0}} (F G : Mu2Torsor T)
    (h : W ⟶ T) (a : Mu2Sec W) (α : Mu2Hom (pullMu2 h F) (pullMu2 h G)) :
    (isomTorsorEquiv F G h).symm ((isomTorsor F G).act h a (isomTorsorEquiv F G h α)) =
      mu2HomAct a α := by
  let e1 := isomTorsorEquiv F G h
  change e1.symm (e1 (mu2HomAct a (e1.symm (e1 α)))) = mu2HomAct a α
  rw [e1.symm_apply_apply, e1.symm_apply_apply]

/-
Section 6: Affine & global finite-etale-surjective representability of every `Mu2Torsor` over a
`ℂ`-scheme, and construction of the Deligne-Mumford stack `bmu2Stack = B μ₂`.
-/

/-- Helper: `2` is invertible in the global sections of every scheme admitting a morphism to
`BaseScheme = Spec ℂ`. -/
private lemma isUnit_two_of_toBase {W : Scheme.{0}} (f : W ⟶ BaseScheme) :
    IsUnit (2 : Γ(W, ⊤)) := by
  have h2C : IsUnit (2 : ℂ) := IsUnit.mk0 (2 : ℂ) two_ne_zero
  have h2G : IsUnit (2 : Γ(BaseScheme, ⊤)) := by
    have h := h2C.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.toMonoidHom
    change IsUnit ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom 2) at h
    rwa [map_ofNat] at h
  have h := h2G.map f.appTop.hom.toMonoidHom
  change IsUnit (f.appTop.hom 2) at h
  rwa [map_ofNat] at h

/-- Helper: ring hom induced functorially on `Spec`. -/
private noncomputable def specHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom f)

private lemma specHom_id (A : Type) [CommRing A] :
    specHom (RingHom.id A) = 𝟙 (Spec (CommRingCat.of A)) :=
  Spec.map_id (CommRingCat.of A)

private lemma specHom_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : B →+* C) (g : A →+* B) :
    specHom f ≫ specHom g = specHom (f.comp g) :=
  (Spec.map_comp (CommRingCat.ofHom g) (CommRingCat.ofHom f)).symm

private noncomputable def specToSec {A : Type} [CommRing A] :
    A ≃+* Γ(Spec (CommRingCat.of A), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv

private lemma specHom_appTop_specToSec {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) :
    (specHom f).appTop.hom (specToSec a) = specToSec (f a) := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
  exact (congrArg (fun m => m.hom a) h).symm

private lemma specToSec_symm_specHom_appTop {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (x : Γ(Spec (CommRingCat.of A), ⊤)) :
    specToSec.symm ((specHom f).appTop.hom x) = f (specToSec.symm x) := by
  apply specToSec.injective
  rw [RingEquiv.apply_symm_apply, ← specHom_appTop_specToSec, RingEquiv.apply_symm_apply]

private noncomputable def specMu2 {A : Type} [CommRing A] (a : A) (ha : a ^ 2 = 1) :
    Mu2Sec (Spec (CommRingCat.of A)) :=
  ⟨specToSec a, by rw [← map_pow, ha, map_one]⟩

private lemma mu2Map_specHom_specMu2 {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) (ha : a ^ 2 = 1) :
    mu2Map (specHom f) (specMu2 a ha) =
      specMu2 (f a) (by rw [← map_pow, ha, map_one]) :=
  Subtype.ext (specHom_appTop_specToSec f a)

private lemma specHom_injective {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B}
    (h : specHom f = specHom g) : f = g := by
  ext a
  apply specToSec.injective
  rw [← specHom_appTop_specToSec, ← specHom_appTop_specToSec, h]

/-- Every morphism `Spec B ⟶ Spec A` is `specHom f` for a unique ring hom `f : A →+* B`. -/
private noncomputable def specRingHomOf {A B : Type} [CommRing A] [CommRing B]
    (m : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) : A →+* B :=
  specToSec.symm.toRingHom.comp (m.appTop.hom.comp specToSec.toRingHom)

private lemma specHom_specRingHomOf {A B : Type} [CommRing A] [CommRing B]
    (m : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) :
    specHom (specRingHomOf m) = m := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective m
  have : specRingHomOf (Spec.map φ) = φ.hom := by
    ext a
    change specToSec.symm ((specHom φ.hom).appTop.hom (specToSec a)) = φ.hom a
    rw [specHom_appTop_specToSec, RingEquiv.symm_apply_apply]
  rw [this]; rfl

/-- Naturality of `descSubalgebraHomEquiv` with respect to `R`-algebra homomorphisms. -/
private lemma descSubalgebraHomEquiv_comp {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (h2 : IsUnit (2 : R))
    (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1)
    (hcoc : face13 R S ζ = face23 R S ζ * face12 R S ζ)
    {D₁ D₂ : Type} [CommRing D₁] [Algebra R D₁] [CommRing D₂] [Algebra R D₂]
    (φ : D₁ →ₐ[R] D₂) (ψ : descSubalgebra ζ hsq →ₐ[R] D₁) :
    (descSubalgebraHomEquiv h2 ζ hsq hcoc D₂ (φ.comp ψ)).1 =
      Algebra.TensorProduct.map (AlgHom.id R S) φ
        (descSubalgebraHomEquiv h2 ζ hsq hcoc D₁ ψ).1 := by
  let A := descSubalgebra ζ hsq
  let b₁ : S ⊗[R] A →ₐ[S] S ⊗[R] D₁ := Algebra.TensorProduct.lift
    Algebra.TensorProduct.includeLeft
    ((Algebra.TensorProduct.includeRight : D₁ →ₐ[R] S ⊗[R] D₁).comp ψ)
    (fun _ _ => Commute.all _ _)
  let b₂ : S ⊗[R] A →ₐ[S] S ⊗[R] D₂ := Algebra.TensorProduct.lift
    Algebra.TensorProduct.includeLeft
    ((Algebra.TensorProduct.includeRight : D₂ →ₐ[R] S ⊗[R] D₂).comp (φ.comp ψ))
    (fun _ _ => Commute.all _ _)
  have hcomp : b₂.restrictScalars R =
      (Algebra.TensorProduct.map (AlgHom.id R S) φ).comp (b₁.restrictScalars R) := by
    apply Algebra.TensorProduct.ext
    · ext s; simp [b₁, b₂]
    · apply AlgHom.ext; intro a; simp [b₁, b₂]
  exact congrArg (fun m => m ((descTensorAlgEquiv h2 ζ hsq hcoc).symm (1, -1))) hcomp

/-- Finite product of etale `R`-algebras is etale over `R`. -/
private lemma algebra_etale_pi {R : Type} [CommRing R] {n : ℕ}
    (Sn : Fin n → Type) [∀ k, CommRing (Sn k)] [∀ k, Algebra R (Sn k)]
    (hEt : ∀ k, Algebra.Etale R (Sn k)) :
    Algebra.Etale R (∀ k : Fin n, Sn k) := by
  let _ : DecidableEq (Fin n) := instDecidableEqFin n
  let S := ∀ k : Fin n, Sn k
  let idem : Fin n → S := fun k j => if j = k then 1 else 0
  have hspan : Ideal.span (Set.range idem) = (⊤ : Ideal S) := by
    rw [Ideal.eq_top_iff_one]
    have hsum : ∑ k : Fin n, idem k = (1 : S) := by
      ext j; rw [Finset.sum_apply]; simp [idem]; rfl
    rw [← hsum]
    exact Ideal.sum_mem _ fun k _ => Ideal.subset_span ⟨k, rfl⟩
  have hloc : ∀ r : Set.range idem,
      RingHom.Etale ((algebraMap S (Localization.Away r.1)).comp (algebraMap R S)) := by
    rintro ⟨_, k, rfl⟩
    let _ : Algebra S (Sn k) := (Pi.evalRingHom Sn k).toAlgebra
    have _ : IsScalarTower R S (Sn k) := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsLocalization.Away (idem k) (Sn k) :=
      { map_units := by
          rintro ⟨_, m, rfl⟩
          change IsUnit ((idem k ^ m) k)
          rw [Pi.pow_apply]; simp [idem]
        surj := fun y =>
          ⟨(fun j => if h : j = k then h ▸ y else 0, ⟨1, 0, pow_zero _⟩), by
            change y * 1 = (if h : k = k then h ▸ y else 0); simp⟩
        exists_of_eq := fun {x₁ x₂} hx =>
          ⟨⟨idem k, 1, pow_one _⟩, by
            ext j; change idem k j * x₁ j = idem k j * x₂ j
            by_cases h : j = k
            · subst h; simp only [idem, ↓reduceIte, one_mul]; exact hx
            · simp [idem, h]⟩ }
    let e : Sn k ≃ₐ[S] Localization.Away (idem k) :=
      IsLocalization.algEquiv (Submonoid.powers (idem k)) (Sn k) (Localization.Away (idem k))
    have hcomp : (algebraMap S (Localization.Away (idem k))).comp (algebraMap R S) =
        e.toRingEquiv.toRingHom.comp (algebraMap R (Sn k)) := by
      ext x; exact (e.commutes (algebraMap R S x)).symm
    rw [hcomp]
    exact RingHom.Etale.respectsIso.1 _ e.toRingEquiv (RingHom.etale_algebraMap.mpr (hEt k))
  exact RingHom.etale_algebraMap.mp
    (RingHom.Etale.ofLocalizationSpanTarget (algebraMap R S) (Set.range idem) hspan hloc)

/-- Base change `Spec (S ⊗[R] D) ⟶ Spec D` along `includeRight` of an etale faithfully flat
`R`-algebra `S` is an etale surjective morphism. -/
private lemma includeRight_etale_surjective {R S D : Type} [CommRing R] [CommRing S]
    [CommRing D] [Algebra R S] [Algebra R D] [Module.FaithfullyFlat R S]
    (hEt : Algebra.Etale R S) :
    let pD : Spec (CommRingCat.of (S ⊗[R] D)) ⟶ Spec (CommRingCat.of D) :=
      specHom (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D).toRingHom
    Etale pD ∧ Surjective pD := by
  intro pD
  have _ : Algebra.Etale R S := hEt
  let _ : Algebra D (S ⊗[R] D) :=
    (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D).toRingHom.toAlgebra
  have hbc : Algebra.Etale D (D ⊗[R] S) := inferInstance
  let sw : D ⊗[R] S ≃ₐ[D] S ⊗[R] D :=
    { (Algebra.TensorProduct.comm R D S).toRingEquiv with
      commutes' := fun _ => rfl }
  have hrh1 : RingHom.Etale (algebraMap D (D ⊗[R] S)) := RingHom.etale_algebraMap.mpr hbc
  have hrh2 : RingHom.Etale (algebraMap D (S ⊗[R] D)) := by
    have : algebraMap D (S ⊗[R] D) = sw.toRingEquiv.toRingHom.comp (algebraMap D (D ⊗[R] S)) := by
      ext d; exact (sw.commutes d).symm
    rw [this]; exact RingHom.Etale.respectsIso.1 _ sw.toRingEquiv hrh1
  have hpEt : Etale pD := spec_map_etale (RingHom.etale_algebraMap.mp hrh2)
  have hpSurj : Surjective pD := spec_map_surjective fun p => by
    have _ : Module.FaithfullyFlat D (D ⊗[R] S) := inferInstance
    obtain ⟨q, rfl⟩ :=
      PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := D) (B := D ⊗[R] S) p
    refine ⟨PrimeSpectrum.comap sw.symm.toRingEquiv.toRingHom q, PrimeSpectrum.ext ?_⟩
    ext d; change sw.symm (1 ⊗ₜ[R] d) ∈ q.asIdeal ↔ d ⊗ₜ[R] 1 ∈ q.asIdeal; rfl
  exact ⟨hpEt, hpSurj⟩

private lemma specHom_algHom_comp {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) :
    specHom f.toRingHom ≫ specHom (algebraMap R A) = specHom (algebraMap R B) := by
  rw [specHom_comp]; congr 1; ext r; exact f.commutes r

/-- Glue scheme morphisms along an etale cover. -/
private lemma yoneda_glue_of_etale {W X : Scheme.{0}} {ι : Type}
    (V : ι → Scheme.{0}) (v : ∀ i, V i ⟶ W) (hvEt : ∀ i, Etale (v i))
    (hvSurj : ∀ w : W, ∃ i x, (v i).base x = w) (g : ∀ i, V i ⟶ X)
    (hpair : ∀ {i j : ι} {Z : Scheme.{0}} (a : Z ⟶ V i) (b : Z ⟶ V j),
      a ≫ v i = b ≫ v j → a ≫ g i = b ≫ g j) :
    ∃! f : W ⟶ X, ∀ i, v i ≫ f = g i := by
  have hsh := isSheafFor_yoneda_of_etale V v hvEt hvSurj X
  have hex : ∀ {Y : Scheme.{0}} (k : Y ⟶ W), Presieve.ofArrows V v k →
      ∃ (i : ι) (e : Y = V i), eqToHom e ≫ v i = k := by
    rintro _ _ ⟨i⟩; exact ⟨i, rfl, Category.id_comp (v i)⟩
  let fam : Presieve.FamilyOfElements (yoneda.obj X) (Presieve.ofArrows V v) :=
    fun _ k hk => eqToHom (hex k hk).choose_spec.choose ≫ g (hex k hk).choose
  have hfam : ∀ i, fam (v i) (Presieve.ofArrows.mk i) = g i := fun i => by
    have he := (hex (v i) (Presieve.ofArrows.mk i)).choose_spec.choose_spec
    exact (hpair (eqToHom _) (𝟙 (V i)) (he.trans (Category.id_comp (v i)).symm)).trans
      (Category.id_comp (g i))
  have hcompat : fam.Compatible := by
    rintro Y₁ Y₂ Z a₁ a₂ f₁ f₂ ⟨i₁⟩ ⟨i₂⟩ heq
    exact (congrArg (a₁ ≫ ·) (hfam i₁)).trans
      ((hpair a₁ a₂ heq).trans (congrArg (a₂ ≫ ·) (hfam i₂)).symm)
  let f : W ⟶ X := hsh.amalgamate fam hcompat
  have hf : ∀ i, v i ≫ f = g i := fun i => by
    have hv : v i ≫ f = fam (v i) (Presieve.ofArrows.mk i) :=
      hsh.valid_glue hcompat (v i) (Presieve.ofArrows.mk i)
    exact hv.trans (hfam i)
  refine ⟨f, hf, fun f' hf' => hsh.isSeparatedFor.ext fun _ _ ⟨i⟩ => ?_⟩
  change v i ≫ f' = v i ≫ f
  rw [hf' i, hf i]

/-- Extend universal property of an affine `Mu2Torsor`-representing morphism from affine schemes
to arbitrary schemes by Zariski gluing. -/
private lemma affine_mu2Torsor_extend_up {R A : Type} [CommRing R] [CommRing A]
    {F : Mu2Torsor (Spec (CommRingCat.of R))}
    (p : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R)) (eA : F.sec p)
    (hup_aff : ∀ (D : Type) [CommRing D]
      (q : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R)) (s : F.sec q),
      ∃! g : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of A),
        g ≫ p = q ∧ F.res g p eA ≍ s)
    (W : Scheme.{0}) (q : W ⟶ Spec (CommRingCat.of R)) (s : F.sec q) :
    ∃! g : W ⟶ Spec (CommRingCat.of A), g ≫ p = q ∧ F.res g p eA ≍ s := by
  let V : W.affineOpens → Scheme.{0} := fun O => Spec Γ(O.1.toScheme, ⊤)
  let v : ∀ O : W.affineOpens, V O ⟶ W := fun O => O.1.toScheme.isoSpec.inv ≫ O.1.ι
  have hvOpen : ∀ O : W.affineOpens, IsOpenImmersion (v O) := fun O => by
    have _ : IsAffine O.1.toScheme := O.2; infer_instance
  have hvEt : ∀ O : W.affineOpens, Etale (v O) := fun O => by
    have _ := hvOpen O; infer_instance
  have hvSurj : ∀ w : W, ∃ O z, (v O).base z = w := fun w => by
    obtain ⟨O, hO, hw, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top w)
    let Oa : W.affineOpens := ⟨O, hO⟩
    have _ : IsAffine Oa.1.toScheme := hO
    exact ⟨Oa, Oa.1.toScheme.isoSpec.hom.base ⟨w, hw⟩, by
      change Oa.1.ι.base ((Oa.1.toScheme.isoSpec.hom ≫ Oa.1.toScheme.isoSpec.inv).base
        ⟨w, hw⟩) = w
      rw [Iso.hom_inv_id]; rfl⟩
  let gO : ∀ O : W.affineOpens, V O ⟶ Spec (CommRingCat.of A) :=
    fun O => (hup_aff Γ(O.1.toScheme, ⊤) (v O ≫ q) (F.res (v O) q s)).choose
  have hgO : ∀ O : W.affineOpens,
      gO O ≫ p = v O ≫ q ∧ F.res (gO O) p eA ≍ F.res (v O) q s :=
    fun O => (hup_aff Γ(O.1.toScheme, ⊤) (v O ≫ q) (F.res (v O) q s)).choose_spec.1
  obtain ⟨g, hg, hguniq⟩ := yoneda_glue_of_etale V v hvEt hvSurj gO fun {O₁ O₂ Z} a b e => by
    let VZ : Z.affineOpens → Scheme.{0} := fun Q => Spec Γ(Q.1.toScheme, ⊤)
    let vZ : ∀ Q : Z.affineOpens, VZ Q ⟶ Z := fun Q => Q.1.toScheme.isoSpec.inv ≫ Q.1.ι
    have hvZEt : ∀ Q : Z.affineOpens, Etale (vZ Q) := fun Q => by
      have _ : IsAffine Q.1.toScheme := Q.2; infer_instance
    have hvZSurj : ∀ z : Z, ∃ Q x, (vZ Q).base x = z := fun z => by
      obtain ⟨Q, hQ, hz, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens
        (TopologicalSpace.Opens.mem_top z)
      let Qa : Z.affineOpens := ⟨Q, hQ⟩
      have _ : IsAffine Qa.1.toScheme := hQ
      exact ⟨Qa, Qa.1.toScheme.isoSpec.hom.base ⟨z, hz⟩, by
        change Qa.1.ι.base ((Qa.1.toScheme.isoSpec.hom ≫ Qa.1.toScheme.isoSpec.inv).base
          ⟨z, hz⟩) = z
        rw [Iso.hom_inv_id]; rfl⟩
    refine (isSheafFor_yoneda_of_etale VZ vZ hvZEt hvZSurj
      (Spec (CommRingCat.of A))).isSeparatedFor.ext fun Q _ ⟨Q₀⟩ => ?_
    change (vZ Q₀ ≫ a) ≫ gO O₁ = (vZ Q₀ ≫ b) ≫ gO O₂
    have hqeq : (vZ Q₀ ≫ a) ≫ v O₁ ≫ q = (vZ Q₀ ≫ b) ≫ v O₂ ≫ q := by
      rw [Category.assoc (vZ Q₀) a, ← Category.assoc a, e, Category.assoc b,
        ← Category.assoc (vZ Q₀) b]
    apply (hup_aff Γ(Q₀.1.toScheme, ⊤) ((vZ Q₀ ≫ a) ≫ v O₁ ≫ q)
      (F.res (vZ Q₀ ≫ a ≫ v O₁) q s)).unique
    · refine ⟨by
          change ((vZ Q₀ ≫ a) ≫ gO O₁) ≫ p = (vZ Q₀ ≫ a) ≫ v O₁ ≫ q
          rw [Category.assoc, (hgO O₁).1], ?_⟩
      exact (F.res_comp _ (gO O₁) p eA).symm.trans <|
        (mu2_res_heq F rfl (hgO O₁).1 (hgO O₁).2).trans <|
        (F.res_comp _ (v O₁) q s).trans (mu2_res_heq F (Category.assoc _ _ _) rfl HEq.rfl)
    · refine ⟨by
          change ((vZ Q₀ ≫ b) ≫ gO O₂) ≫ p = (vZ Q₀ ≫ a) ≫ v O₁ ≫ q
          rw [Category.assoc, (hgO O₂).1, ← hqeq], ?_⟩
      exact (F.res_comp _ (gO O₂) p eA).symm.trans <|
        (mu2_res_heq F rfl (hgO O₂).1 (hgO O₂).2).trans <|
        (F.res_comp _ (v O₂) q s).trans
        (mu2_res_heq F (congrArg (vZ Q₀ ≫ ·) e.symm) rfl HEq.rfl)
  have hgp : g ≫ p = q :=
    (isSheafFor_yoneda_of_etale V v hvEt hvSurj
      (Spec (CommRingCat.of R))).isSeparatedFor.ext fun _ _ ⟨O⟩ => by
      change v O ≫ g ≫ p = v O ≫ q
      rw [← Category.assoc, hg O, (hgO O).1]
  have hgs : F.res g p eA ≍ s := by
    rw [← secCast_eq_iff F hgp]
    refine mu2_sec_locality F V v hvEt hvSurj fun O => ?_
    exact eq_of_heq <| (mu2_res_heq F rfl hgp.symm (secCast_heq F hgp _)).trans <|
      (F.res_comp (v O) g p eA).trans <|
      (mu2_res_heq F (hg O) rfl HEq.rfl).trans (hgO O).2
  refine ⟨g, ⟨hgp, hgs⟩, fun g' ⟨hgp', hgs'⟩ => hguniq g' fun O => ?_⟩
  apply (hup_aff Γ(O.1.toScheme, ⊤) (v O ≫ q) (F.res (v O) q s)).choose_spec.2
  refine ⟨by change (v O ≫ g') ≫ p = v O ≫ q; rw [Category.assoc, hgp'], ?_⟩
  exact (F.res_comp (v O) g' p eA).symm.trans (mu2_res_heq F rfl hgp' hgs')

private lemma affine_mu2Torsor_desc_bwd {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Module.FaithfullyFlat R S]
    (F : Mu2Torsor (Spec (CommRingCat.of R)))
    (t₀ : F.sec (specHom (algebraMap R S)))
    (ζ : S ⊗[R] S) (hsq : ζ ^ 2 = 1)
    (hζpull : ∀ {B : Type} [CommRing B] [Algebra R B] (f : S ⊗[R] S →ₐ[R] B),
      let qB : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) := specHom (algebraMap R B)
      F.act qB (specMu2 (f ζ) (by rw [← map_pow, hsq, map_one]))
        (resEq F (specHom (f.toRingHom.comp
            (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toRingHom))
          (specHom_algHom_comp
            (f.comp (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S))) t₀) =
      resEq F (specHom (f.toRingHom.comp
          (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toRingHom))
        (specHom_algHom_comp
          (f.comp (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S))) t₀)
    (D : Type) [CommRing D] [Algebra R D]
    (ε : {e : S ⊗[R] D // e ^ 2 = 1 ∧
      coface23D R S D e = coface12D R S D ζ * coface13D R S D e}) :
    ∃! s : F.sec (specHom (algebraMap R D)),
      resEq F (specHom (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D).toRingHom)
        (specHom_algHom_comp (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D)) s =
      F.act (specHom (algebraMap R (S ⊗[R] D))) (specMu2 ε.1 ε.2.1)
        (resEq F (specHom (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D).toRingHom)
          (specHom_algHom_comp (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D)) t₀) := by
  let πS : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) := specHom (algebraMap R S)
  let iL : S →+* S ⊗[R] S := (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toRingHom
  let iR : S →+* S ⊗[R] S := (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toRingHom
  let pL : S →+* S ⊗[R] D := (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D).toRingHom
  let pR : D →+* S ⊗[R] D := (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D).toRingHom
  let qD : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R) := specHom (algebraMap R D)
  let qSD : Spec (CommRingCat.of (S ⊗[R] D)) ⟶ Spec (CommRingCat.of R) :=
    specHom (algebraMap R (S ⊗[R] D))
  have epR : specHom pR ≫ qD = qSD :=
    specHom_algHom_comp (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D)
  have epL : specHom pL ≫ πS = qSD :=
    specHom_algHom_comp (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D)
  have hEtS : Algebra.Etale R S := inferInstance
  have hcovD := includeRight_etale_surjective (D := D) hEtS
  let s₀ : F.sec qSD := F.act qSD (specMu2 ε.1 ε.2.1) (resEq F (specHom pL) epL t₀)
  let si : Unit → F.sec (specHom pR ≫ qD) := fun _ => secCast F epR.symm s₀
  -- Check affine overlap first:
  have haff : ∀ (E : Type) [CommRing E]
      (a b : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of (S ⊗[R] D))),
      a ≫ specHom pR = b ≫ specHom pR →
      F.res a (specHom pR ≫ qD) (si ()) ≍ F.res b (specHom pR ≫ qD) (si ()) :=
    fun E _ a b hab => by
      let fa : S ⊗[R] D →+* E := specRingHomOf a
      let fb : S ⊗[R] D →+* E := specRingHomOf b
      have ha : specHom fa = a := specHom_specRingHomOf a
      have hb : specHom fb = b := specHom_specRingHomOf b
      have hfab : fa.comp pR = fb.comp pR := specHom_injective (by
        rw [← specHom_comp, ← specHom_comp, ha, hb, hab])
      let _ : Algebra R E := ((fb.comp pR).comp (algebraMap R D)).toAlgebra
      let faA : S ⊗[R] D →ₐ[R] E :=
        { toRingHom := fa
          commutes' := fun r => by
            change fa (algebraMap R (S ⊗[R] D) r) = fb (pR (algebraMap R D r))
            have : algebraMap R (S ⊗[R] D) r = pR (algebraMap R D r) := by simp [pR]
            rw [this]; exact congrArg (fun fn => fn (algebraMap R D r)) hfab }
      let fbA : S ⊗[R] D →ₐ[R] E :=
        { toRingHom := fb
          commutes' := fun r => by
            change fb (algebraMap R (S ⊗[R] D) r) = fb (pR (algebraMap R D r))
            congr 1; simp [pR] }
      let f3 : S ⊗[R] (S ⊗[R] D) →ₐ[R] E := Algebra.TensorProduct.lift
        (faA.comp (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D)) fbA
        (fun _ _ => Commute.all _ _)
      have hf13 : f3.toRingHom.comp (coface13D R S D).toRingHom = fa := by
        suffices f3.comp (coface13D R S D) = faA from congrArg AlgHom.toRingHom this
        apply Algebra.TensorProduct.ext
        · ext x; simp [f3, coface13D, map_one]
        · apply AlgHom.ext; intro d
          simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
            Algebra.TensorProduct.includeRight_apply, f3, coface13D,
            Algebra.TensorProduct.lift_tmul, map_one, one_mul]
          exact (congrArg (fun fn => fn d) hfab).symm
      have hf23 : f3.toRingHom.comp (coface23D R S D).toRingHom = fb := by
        suffices f3.comp (coface23D R S D) = fbA from congrArg AlgHom.toRingHom this
        apply Algebra.TensorProduct.ext
        · ext x; simp [f3, coface23D]
        · apply AlgHom.ext; intro d; simp [f3, coface23D]
      let B := S ⊗[R] (S ⊗[R] D)
      let qB : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) := specHom (algebraMap R B)
      have ec13 : specHom (coface13D R S D).toRingHom ≫ qSD = qB :=
        specHom_algHom_comp (coface13D R S D)
      have ec23 : specHom (coface23D R S D).toRingHom ≫ qSD = qB :=
        specHom_algHom_comp (coface23D R S D)
      have hB : resEq F (specHom (coface13D R S D).toRingHom) ec13 s₀ =
          resEq F (specHom (coface23D R S D).toRingHom) ec23 s₀ := by
        dsimp only [s₀]
        rw [resEq_act, resEq_act, mu2Map_specHom_specMu2, mu2Map_specHom_specMu2,
          resEq_comp, resEq_comp]
        have h12 := hζpull (coface12D R S D)
        have er1 : (coface12D R S D).toRingHom.comp iL =
            (coface13D R S D).toRingHom.comp pL := by ext x; simp [coface12D, coface13D, iL, pL]
        have er2 : (coface12D R S D).toRingHom.comp iR =
            (coface23D R S D).toRingHom.comp pL := by ext x; simp [coface12D, coface23D, iR, pL]
        let x₁ := resEq F (specHom ((coface13D R S D).toRingHom.comp pL))
          (specHom_algHom_comp ((coface13D R S D).comp
            (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D))) t₀
        let x₂ := resEq F (specHom ((coface23D R S D).toRingHom.comp pL))
          (specHom_algHom_comp ((coface23D R S D).comp
            (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D))) t₀
        have h12' : F.act qB (specMu2 (coface12D R S D ζ)
            (by rw [← map_pow, hsq, map_one])) x₁ = x₂ := by
          refine Eq.trans ?_ (h12.trans ?_)
          · exact congrArg (F.act qB _) (eq_of_heq ((resEq_heq F _ _ t₀).trans
              ((mu2_res_heq F (congrArg specHom er1.symm) rfl HEq.rfl).trans
                (resEq_heq F _ _ t₀).symm)))
          · exact eq_of_heq ((resEq_heq F _ _ t₀).trans
              ((mu2_res_heq F (congrArg specHom er2) rfl HEq.rfl).trans
                (resEq_heq F _ _ t₀).symm))
        have r1 : resEq F (specHom (coface13D R S D).toRingHom ≫ specHom pL)
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) epL).trans ec13)) t₀ = x₁ :=
          eq_of_heq ((resEq_heq F _ _ t₀).trans
            ((mu2_res_heq F (specHom_comp _ _) rfl HEq.rfl).trans (resEq_heq F _ _ t₀).symm))
        have r2 : resEq F (specHom (coface23D R S D).toRingHom ≫ specHom pL)
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) epL).trans ec23)) t₀ = x₂ :=
          eq_of_heq ((resEq_heq F _ _ t₀).trans
            ((mu2_res_heq F (specHom_comp _ _) rfl HEq.rfl).trans (resEq_heq F _ _ t₀).symm))
        rw [r1, r2, ← h12', ← F.mul_act]
        congr 1; apply Subtype.ext; dsimp [specMu2, mu2Mul]
        rw [← map_mul, ε.2.2]
        have hζ2 : coface12D R S D ζ * coface12D R S D ζ = 1 := by
          rw [← map_mul, ← sq, hsq, map_one]
        congr 1
        calc coface13D R S D ε.1
            = (coface12D R S D ζ * coface12D R S D ζ) * coface13D R S D ε.1 := by
                rw [hζ2, one_mul]
          _ = (coface12D R S D ζ * coface13D R S D ε.1) * coface12D R S D ζ := by ring
      have hpull := congrArg (F.res (specHom f3.toRingHom) qB) hB
      have hLa : F.res a (specHom pR ≫ qD) (si ()) ≍
          F.res (specHom f3.toRingHom) qB
            (resEq F (specHom (coface13D R S D).toRingHom) ec13 s₀) := by
        have ea : specHom f3.toRingHom ≫ specHom (coface13D R S D).toRingHom = a := by
          rw [specHom_comp, hf13, ha]
        exact (mu2_res_heq F rfl epR (secCast_heq F _ s₀)).trans <|
          (mu2_res_heq F ea.symm rfl HEq.rfl).trans <|
          (F.res_comp _ _ qSD s₀).symm.trans
          (mu2_res_heq F rfl ec13 (resEq_heq F _ _ s₀).symm)
      have hRb : F.res b (specHom pR ≫ qD) (si ()) ≍
          F.res (specHom f3.toRingHom) qB
            (resEq F (specHom (coface23D R S D).toRingHom) ec23 s₀) := by
        have eb : specHom f3.toRingHom ≫ specHom (coface23D R S D).toRingHom = b := by
          rw [specHom_comp, hf23, hb]
        exact (mu2_res_heq F rfl epR (secCast_heq F _ s₀)).trans <|
          (mu2_res_heq F eb.symm rfl HEq.rfl).trans <|
          (F.res_comp _ _ qSD s₀).symm.trans
          (mu2_res_heq F rfl ec23 (resEq_heq F _ _ s₀).symm)
      exact hLa.trans ((heq_of_eq hpull).trans hRb.symm)
  obtain ⟨s, hs, hsuniq⟩ := F.sheaf qD (fun _ : Unit => Spec (CommRingCat.of (S ⊗[R] D)))
    (fun _ => specHom pR) (fun _ => hcovD.1) (fun x => ⟨(), (hcovD.2.surj x).choose,
      (hcovD.2.surj x).choose_spec⟩) si fun _ _ Z a b e => by
      have he' : a ≫ specHom pR ≫ qD = b ≫ specHom pR ≫ qD := by
        rw [← Category.assoc, e, Category.assoc]
      rw [← secCast_eq_iff F he']
      refine mu2_sec_locality F (fun V : Z.affineOpens => Spec Γ(V.1.toScheme, ⊤))
        (fun V => V.1.toScheme.isoSpec.inv ≫ V.1.ι)
        (fun V => by have _ : IsAffine V.1.toScheme := V.2; infer_instance)
        (fun z => by
          obtain ⟨V, hV, hz, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
            Z.isBasis_affineOpens (TopologicalSpace.Opens.mem_top z)
          let Va : Z.affineOpens := ⟨V, hV⟩
          have _ : IsAffine Va.1.toScheme := hV
          exact ⟨Va, Va.1.toScheme.isoSpec.hom.base ⟨z, hz⟩, by
            change Va.1.ι.base ((Va.1.toScheme.isoSpec.hom ≫ Va.1.toScheme.isoSpec.inv).base
              ⟨z, hz⟩) = z
            rw [Iso.hom_inv_id]; rfl⟩)
        fun V => ?_
      let mV : Spec Γ(V.1.toScheme, ⊤) ⟶ Z := V.1.toScheme.isoSpec.inv ≫ V.1.ι
      have hm := haff Γ(V.1.toScheme, ⊤) (mV ≫ a) (mV ≫ b)
        ((Category.assoc mV a (specHom pR)).trans
          ((congrArg (mV ≫ ·) e).trans (Category.assoc mV b (specHom pR)).symm))
      exact eq_of_heq <|
        (mu2_res_heq F rfl he'.symm (secCast_heq F he' _)).trans <|
        (F.res_comp mV a _ _).trans (hm.trans (F.res_comp mV b _ _).symm)
  refine ⟨s, eq_of_heq ((resEq_heq F _ _ s).trans
      ((heq_of_eq (hs ())).trans (secCast_heq F _ s₀))),
    fun s' hs' => hsuniq s' fun _ => eq_of_heq <|
      (resEq_heq F _ _ s').symm.trans ((heq_of_eq hs').trans (secCast_heq F _ s₀).symm)⟩

private lemma affine_mu2Torsor_rep_of_triv (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] (hSurjS : Function.Surjective (PrimeSpectrum.comap (algebraMap R S)))
    (h2 : IsUnit (2 : R)) (F : Mu2Torsor (Spec (CommRingCat.of R)))
    (t₀ : F.sec (specHom (algebraMap R S))) :
    ∃ (A : CommRingCat.{0}) (p : Spec A ⟶ Spec (CommRingCat.of R)) (e : F.sec p),
      Etale p ∧ IsFinite p ∧ Surjective p ∧
      ∀ (W : Scheme.{0}) (q : W ⟶ Spec (CommRingCat.of R)) (s : F.sec q),
        ∃! g : W ⟶ Spec A, g ≫ p = q ∧ F.res g p e ≍ s := by
  let πS : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) := specHom (algebraMap R S)
  have _ : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_comap_surjective hSurjS
  -- Extract transition 1-cocycle `ζ : S ⊗[R] S`
  let iL : S →+* S ⊗[R] S := (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S).toRingHom
  let iR : S →+* S ⊗[R] S := (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toRingHom
  let qSS : Spec (CommRingCat.of (S ⊗[R] S)) ⟶ Spec (CommRingCat.of R) :=
    specHom (algebraMap R (S ⊗[R] S))
  have eiL : specHom iL ≫ πS = qSS :=
    specHom_algHom_comp (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S)
  have eiR : specHom iR ≫ πS = qSS :=
    specHom_algHom_comp (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S)
  obtain ⟨ζsec, hζsec, _⟩ := F.free_trans qSS (resEq F (specHom iL) eiL t₀)
    (resEq F (specHom iR) eiR t₀)
  let ζ : S ⊗[R] S := specToSec.symm ζsec.1
  have hsq : ζ ^ 2 = 1 := by
    dsimp [ζ]; rw [← map_pow, ζsec.2, map_one]
  have hζeq : specMu2 ζ hsq = ζsec :=
    Subtype.ext (RingEquiv.apply_symm_apply specToSec ζsec.1)
  have hζpull : ∀ {B : Type} [CommRing B] [Algebra R B] (f : S ⊗[R] S →ₐ[R] B),
      let qB : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) := specHom (algebraMap R B)
      F.act qB (specMu2 (f ζ) (by rw [← map_pow, hsq, map_one]))
        (resEq F (specHom (f.toRingHom.comp iL))
          (specHom_algHom_comp (f.comp Algebra.TensorProduct.includeLeft)) t₀) =
      resEq F (specHom (f.toRingHom.comp iR))
        (specHom_algHom_comp (f.comp Algebra.TensorProduct.includeRight)) t₀ := fun {B} _ _ f => by
    intro qB
    have ef : specHom f.toRingHom ≫ qSS = qB := specHom_algHom_comp f
    have h := congrArg (resEq F (specHom f.toRingHom) ef) hζsec
    rw [resEq_act, ← hζeq, mu2Map_specHom_specMu2, resEq_comp, resEq_comp] at h
    have e1 : specHom f.toRingHom ≫ specHom iL = specHom (f.toRingHom.comp iL) :=
      specHom_comp _ _
    have e2 : specHom f.toRingHom ≫ specHom iR = specHom (f.toRingHom.comp iR) :=
      specHom_comp _ _
    refine Eq.trans ?_ (h.trans ?_)
    · congr 1; exact eq_of_heq ((resEq_heq F _ _ t₀).trans
        ((mu2_res_heq F e1.symm rfl HEq.rfl).trans (resEq_heq F _ _ t₀).symm))
    · exact eq_of_heq ((resEq_heq F _ _ t₀).trans
        ((mu2_res_heq F e2 rfl HEq.rfl).trans (resEq_heq F _ _ t₀).symm))
  have hcoc : face13 R S ζ = face23 R S ζ * face12 R S ζ := by
    let B := S ⊗[R] (S ⊗[R] S)
    let qB : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) := specHom (algebraMap R B)
    have h12 := hζpull (face12 R S)
    have h23 := hζpull (face23 R S)
    have h13 := hζpull (face13 R S)
    have ec1 : (face12 R S).toRingHom.comp iL = (face13 R S).toRingHom.comp iL := by
      ext s; simp [face12, face13, iL]
    have ec2 : (face23 R S).toRingHom.comp iL = (face12 R S).toRingHom.comp iR := by
      ext s; simp [face23, face12, iL, iR]
    have ec3 : (face23 R S).toRingHom.comp iR = (face13 R S).toRingHom.comp iR := by
      ext s; simp [face23, face13, iR]
    have r1 : resEq F (specHom ((face12 R S).toRingHom.comp iL))
        (specHom_algHom_comp ((face12 R S).comp Algebra.TensorProduct.includeLeft)) t₀ =
        resEq F (specHom ((face13 R S).toRingHom.comp iL))
          (specHom_algHom_comp ((face13 R S).comp Algebra.TensorProduct.includeLeft)) t₀ :=
      eq_of_heq ((resEq_heq F _ _ t₀).trans
        ((mu2_res_heq F (congrArg specHom ec1) rfl HEq.rfl).trans (resEq_heq F _ _ t₀).symm))
    have r2 : resEq F (specHom ((face23 R S).toRingHom.comp iL))
        (specHom_algHom_comp ((face23 R S).comp Algebra.TensorProduct.includeLeft)) t₀ =
        resEq F (specHom ((face12 R S).toRingHom.comp iR))
          (specHom_algHom_comp ((face12 R S).comp Algebra.TensorProduct.includeRight)) t₀ :=
      eq_of_heq ((resEq_heq F _ _ t₀).trans
        ((mu2_res_heq F (congrArg specHom ec2) rfl HEq.rfl).trans (resEq_heq F _ _ t₀).symm))
    have r3 : resEq F (specHom ((face23 R S).toRingHom.comp iR))
        (specHom_algHom_comp ((face23 R S).comp Algebra.TensorProduct.includeRight)) t₀ =
        resEq F (specHom ((face13 R S).toRingHom.comp iR))
          (specHom_algHom_comp ((face13 R S).comp Algebra.TensorProduct.includeRight)) t₀ :=
      eq_of_heq ((resEq_heq F _ _ t₀).trans
        ((mu2_res_heq F (congrArg specHom ec3) rfl HEq.rfl).trans (resEq_heq F _ _ t₀).symm))
    have h23' : F.act qB (mu2Mul (specMu2 (face23 R S ζ) (by rw [← map_pow, hsq, map_one]))
          (specMu2 (face12 R S ζ) (by rw [← map_pow, hsq, map_one])))
        (resEq F (specHom ((face13 R S).toRingHom.comp iL))
          (specHom_algHom_comp ((face13 R S).comp
            (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S))) t₀) =
        resEq F (specHom ((face13 R S).toRingHom.comp iR))
          (specHom_algHom_comp ((face13 R S).comp
            (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S))) t₀ := by
      rw [F.mul_act]
      have h12a : F.act qB (specMu2 (face12 R S ζ) (by rw [← map_pow, hsq, map_one]))
          (resEq F (specHom ((face13 R S).toRingHom.comp iL))
            (specHom_algHom_comp ((face13 R S).comp
              (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S))) t₀) =
          resEq F (specHom ((face23 R S).toRingHom.comp iL))
            (specHom_algHom_comp ((face23 R S).comp
              (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] S))) t₀ :=
        ((congrArg (F.act qB _) r1.symm).trans h12).trans r2.symm
      rw [h12a]; exact h23.trans r3
    have hmu := (F.free_trans qB _ _).unique h13 h23'
    exact specToSec.injective (by
      have hv := congrArg Subtype.val hmu
      dsimp only [specMu2, mu2Mul] at hv
      rwa [← map_mul] at hv)
  -- Natural bijection between `F.sec (specHom (algebraMap R D))` and descent data `ε : S ⊗[R] D`
  have hD_fwd : ∀ (D : Type) [CommRing D] [Algebra R D]
      (s : F.sec (specHom (algebraMap R D))),
      ∃! ε : {e : S ⊗[R] D // e ^ 2 = 1 ∧
        coface23D R S D e = coface12D R S D ζ * coface13D R S D e},
        resEq F (specHom (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D).toRingHom)
          (specHom_algHom_comp (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D)) s =
        F.act (specHom (algebraMap R (S ⊗[R] D))) (specMu2 ε.1 ε.2.1)
          (resEq F (specHom (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D).toRingHom)
            (specHom_algHom_comp (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D)) t₀) :=
    fun D _ _ s => by
    let pL : S →+* S ⊗[R] D := (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D).toRingHom
    let pR : D →+* S ⊗[R] D := (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D).toRingHom
    let qSD : Spec (CommRingCat.of (S ⊗[R] D)) ⟶ Spec (CommRingCat.of R) :=
      specHom (algebraMap R (S ⊗[R] D))
    obtain ⟨esec, hesec, heuniq⟩ := F.free_trans qSD
      (resEq F (specHom pL)
        (specHom_algHom_comp (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D)) t₀)
      (resEq F (specHom pR)
        (specHom_algHom_comp (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D)) s)
    let ε : S ⊗[R] D := specToSec.symm esec.1
    have hε2 : ε ^ 2 = 1 := by dsimp [ε]; rw [← map_pow, esec.2, map_one]
    have hεm : specMu2 ε hε2 = esec := Subtype.ext (RingEquiv.apply_symm_apply specToSec esec.1)
    have hεc : coface23D R S D ε = coface12D R S D ζ * coface13D R S D ε := by
      let B := S ⊗[R] (S ⊗[R] D)
      let qB : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) := specHom (algebraMap R B)
      have pullE : ∀ f : S ⊗[R] D →ₐ[R] B,
          F.act qB (specMu2 (f ε) (by rw [← map_pow, hε2, map_one]))
            (resEq F (specHom (f.toRingHom.comp pL))
              (specHom_algHom_comp (f.comp
                (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D))) t₀) =
          resEq F (specHom (f.toRingHom.comp pR))
            (specHom_algHom_comp (f.comp
              (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D))) s := fun f => by
        have ef : specHom f.toRingHom ≫ qSD = qB := specHom_algHom_comp f
        have h := congrArg (resEq F (specHom f.toRingHom) ef) hesec
        rw [resEq_act, ← hεm, mu2Map_specHom_specMu2, resEq_comp, resEq_comp] at h
        refine Eq.trans ?_ (h.trans ?_)
        · congr 1; exact eq_of_heq ((resEq_heq F _ _ t₀).trans
            ((mu2_res_heq F (specHom_comp _ _).symm rfl HEq.rfl).trans (resEq_heq F _ _ t₀).symm))
        · exact eq_of_heq ((resEq_heq F _ _ s).trans
            ((mu2_res_heq F (specHom_comp _ _) rfl HEq.rfl).trans (resEq_heq F _ _ s).symm))
      have h13 := pullE (coface13D R S D)
      have h23 := pullE (coface23D R S D)
      have h12 := hζpull (coface12D R S D)
      have erR : (coface13D R S D).toRingHom.comp pR = (coface23D R S D).toRingHom.comp pR := by
        ext d; simp [coface13D, coface23D, pR]
      have er1 : (coface12D R S D).toRingHom.comp iL = (coface13D R S D).toRingHom.comp pL := by
        ext x; simp [coface12D, coface13D, iL, pL]
      have er2 : (coface12D R S D).toRingHom.comp iR = (coface23D R S D).toRingHom.comp pL := by
        ext x; simp [coface12D, coface23D, iR, pL]
      let x₁ := resEq F (specHom ((coface13D R S D).toRingHom.comp pL))
        (specHom_algHom_comp ((coface13D R S D).comp
          (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D))) t₀
      let x₂ := resEq F (specHom ((coface23D R S D).toRingHom.comp pL))
        (specHom_algHom_comp ((coface23D R S D).comp
          (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D))) t₀
      have h12' : F.act qB (specMu2 (coface12D R S D ζ)
          (by rw [← map_pow, hsq, map_one])) x₁ = x₂ := by
        refine Eq.trans ?_ (h12.trans ?_)
        · exact congrArg (F.act qB _) (eq_of_heq ((resEq_heq F _ _ t₀).trans
            ((mu2_res_heq F (congrArg specHom er1.symm) rfl HEq.rfl).trans
              (resEq_heq F _ _ t₀).symm)))
        · exact eq_of_heq ((resEq_heq F _ _ t₀).trans
            ((mu2_res_heq F (congrArg specHom er2) rfl HEq.rfl).trans (resEq_heq F _ _ t₀).symm))
      have hcomb : F.act qB (mu2Mul (specMu2 (coface23D R S D ε)
            (by rw [← map_pow, hε2, map_one]))
          (specMu2 (coface12D R S D ζ) (by rw [← map_pow, hsq, map_one]))) x₁ =
          F.act qB (specMu2 (coface13D R S D ε) (by rw [← map_pow, hε2, map_one])) x₁ := by
        rw [F.mul_act, h12']
        refine h23.trans (Eq.trans ?_ h13.symm)
        exact eq_of_heq ((resEq_heq F _ _ s).trans
          ((mu2_res_heq F (congrArg specHom erR.symm) rfl HEq.rfl).trans
            (resEq_heq F _ _ s).symm))
      have heq1 : coface23D R S D ε * coface12D R S D ζ = coface13D R S D ε :=
        specToSec.injective (by
          have hv := congrArg Subtype.val ((F.free_trans qB x₁ _).unique hcomb rfl)
          dsimp only [specMu2, mu2Mul] at hv
          rwa [← map_mul] at hv)
      have hζ2 : coface12D R S D ζ * coface12D R S D ζ = 1 := by
        rw [← map_mul, ← sq, hsq, map_one]
      calc coface23D R S D ε
          = coface23D R S D ε * (coface12D R S D ζ * coface12D R S D ζ) := by rw [hζ2, mul_one]
        _ = coface12D R S D ζ * (coface23D R S D ε * coface12D R S D ζ) := by ring
        _ = coface12D R S D ζ * coface13D R S D ε := by rw [heq1]
    refine ⟨⟨ε, hε2, hεc⟩, (by dsimp only; rw [hεm]; exact hesec.symm),
      fun ε' hε' => Subtype.ext ?_⟩
    have hm := heuniq (specMu2 ε'.1 ε'.2.1) hε'.symm
    exact specToSec.injective (by rw [← hεm] at hm; exact congrArg Subtype.val hm)
  have hD_bwd := fun (D : Type) [CommRing D] [Algebra R D] ε =>
    affine_mu2Torsor_desc_bwd F t₀ ζ hsq hζpull D ε
  -- Define representing algebra `A = descSubalgebra ζ hsq` and universal section `eA`
  let A := descSubalgebra ζ hsq
  have _ : Algebra.Etale R A := descSubalgebra_etale h2 ζ hsq hcoc
  have _ : Module.Finite R A := descSubalgebra_finite h2 ζ hsq hcoc
  let p : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) := specHom (algebraMap R A)
  have hpEt : Etale p := spec_map_etale inferInstance
  have hpFin : IsFinite p := spec_map_isFinite inferInstance
  have hpSurj : Surjective p :=
    spec_map_surjective (descSubalgebra_comap_surjective hSurjS ζ hsq)
  let εA := descSubalgebraHomEquiv h2 ζ hsq hcoc A (AlgHom.id R A)
  obtain ⟨eA, heA, _⟩ := hD_bwd A εA
  -- Universal property for affine `W = Spec D`:
  have hup_aff : ∀ (D : Type) [CommRing D]
      (q : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R)) (s : F.sec q),
      ∃! g : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of A),
        g ≫ p = q ∧ F.res g p eA ≍ s := fun D _ q s => by
    let fq : R →+* D := specRingHomOf q
    have hfq : specHom fq = q := specHom_specRingHomOf q
    let _ : Algebra R D := fq.toAlgebra
    let s' : F.sec (specHom (algebraMap R D)) := secCast F hfq.symm s
    obtain ⟨εs, hεs, _⟩ := hD_fwd D s'
    let hpull_eA : ∀ ψ : A →ₐ[R] D,
        (hD_fwd D (resEq F (specHom ψ.toRingHom) (specHom_algHom_comp ψ) eA)).choose =
          descSubalgebraHomEquiv h2 ζ hsq hcoc D ψ := fun ψ => by
      symm
      apply (hD_fwd D _).choose_spec.2
      let mψ : S ⊗[R] A →ₐ[R] S ⊗[R] D := Algebra.TensorProduct.map (AlgHom.id R S) ψ
      have h1 := congrArg (resEq F (specHom mψ.toRingHom) (specHom_algHom_comp mψ)) heA
      rw [resEq_act, mu2Map_specHom_specMu2, resEq_comp, resEq_comp] at h1
      have hcomm : mψ.toRingHom.comp
          (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom =
          (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D).toRingHom.comp ψ.toRingHom := by
        ext a; simp [mψ]
      have hcommL : mψ.toRingHom.comp
          (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] A).toRingHom =
          (Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] D).toRingHom := by
        ext x; simp [mψ]
      have hLHS : resEq F
          (specHom (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D).toRingHom)
          (specHom_algHom_comp (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D))
          (resEq F (specHom ψ.toRingHom) (specHom_algHom_comp ψ) eA) =
          resEq F (specHom mψ.toRingHom ≫
            specHom (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom)
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
              (specHom_algHom_comp
                (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A))).trans
              (specHom_algHom_comp mψ))) eA := by
        rw [resEq_comp]
        exact eq_of_heq <| (resEq_heq F _ _ eA).trans <|
          (mu2_res_heq F ((specHom_comp _ _).trans
            ((congrArg specHom hcomm.symm).trans (specHom_comp _ _).symm)) rfl HEq.rfl).trans
          (resEq_heq F _ _ eA).symm
      rw [hLHS, h1]
      have hεcomp : (descSubalgebraHomEquiv h2 ζ hsq hcoc D ψ).1 = mψ εA.1 := by
        have h0 := descSubalgebraHomEquiv_comp h2 ζ hsq hcoc ψ (AlgHom.id R A)
        rwa [ψ.comp_id] at h0
      congr 1
      · apply Subtype.ext; dsimp [specMu2]; rw [hεcomp]
      · exact eq_of_heq <| (resEq_heq F _ _ t₀).trans <|
          (mu2_res_heq F ((specHom_comp _ _).trans (congrArg specHom hcommL)) rfl HEq.rfl).trans
          (resEq_heq F _ _ t₀).symm
    let ψ₀ : A →ₐ[R] D := (descSubalgebraHomEquiv h2 ζ hsq hcoc D).symm εs
    have hψ₀p : specHom ψ₀.toRingHom ≫ p = q := by
      rw [← hfq]; exact specHom_algHom_comp ψ₀
    have hψ₀s : F.res (specHom ψ₀.toRingHom) p eA ≍ s := by
      have hss : resEq F (specHom ψ₀.toRingHom) (specHom_algHom_comp ψ₀) eA = s' := by
        apply (hD_bwd D εs).unique
        · have hc := (hD_fwd D (resEq F (specHom ψ₀.toRingHom)
            (specHom_algHom_comp ψ₀) eA)).choose_spec.1
          have heq : (hD_fwd D (resEq F (specHom ψ₀.toRingHom)
            (specHom_algHom_comp ψ₀) eA)).choose = εs := by
            rw [hpull_eA ψ₀]; exact (descSubalgebraHomEquiv h2 ζ hsq hcoc D).apply_symm_apply εs
          rw [heq] at hc; exact hc
        · exact hεs
      exact (resEq_heq F _ _ eA).symm.trans ((heq_of_eq hss).trans (secCast_heq F _ s))
    refine ⟨specHom ψ₀.toRingHom, ⟨hψ₀p, hψ₀s⟩, fun g ⟨hgp, hgs⟩ => ?_⟩
    let fg : A →+* D := specRingHomOf g
    have hfg : specHom fg = g := specHom_specRingHomOf g
    have hfgc : fg.comp (algebraMap R A) = algebraMap R D :=
      specHom_injective (by rw [← specHom_comp, hfg, hgp, ← hfq]; rfl)
    let ψ : A →ₐ[R] D := { toRingHom := fg, commutes' := fun r => congrArg (fun fn => fn r) hfgc }
    have hres_eq : resEq F (specHom ψ.toRingHom) (specHom_algHom_comp ψ) eA = s' :=
      eq_of_heq <| (resEq_heq F _ _ eA).trans <|
        (mu2_res_heq F hfg rfl HEq.rfl).trans (hgs.trans (secCast_heq F _ s).symm)
    have hψε : descSubalgebraHomEquiv h2 ζ hsq hcoc D ψ = εs := by
      rw [← hpull_eA ψ, hres_eq]
      exact ((hD_fwd D s').choose_spec.2 εs hεs).symm
    have hψeq : ψ = ψ₀ := (descSubalgebraHomEquiv h2 ζ hsq hcoc D).injective
      (hψε.trans ((descSubalgebraHomEquiv h2 ζ hsq hcoc D).apply_symm_apply εs).symm)
    rw [← hfg, show fg = ψ.toRingHom from rfl, hψeq]
  -- Extend universal property from affine `Spec D` to arbitrary `W : Scheme.{0}`:
  exact ⟨CommRingCat.of A, p, eA, hpEt, hpFin, hpSurj, affine_mu2Torsor_extend_up p eA hup_aff⟩

/-- Affine representability: every `Mu2Torsor` over `Spec R` (with `IsUnit (2 : R)`) is represented
by a finite etale surjective `Spec A ⟶ Spec R`. -/
private lemma affine_mu2Torsor_rep (R : Type) [CommRing R] (h2 : IsUnit (2 : R))
    (F : Mu2Torsor (Spec (CommRingCat.of R))) :
    ∃ (A : CommRingCat.{0}) (p : Spec A ⟶ Spec (CommRingCat.of R)) (e : F.sec p),
      Etale p ∧ IsFinite p ∧ Surjective p ∧
      ∀ (W : Scheme.{0}) (q : W ⟶ Spec (CommRingCat.of R)) (s : F.sec q),
        ∃! g : W ⟶ Spec A, g ≫ p = q ∧ F.res g p e ≍ s := by
  choose U u y hEt hy hne using F.loc_nonempty
  obtain ⟨n, Sn, φn, idx, gn, hgn, hEtSn, hSurjSn⟩ :=
    exists_finite_prod_etale_cover (CommRingCat.of R) U u hEt (fun t => ⟨t, y t, hy t⟩)
  let _ : ∀ k : Fin n, Algebra R (Sn k) := fun k => (φn k).hom.toAlgebra
  let S : Type := ∀ k : Fin n, Sn k
  have _ : Algebra.Etale R S := algebra_etale_pi (fun k => Sn k) hEtSn
  have hSurjS : Function.Surjective (PrimeSpectrum.comap (algebraMap R S)) := fun x => by
    obtain ⟨k, yk, hyk⟩ := hSurjSn x
    exact ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun k => (Sn k : Type)) k) yk,
      PrimeSpectrum.ext (by
        change Ideal.comap (algebraMap R (Sn k)) yk.asIdeal = x.asIdeal
        exact congrArg PrimeSpectrum.asIdeal hyk)⟩
  let πS : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) := specHom (algebraMap R S)
  let jk : ∀ k : Fin n, Spec (Sn k) ⟶ Spec (CommRingCat.of S) :=
    fun k => Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j => (Sn j : Type)) k))
  have hcovS := pi_spec_open_cover (fun k => (Sn k : Type))
  have hjkOpen : ∀ k : Fin n, IsOpenImmersion (jk k) := hcovS.1
  have hjkEt : ∀ k : Fin n, Etale (jk k) := fun k => by have _ := hjkOpen k; infer_instance
  let sk : ∀ k : Fin n, F.sec (jk k ≫ πS) := fun k =>
    resEq F (gn k) (by
      rw [hgn k]
      change Spec.map (φn k) =
        Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j => (Sn j : Type)) k)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R S))
      rw [← Spec.map_comp]; rfl) (hne (idx k)).some
  obtain ⟨t₀, _, _⟩ := F.sheaf πS (fun k => Spec (Sn k)) jk hjkEt hcovS.2 sk
    fun k₁ k₂ Z a b e => by
      by_cases hk : k₁ = k₂
      · subst hk
        have _ : Mono (jk k₁) := by have _ := hjkOpen k₁; infer_instance
        have hab : a = b := (cancel_mono (jk k₁)).mp e
        subst hab
        exact HEq.rfl
      · let e₁ : S := fun j => if j = k₁ then 1 else 0
        have he1_k1 : Pi.evalRingHom (fun j => (Sn j : Type)) k₁ e₁ = 1 := if_pos rfl
        have he1_k2 : Pi.evalRingHom (fun j => (Sn j : Type)) k₂ e₁ = 0 := if_neg (Ne.symm hk)
        have hcomp1 : (a ≫ jk k₁).appTop.hom (specToSec e₁) = 1 := by
          rw [Scheme.Hom.comp_appTop]
          change a.appTop.hom
            ((specHom (Pi.evalRingHom (fun j => (Sn j : Type)) k₁)).appTop.hom (specToSec e₁)) = 1
          rw [specHom_appTop_specToSec (B := (Sn k₁ : Type)), he1_k1, map_one, map_one]
        have hcomp2 : (b ≫ jk k₂).appTop.hom (specToSec e₁) = 0 := by
          rw [Scheme.Hom.comp_appTop]
          change b.appTop.hom
            ((specHom (Pi.evalRingHom (fun j => (Sn j : Type)) k₂)).appTop.hom (specToSec e₁)) = 0
          rw [specHom_appTop_specToSec (B := (Sn k₂ : Type)), he1_k2, map_zero, map_zero]
        have h10 : (1 : Γ(Z, ⊤)) = 0 := by rw [← hcomp1, e, hcomp2]
        have he' : a ≫ jk k₁ ≫ πS = b ≫ jk k₂ ≫ πS := by
          rw [← Category.assoc, e, Category.assoc]
        refine (secCast_heq F he' (F.res a _ (sk k₁))).symm.trans (heq_of_eq ?_)
        obtain ⟨ζ, hζ, _⟩ := F.free_trans _ (secCast F he' (F.res a _ (sk k₁)))
          (F.res b _ (sk k₂))
        have hζ1 : ζ = mu2One Z :=
          Subtype.ext (@Subsingleton.elim Γ(Z, ⊤) (subsingleton_of_zero_eq_one h10.symm) _ _)
        rw [← hζ, hζ1, F.one_act]
  exact affine_mu2Torsor_rep_of_triv R S hSurjS h2 F t₀

private lemma global_mu2Torsor_rep (T : ComplexScheme) (F : Mu2Torsor T.left) :
    ∃ (P : Scheme.{0}) (p : P ⟶ T.left) (e : F.sec p),
      Etale p ∧ IsFinite p ∧ Surjective p ∧
      ∀ (W : Scheme.{0}) (q : W ⟶ T.left) (s : F.sec q),
        ∃! g : W ⟶ P, g ≫ p = q ∧ F.res g p e ≍ s := by
  refine glue_local_finite_etale_rep T.left F.sec F.res F.res_id F.res_comp
    (fun {_} h {_} V v hvO => F.sheaf h V v (fun i => by have _ := hvO i; infer_instance))
    fun U => ?_
  have _ : IsAffine U.1.toScheme := U.2
  let R : CommRingCat.{0} := Γ(U.1.toScheme, ⊤)
  let iU : U.1.toScheme ≅ Spec R := U.1.toScheme.isoSpec
  have h2R : IsUnit (2 : R) := isUnit_two_of_toBase (U.1.ι ≫ T.hom)
  let FU : Mu2Torsor (Spec R) := pullMu2 (iU.inv ≫ U.1.ι) F
  obtain ⟨A, pA, eA, hpEt, hpFin, hpSurj, hup⟩ := affine_mu2Torsor_rep R h2R FU
  have _ := hpEt; have _ := hpFin; have _ := hpSurj
  let p : Spec A ⟶ U.1.toScheme := pA ≫ iU.inv
  have ep : p ≫ U.1.ι = pA ≫ iU.inv ≫ U.1.ι := Category.assoc pA iU.inv U.1.ι
  let e : F.sec (p ≫ U.1.ι) := secCast F ep.symm eA
  refine ⟨A, p, e, inferInstance, inferInstance, inferInstance, fun W q s => ?_⟩
  have eq' : (q ≫ iU.hom) ≫ iU.inv ≫ U.1.ι = q ≫ U.1.ι := by
    rw [Category.assoc, ← Category.assoc iU.hom, Iso.hom_inv_id, Category.id_comp]
  obtain ⟨g, ⟨hgp, hgs⟩, hguniq⟩ := hup W (q ≫ iU.hom) (secCast F eq'.symm s)
  have hres_iff : ∀ (g' : W ⟶ Spec A),
      g' ≫ pA = q ≫ iU.hom ↔ g' ≫ p = q := fun g' =>
    ⟨fun h => by dsimp [p]; rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id],
     fun h => by
       have := congrArg (· ≫ iU.hom) h
       dsimp only [p] at this
       rwa [Category.assoc g', Category.assoc pA, Iso.inv_hom_id, Category.comp_id] at this⟩
  have hsec_iff : ∀ (g' : W ⟶ Spec A),
      FU.res g' pA eA ≍ secCast F eq'.symm s ↔ F.res g' (p ≫ U.1.ι) e ≍ s := fun g' => by
    have h1 : FU.res g' pA eA ≍ F.res g' (p ≫ U.1.ι) e :=
      (secCast_heq F (Category.assoc g' pA (iU.inv ≫ U.1.ι)).symm _).trans
        (mu2_res_heq F rfl ep.symm (secCast_heq F ep.symm eA).symm)
    have h2 : secCast F eq'.symm s ≍ s := secCast_heq F eq'.symm s
    exact ⟨fun h => h1.symm.trans (h.trans h2), fun h => h1.trans (h.trans h2.symm)⟩
  exact ⟨g, ⟨(hres_iff g).mp hgp, (hsec_iff g).mp hgs⟩,
    fun g' ⟨h1, h2⟩ => hguniq g' ⟨(hres_iff g').mpr h1, (hsec_iff g').mpr h2⟩⟩

/-
Section 7: The Deligne-Mumford stack `bmu2Stack = B μ₂`, the connected linear algebraic group
`gmGroup = GL_{1,ℂ}`, the Kummer action `kummerAction`, and `theorem OMA.disproof`.
-/

/-- Small morphism type in the fiber groupoid of `B μ₂` over `T`. -/
private def Bmu2Mor {T : ComplexScheme} (F G : Mu2Torsor T.left) : Type :=
  @Shrink.{0} (Mu2Hom F G) (mu2Hom_small F G)

private noncomputable def bmu2MorEquiv {T : ComplexScheme} (F G : Mu2Torsor T.left) :
    Mu2Hom F G ≃ Bmu2Mor F G :=
  @equivShrink (Mu2Hom F G) (mu2Hom_small F G)

private noncomputable abbrev bmu2Groupoid (T : ComplexScheme) :
    Groupoid.{0} (Mu2Torsor T.left) where
  Hom := fun F G => Bmu2Mor F G
  id := fun F => bmu2MorEquiv F F (mu2HomId F)
  comp := fun {F G H} α β =>
    bmu2MorEquiv F H (mu2HomComp ((bmu2MorEquiv F G).symm α) ((bmu2MorEquiv G H).symm β))
  id_comp := fun {F G} α => by
    rw [(bmu2MorEquiv F F).symm_apply_apply]; exact (bmu2MorEquiv F G).apply_symm_apply α
  comp_id := fun {F G} α => by
    rw [(bmu2MorEquiv G G).symm_apply_apply]; exact (bmu2MorEquiv F G).apply_symm_apply α
  assoc := fun {F G H K} α β γ => by
    apply (bmu2MorEquiv F K).symm.injective
    simp only [Equiv.symm_apply_apply]; rfl
  inv := fun {F G} α => bmu2MorEquiv G F (mu2HomInv ((bmu2MorEquiv F G).symm α))
  inv_comp := fun {F G} α => by
    apply (bmu2MorEquiv G G).symm.injective
    simp only [Equiv.symm_apply_apply, mu2Hom_inv_comp]
  comp_inv := fun {F G} α => by
    apply (bmu2MorEquiv F F).symm.injective
    simp only [Equiv.symm_apply_apply, mu2Hom_comp_inv]

private lemma bmu2_comp_unshrink {T : ComplexScheme} {F G H : Mu2Torsor T.left}
    (α : letI := bmu2Groupoid T; F ⟶ G) (β : letI := bmu2Groupoid T; G ⟶ H) :
    (bmu2MorEquiv F H).symm (letI := bmu2Groupoid T; α ≫ β) =
      mu2HomComp ((bmu2MorEquiv F G).symm α) ((bmu2MorEquiv G H).symm β) :=
  (bmu2MorEquiv F H).symm_apply_apply _

private lemma bmu2_mor_ext {T : ComplexScheme} {F G : Mu2Torsor T.left}
    (α β : letI := bmu2Groupoid T; F ⟶ G)
    (h : ∀ {W : Scheme.{0}} (m : W ⟶ T.left) (s : F.sec m),
      ((bmu2MorEquiv F G).symm α).app m s = ((bmu2MorEquiv F G).symm β).app m s) : α = β :=
  (bmu2MorEquiv F G).symm.injective (mu2Hom_ext fun m s => h m s)

private lemma bmu2_id_unshrink {T : ComplexScheme} (F : Mu2Torsor T.left) :
    (bmu2MorEquiv F F).symm (letI := bmu2Groupoid T; 𝟙 F) = mu2HomId F :=
  (bmu2MorEquiv F F).symm_apply_apply _

private noncomputable def bmu2IsoOfHom {T : ComplexScheme} {F G : Mu2Torsor T.left}
    (α : Mu2Hom F G) :
    letI := bmu2Groupoid T
    F ≅ G :=
  letI := bmu2Groupoid T
  { hom := bmu2MorEquiv F G α
    inv := bmu2MorEquiv G F (mu2HomInv α)
    hom_inv_id := bmu2_mor_ext _ _ fun m s => by
      rw [bmu2_comp_unshrink, bmu2_id_unshrink, (bmu2MorEquiv F G).symm_apply_apply,
        (bmu2MorEquiv G F).symm_apply_apply, mu2Hom_comp_inv]
    inv_hom_id := bmu2_mor_ext _ _ fun m s => by
      rw [bmu2_comp_unshrink, bmu2_id_unshrink, (bmu2MorEquiv F G).symm_apply_apply,
        (bmu2MorEquiv G F).symm_apply_apply, mu2Hom_inv_comp] }

private noncomputable abbrev bmu2Pull {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂) :
    letI := bmu2Groupoid T₂
    letI := bmu2Groupoid T₁
    Mu2Torsor T₂.left ⥤ Mu2Torsor T₁.left :=
  letI := bmu2Groupoid T₂
  letI := bmu2Groupoid T₁
  { obj := fun F => pullMu2 f.left F
    map := fun {F G} α => bmu2MorEquiv _ _ (pullMu2Hom f.left ((bmu2MorEquiv F G).symm α))
    map_id := fun F => bmu2_mor_ext _ _ fun m s => by
      rw [bmu2_id_unshrink, (bmu2MorEquiv _ _).symm_apply_apply, bmu2_id_unshrink]; rfl
    map_comp := fun {F G H} α β => bmu2_mor_ext _ _ fun m s => by
      simp only [bmu2_comp_unshrink, Equiv.symm_apply_apply]; rfl }

private noncomputable def bmu2PullIdHom {T : ComplexScheme} (F : Mu2Torsor T.left) :
    Mu2Hom (pullMu2 (𝟙 T.left) F) F where
  app := fun h s => secCast F (Category.comp_id h) s
  natural := fun k h s => eq_of_heq <| (secCast_heq F _ _).trans <|
    (secCast_heq F (Category.assoc k h (𝟙 T.left)).symm _).trans
    (mu2_res_heq F rfl (Category.comp_id h).symm (secCast_heq F _ s).symm)
  equivar := fun h a s => secCast_act F (Category.comp_id h) a s

private noncomputable def bmu2PullCompHom {T₁ T₂ T₃ : ComplexScheme}
    (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) (F : Mu2Torsor T₃.left) :
    Mu2Hom (pullMu2 (f.left ≫ g.left) F) (pullMu2 f.left (pullMu2 g.left F)) where
  app := fun h s => secCast F (Category.assoc h f.left g.left).symm s
  natural := fun k h s => eq_of_heq <| (secCast_heq F _ _).trans <|
    (secCast_heq F (Category.assoc k h (f.left ≫ g.left)).symm _).trans <|
    (mu2_res_heq F rfl (Category.assoc h f.left g.left) (secCast_heq F _ s).symm).trans <|
    (secCast_heq F (Category.assoc k (h ≫ f.left) g.left).symm _).symm.trans
    (secCast_heq F (congrArg (· ≫ g.left) (Category.assoc k h f.left).symm) _).symm
  equivar := fun h a s => secCast_act F (Category.assoc h f.left g.left).symm a s

private lemma bmu2_eqToHom_pull {T₁ T₂ : ComplexScheme} {f₁ f₂ : T₁ ⟶ T₂} (e : f₁ = f₂)
    (F : Mu2Torsor T₂.left) {W : Scheme.{0}} (h : W ⟶ T₁.left) (s : F.sec (h ≫ f₁.left)) :
    ((bmu2MorEquiv (pullMu2 f₁.left F) (pullMu2 f₂.left F)).symm
      (letI := bmu2Groupoid T₁
       letI := bmu2Groupoid T₂
       eqToHom (congrArg (fun k : T₁ ⟶ T₂ => (bmu2Pull k).obj F) e))).app h s =
      secCast F (congrArg (fun k : T₁ ⟶ T₂ => h ≫ k.left) e) s := by
  subst e
  exact congrArg (fun γ => γ.app h s)
    ((bmu2MorEquiv (pullMu2 f₁.left F) (pullMu2 f₁.left F)).symm_apply_apply _)

/-- The fibered groupoid of etale `μ₂`-torsors on `ComplexScheme`. -/
private noncomputable abbrev bmu2Fib : FiberedGroupoidC where
  Obj := fun T => Mu2Torsor T.left
  objGroupoid := bmu2Groupoid
  pull := bmu2Pull
  pullId := fun T =>
    letI := bmu2Groupoid T
    NatIso.ofComponents (fun F => bmu2IsoOfHom (bmu2PullIdHom F)) fun {F G} α =>
      bmu2_mor_ext _ _ fun h s => by
        rw [bmu2_comp_unshrink, bmu2_comp_unshrink]
        change ((bmu2MorEquiv _ G).symm (bmu2MorEquiv _ G (bmu2PullIdHom G))).app h
            (((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _
              (pullMu2Hom (𝟙 T.left) ((bmu2MorEquiv F G).symm α)))).app h s) =
          ((bmu2MorEquiv F G).symm α).app h
            (((bmu2MorEquiv _ F).symm (bmu2MorEquiv _ F (bmu2PullIdHom F))).app h s)
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact (mu2Hom_secCast ((bmu2MorEquiv F G).symm α) (Category.comp_id h) s).symm
  pullComp := fun {T₁ T₂ T₃} f g =>
    letI := bmu2Groupoid T₁
    letI := bmu2Groupoid T₂
    letI := bmu2Groupoid T₃
    NatIso.ofComponents (fun F => bmu2IsoOfHom (bmu2PullCompHom f g F)) fun {F G} α =>
      bmu2_mor_ext _ _ fun h s => by
        rw [bmu2_comp_unshrink, bmu2_comp_unshrink]
        change ((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (bmu2PullCompHom f g G))).app h
            (((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _
              (pullMu2Hom (f ≫ g).left ((bmu2MorEquiv F G).symm α)))).app h s) =
          ((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (pullMu2Hom f.left
            ((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (pullMu2Hom g.left
              ((bmu2MorEquiv F G).symm α))))))).app h
            (((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (bmu2PullCompHom f g F))).app h s)
        simp only [Equiv.symm_apply_apply]
        dsimp only [pullMu2Hom, bmu2PullCompHom]
        exact (mu2Hom_secCast ((bmu2MorEquiv F G).symm α)
          (Category.assoc h f.left g.left).symm s).symm
  pullComp_id_left := fun f F => bmu2_mor_ext _ _ fun h s => by
    refine Eq.trans ?_ (bmu2_eqToHom_pull (Category.id_comp f) F h s).symm
    rw [bmu2_comp_unshrink]
    change ((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (bmu2PullIdHom _))).app h
      (((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (bmu2PullCompHom (𝟙 _) f F))).app h s) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    dsimp only [bmu2PullCompHom, bmu2PullIdHom]
    exact eq_of_heq ((secCast_heq F (congrArg (· ≫ f.left) (Category.comp_id h)) _).trans
      ((secCast_heq F (Category.assoc h (𝟙 _) f.left).symm s).trans (secCast_heq F _ s).symm))
  pullComp_id_right := fun f F => bmu2_mor_ext _ _ fun h s => by
    refine Eq.trans ?_ (bmu2_eqToHom_pull (Category.comp_id f) F h s).symm
    rw [bmu2_comp_unshrink]
    change ((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (pullMu2Hom f.left
      ((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (bmu2PullIdHom F)))))).app h
      (((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (bmu2PullCompHom f (𝟙 _) F))).app h s) = _
    simp only [Equiv.symm_apply_apply]
    dsimp only [bmu2PullCompHom, bmu2PullIdHom, pullMu2Hom]
    exact eq_of_heq ((secCast_heq F (Category.comp_id (h ≫ f.left)) _).trans
      ((secCast_heq F (Category.assoc h f.left (𝟙 _)).symm s).trans (secCast_heq F _ s).symm))
  pullComp_assoc := fun {T₁ T₂ T₃ T₄} f g k F => bmu2_mor_ext _ _ fun h s => by
    let _ := bmu2Groupoid T₁
    let _ := bmu2Groupoid T₂
    let _ := bmu2Groupoid T₃
    let _ := bmu2Groupoid T₄
    rw [bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink]
    dsimp only [mu2HomComp]
    change ((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (pullMu2Hom f.left
        ((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (bmu2PullCompHom g k F)))))).app h
        (((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (bmu2PullCompHom f (g ≫ k) F))).app h
          (((bmu2MorEquiv _ _).symm
            (eqToHom (congrArg (fun m => (bmu2Pull m).obj F) (Category.assoc f g k)))).app h s)) =
      ((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (bmu2PullCompHom f g (pullMu2 k.left F)))).app h
        (((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (bmu2PullCompHom (f ≫ g) k F))).app h s)
    have heqh := bmu2_eqToHom_pull (Category.assoc f g k) F h s
    simp only [Equiv.symm_apply_apply]
    dsimp only [bmu2PullCompHom, pullMu2Hom]
    refine (congrArg (fun t => secCast F (Category.assoc (h ≫ f.left) g.left k.left).symm
      (secCast F (Category.assoc h f.left (g ≫ k).left).symm t)) heqh).trans ?_
    exact eq_of_heq <| (secCast_heq F (Category.assoc (h ≫ f.left) g.left k.left).symm _).trans <|
      (secCast_heq F (Category.assoc h f.left (g ≫ k).left).symm _).trans <|
      (secCast_heq F _ s).trans <|
      (secCast_heq F (Category.assoc h (f ≫ g).left k.left).symm s).symm.trans
      (secCast_heq F (congrArg (· ≫ k.left) (Category.assoc h f.left g.left).symm) _).symm

private lemma bmu2_pullComp_hom_app {T₁ T₂ T₃ : ComplexScheme} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃)
    (F : bmu2Fib.Obj T₃) {W : Scheme.{0}} (h : W ⟶ T₁.left)
    (s : F.sec (h ≫ (f ≫ g).left)) :
    ((bmu2MorEquiv (pullMu2 (f ≫ g).left F) (pullMu2 f.left (pullMu2 g.left F))).symm
      (letI := bmu2Groupoid T₁; letI := bmu2Groupoid T₃
       (bmu2Fib.pullComp f g).hom.app F)).app h s =
      secCast F (Category.assoc h f.left g.left).symm s := by
  change ((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (bmu2PullCompHom f g F))).app h s = _
  rw [Equiv.symm_apply_apply]; rfl

private lemma bmu2_pullComp_inv_app {T₁ T₂ T₃ : ComplexScheme} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃)
    (F : bmu2Fib.Obj T₃) {W : Scheme.{0}} (h : W ⟶ T₁.left)
    (s : F.sec ((h ≫ f.left) ≫ g.left)) :
    ((bmu2MorEquiv (pullMu2 f.left (pullMu2 g.left F)) (pullMu2 (f ≫ g).left F)).symm
      (letI := bmu2Groupoid T₁; letI := bmu2Groupoid T₃
       (bmu2Fib.pullComp f g).inv.app F)).app h s =
      secCast F (Category.assoc h f.left g.left) s := by
  change ((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _ (mu2HomInv (bmu2PullCompHom f g F)))).app
    h s = _
  rw [Equiv.symm_apply_apply]
  have hc' := congrArg (fun γ => γ.app h s) (mu2Hom_inv_comp (bmu2PullCompHom f g F))
  dsimp only [mu2HomComp, mu2HomId, bmu2PullCompHom] at hc'
  exact eq_of_heq ((secCast_heq F (Category.assoc h f.left g.left).symm _).symm.trans
    ((heq_of_eq hc').trans (secCast_heq F _ s).symm))

private lemma bmu2_pull_map_app {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂)
    {F G : bmu2Fib.Obj T₂}
    (α : letI := bmu2Fib.objGroupoid T₂; F ⟶ G) {W : Scheme.{0}} (h : W ⟶ T₁.left)
    (s : F.sec (h ≫ f.left)) :
    ((bmu2MorEquiv (pullMu2 f.left F) (pullMu2 f.left G)).symm
      (letI := bmu2Groupoid T₁; letI := bmu2Groupoid T₂
       (bmu2Fib.pull f).map α)).app h s =
      ((bmu2MorEquiv F G).symm α).app (h ≫ f.left) s := by
  change ((bmu2MorEquiv _ _).symm (bmu2MorEquiv _ _
    (pullMu2Hom f.left ((bmu2MorEquiv F G).symm α)))).app h s = _
  rw [Equiv.symm_apply_apply]; rfl

private lemma bmu2_reindexHom_app {W P T₁ T₂ : ComplexScheme}
    {f₁ : P ⟶ T₁} {f₂ : P ⟶ T₂} {q₁ : W ⟶ T₁} {q₂ : W ⟶ T₂}
    {x₁ : bmu2Fib.Obj T₁} {x₂ : bmu2Fib.Obj T₂}
    (h : W ⟶ P) (e₁ : h ≫ f₁ = q₁) (e₂ : h ≫ f₂ = q₂)
    (α : letI := bmu2Fib.objGroupoid P; letI := bmu2Fib.objGroupoid T₁
         letI := bmu2Fib.objGroupoid T₂; (bmu2Fib.pull f₁).obj x₁ ⟶ (bmu2Fib.pull f₂).obj x₂)
    {Z : Scheme.{0}} (m : Z ⟶ W.left) (s : x₁.sec (m ≫ q₁.left)) :
    ((bmu2MorEquiv (pullMu2 q₁.left x₁) (pullMu2 q₂.left x₂)).symm
      (reindexHom bmu2Fib h e₁ e₂ α)).app m s =
      secCast x₂ ((Category.assoc m h.left f₂.left).symm.trans
          (congrArg (fun k : W ⟶ T₂ => m ≫ k.left) e₂))
        (((bmu2MorEquiv (pullMu2 f₁.left x₁) (pullMu2 f₂.left x₂)).symm α).app (m ≫ h.left)
          (secCast x₁ ((congrArg (fun k : W ⟶ T₁ => m ≫ k.left) e₁.symm).trans
            (Category.assoc m h.left f₁.left).symm) s)) := by
  have hun : (bmu2MorEquiv (pullMu2 q₁.left x₁) (pullMu2 q₂.left x₂)).symm
      (reindexHom bmu2Fib h e₁ e₂ α) =
      (letI := bmu2Groupoid W; letI := bmu2Groupoid P
       letI := bmu2Groupoid T₁; letI := bmu2Groupoid T₂
       mu2HomComp ((bmu2MorEquiv _ _).symm
           (eqToHom (congrArg (fun k => (bmu2Pull k).obj x₁) e₁.symm)))
         (mu2HomComp ((bmu2MorEquiv _ _).symm ((bmu2Fib.pullComp h f₁).hom.app x₁))
           (mu2HomComp ((bmu2MorEquiv _ _).symm ((bmu2Fib.pull h).map α))
             (mu2HomComp ((bmu2MorEquiv _ _).symm ((bmu2Fib.pullComp h f₂).inv.app x₂))
               ((bmu2MorEquiv _ _).symm
                 (eqToHom (congrArg (fun k => (bmu2Pull k).obj x₂) e₂))))))) := by
    dsimp only [reindexHom]
    let _ := bmu2Groupoid W
    rw [bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink]
  rw [hun]
  dsimp only [mu2HomComp]
  refine (bmu2_eqToHom_pull e₂ x₂ m _).trans ?_
  refine (congrArg (secCast x₂ _) (bmu2_pullComp_inv_app h f₂ x₂ m _)).trans ?_
  refine (congrArg (fun t => secCast x₂ _ (secCast x₂ _ t)) (bmu2_pull_map_app h α m _)).trans ?_
  refine (congrArg (fun t => secCast x₂ _ (secCast x₂ _ (((bmu2MorEquiv _ _).symm α).app _ t)))
    (bmu2_pullComp_hom_app h f₁ x₁ m _)).trans ?_
  refine (congrArg (fun t => secCast x₂ _ (secCast x₂ _ (((bmu2MorEquiv _ _).symm α).app _
    (secCast x₁ _ t)))) (bmu2_eqToHom_pull e₁.symm x₁ m s)).trans ?_
  have hss : secCast x₁ (Category.assoc m h.left f₁.left).symm
      (secCast x₁ (congrArg (fun k : W ⟶ T₁ => m ≫ k.left) e₁.symm) s) =
      secCast x₁ ((congrArg (fun k : W ⟶ T₁ => m ≫ k.left) e₁.symm).trans
        (Category.assoc m h.left f₁.left).symm) s :=
    eq_of_heq ((secCast_heq x₁ _ _).trans
      ((secCast_heq x₁ _ s).trans (secCast_heq x₁ _ s).symm))
  rw [hss]
  exact eq_of_heq ((secCast_heq x₂ _ _).trans
    ((secCast_heq x₂ _ _).trans (secCast_heq x₂ _ _).symm))

/-- Finite-etale-surjective representability of `Isom(x, y)` in `bmu2Fib`. -/
private lemma bmu2_isom_rep (T : ComplexScheme) (x y : bmu2Fib.Obj T) :
    ∃ (I : ComplexScheme) (π : I ⟶ T),
      letI := bmu2Fib.objGroupoid I
      letI := bmu2Fib.objGroupoid T
      ∃ α : (bmu2Fib.pull π).obj x ⟶ (bmu2Fib.pull π).obj y,
        IsIsomSchemeC bmu2Fib x y I π α ∧
          Etale π.left ∧ IsFinite π.left ∧ Surjective π.left := by
  let E := isomTorsor x y
  obtain ⟨I₀, π₀, e₀, hEt, hFin, hSurj, hup⟩ := global_mu2Torsor_rep T E
  let I : ComplexScheme := Over.mk (π₀ ≫ T.hom)
  let π : I ⟶ T := Over.homMk π₀ rfl
  let α₀ : Mu2Hom (pullMu2 π₀ x) (pullMu2 π₀ y) := (isomTorsorEquiv x y π₀).symm e₀
  let α : letI := bmu2Fib.objGroupoid I; letI := bmu2Fib.objGroupoid T
          (bmu2Fib.pull π).obj x ⟶ (bmu2Fib.pull π).obj y :=
    bmu2MorEquiv _ _ α₀
  have hiff : ∀ (W : ComplexScheme) (q : W ⟶ T)
      (β : letI := bmu2Fib.objGroupoid W; letI := bmu2Fib.objGroupoid T
           (bmu2Fib.pull q).obj x ⟶ (bmu2Fib.pull q).obj y)
      (h : W ⟶ I),
      (∃ e : h ≫ π = q, reindexHom bmu2Fib h e e α = β) ↔
        (h.left ≫ π₀ = q.left ∧ E.res h.left π₀ e₀ ≍
          isomTorsorEquiv x y q.left ((bmu2MorEquiv _ _).symm β)) := fun W q β h => by
    constructor
    · rintro ⟨e, hre⟩
      have el : h.left ≫ π₀ = q.left := congrArg CommaMorphism.left e
      refine ⟨el, ?_⟩
      rw [← secCast_eq_iff E el]
      have hsub : ∀ (q' : W.left ⟶ T.left) (eq' : q' = q.left) (z : E.sec q'),
          secCast E eq' z = isomTorsorEquiv x y q.left ((bmu2MorEquiv _ _).symm β) ↔
            ∀ {Z : Scheme.{0}} (m : Z ⟶ W.left) (s : x.sec (m ≫ q')),
              secCast y (congrArg (m ≫ ·) eq') (((isomTorsorEquiv x y q').symm z).app m s) =
                ((bmu2MorEquiv _ _).symm β).app m (secCast x (congrArg (m ≫ ·) eq') s) := by
        rintro _ rfl z
        exact ⟨fun hz Z m s => by
            have hz' : z = isomTorsorEquiv x y q.left ((bmu2MorEquiv _ _).symm β) := hz
            rw [hz', (isomTorsorEquiv x y q.left).symm_apply_apply]; rfl,
          fun hz => (isomTorsorEquiv x y q.left).symm.injective
            (by rw [(isomTorsorEquiv x y q.left).symm_apply_apply]
                exact mu2Hom_ext fun m s => hz m s)⟩
      rw [hsub _ el]
      intro Z m s
      have he₀ : e₀ = isomTorsorEquiv x y π₀ α₀ :=
        ((isomTorsorEquiv x y π₀).apply_symm_apply e₀).symm
      have hαu : (bmu2MorEquiv (pullMu2 π.left x) (pullMu2 π.left y)).symm α = α₀ :=
        (bmu2MorEquiv (pullMu2 π.left x) (pullMu2 π.left y)).symm_apply_apply α₀
      have hre_app := congrArg (fun γ =>
        ((bmu2MorEquiv (pullMu2 q.left x) (pullMu2 q.left y)).symm γ).app m
          (secCast x (congrArg (m ≫ ·) el) s)) hre
      rw [bmu2_reindexHom_app, hαu] at hre_app
      rw [he₀, isomTorsor_res_apply, ← hre_app]
      have hss : secCast x ((congrArg (fun k : W ⟶ T => m ≫ k.left) e.symm).trans
            (Category.assoc m h.left π₀).symm)
          (secCast x (congrArg (m ≫ ·) el) s) = secCast x (Category.assoc m h.left π₀) s :=
        eq_of_heq <| (secCast_heq x _ _).trans <|
          (secCast_heq x _ s).trans (secCast_heq x _ s).symm
      refine Eq.trans ?_ (congrArg (fun t => secCast y _ (α₀.app (m ≫ h.left) t)) hss.symm)
      exact eq_of_heq <| (secCast_heq y _ _).trans <| (secCast_heq y _ _).trans
        (secCast_heq y _ _).symm
    · rintro ⟨el, hres⟩
      have e : h ≫ π = q := Over.OverMorphism.ext el
      refine ⟨e, bmu2_mor_ext _ _ fun {Z} m s => ?_⟩
      have hαu : (bmu2MorEquiv (pullMu2 π.left x) (pullMu2 π.left y)).symm α = α₀ :=
        (bmu2MorEquiv (pullMu2 π.left x) (pullMu2 π.left y)).symm_apply_apply α₀
      exact (bmu2_reindexHom_app h e e α m s).trans (by
        rw [hαu]
        have hsub : ∀ (q' : W.left ⟶ T.left) (eq' : q' = q.left) (z : E.sec q'),
            z ≍ isomTorsorEquiv x y q.left ((bmu2MorEquiv _ _).symm β) →
            ∀ (s' : x.sec (m ≫ q')),
              secCast y (congrArg (m ≫ ·) eq') (((isomTorsorEquiv x y q').symm z).app m s') =
                ((bmu2MorEquiv _ _).symm β).app m (secCast x (congrArg (m ≫ ·) eq') s') := by
          rintro _ rfl z hz s'
          rw [eq_of_heq hz, (isomTorsorEquiv x y q.left).symm_apply_apply]; rfl
        have hm := hsub _ el _ hres (secCast x (congrArg (m ≫ ·) el.symm) s)
        have he₀ : e₀ = isomTorsorEquiv x y π₀ α₀ :=
          ((isomTorsorEquiv x y π₀).apply_symm_apply e₀).symm
        conv_lhs at hm => rw [he₀, isomTorsor_res_apply]
        have hssR : secCast x (congrArg (m ≫ ·) el)
            (secCast x (congrArg (m ≫ ·) el.symm) s) = s :=
          eq_of_heq ((secCast_heq x _ _).trans (secCast_heq x _ s))
        rw [hssR] at hm
        have hssL : secCast x ((congrArg (fun k : W ⟶ T => m ≫ k.left) e.symm).trans
            (Category.assoc m h.left π₀).symm) s =
            secCast x (Category.assoc m h.left π₀) (secCast x (congrArg (m ≫ ·) el.symm) s) :=
          eq_of_heq <| (secCast_heq x _ s).trans <|
            (secCast_heq x _ s).symm.trans (secCast_heq x _ _).symm
        refine (congrArg (fun t => secCast y _ (α₀.app (m ≫ h.left) t)) hssL).trans ?_
        refine Eq.trans ?_ hm
        exact eq_of_heq <| (secCast_heq y _ _).trans <|
          (secCast_heq y _ _).symm.trans (secCast_heq y _ _).symm)
  refine ⟨I, π, α, fun W q β => ?_, hEt, hFin, hSurj⟩
  obtain ⟨g₀, ⟨hgp, hgs⟩, hguniq⟩ :=
    hup W.left q.left (isomTorsorEquiv x y q.left ((bmu2MorEquiv _ _).symm β))
  let g : W ⟶ I := Over.homMk g₀ (by dsimp [I]; rw [← Category.assoc, hgp, Over.w q])
  exact ⟨g, (hiff W q β g).mpr ⟨hgp, hgs⟩,
    fun g' hg' => Over.OverMorphism.ext (hguniq g'.left ((hiff W q β g').mp hg'))⟩

private lemma secCast_pullMu2_eq {T Q Z : Scheme.{0}} (x : Mu2Torsor T) (pr : Q ⟶ T)
    {a b : Z ⟶ Q} (e : a = b) (s : x.sec (a ≫ pr)) :
    secCast (pullMu2 pr x) e s = secCast x (congrArg (· ≫ pr) e) s := by
  subst e; rfl

private lemma mu2Hom_app_secCast_eq {T₁ T₂ Z : Scheme.{0}}
    (x₁ : Mu2Torsor T₁) (x₂ : Mu2Torsor T₂) {a₀ a₁ a₂ a₃ : Z ⟶ T₁}
    {b₀ b₁ b₂ b₃ : Z ⟶ T₂} (fn : x₁.sec a₃ → x₂.sec b₀)
    (u₀ : a₀ = a₃) (u₁ : a₀ = a₁) (u₂ : a₁ = a₂) (u₃ : a₂ = a₃)
    (v₀ : b₀ = b₃) (v₁ : b₀ = b₁) (v₂ : b₁ = b₂) (v₃ : b₂ = b₃)
    (s : x₁.sec a₀) (y : x₂.sec b₂)
    (h : secCast x₂ v₂ (secCast x₂ v₁ (fn (secCast x₁ u₃ (secCast x₁ u₂ (secCast x₁ u₁ s))))) =
      y) :
    secCast x₂ v₀ (fn (secCast x₁ u₀ s)) = secCast x₂ v₃ y := by
  subst u₁; subst u₂; subst u₃; subst v₁; subst v₂; subst v₃; exact h

/-- Finite-etale-surjective representability of every 2-fiber product in `bmu2Fib`. -/
private lemma bmu2_fiberProduct_rep (T₁ T₂ : ComplexScheme)
    (x₁ : bmu2Fib.Obj T₁) (x₂ : bmu2Fib.Obj T₂) :
    ∃ (P : ComplexScheme) (p₁ : P ⟶ T₁) (p₂ : P ⟶ T₂),
      letI := bmu2Fib.objGroupoid P
      letI := bmu2Fib.objGroupoid T₁
      letI := bmu2Fib.objGroupoid T₂
      ∃ α : (bmu2Fib.pull p₁).obj x₁ ⟶ (bmu2Fib.pull p₂).obj x₂,
        IsStackFiberProductC bmu2Fib x₁ x₂ P p₁ p₂ α ∧
          (IsEmpty T₂.left ∨ (∀ _ : IsFinite T₂.hom, IsFinite p₁.left)) ∧
          (∀ _ : T₂ = ptC, Etale p₁.left ∧ IsFinite p₁.left ∧ Surjective p₁.left) := by
  let Q : ComplexScheme := Over.mk (Limits.pullback.fst T₁.hom T₂.hom ≫ T₁.hom)
  let pr₁ : Q ⟶ T₁ := Over.homMk (Limits.pullback.fst T₁.hom T₂.hom) rfl
  let pr₂ : Q ⟶ T₂ := Over.homMk (Limits.pullback.snd T₁.hom T₂.hom)
    Limits.pullback.condition.symm
  obtain ⟨P, π, α₀, hIsom, hπEt, hπFin, hπSurj⟩ :=
    bmu2_isom_rep Q (pullMu2 pr₁.left x₁) (pullMu2 pr₂.left x₂)
  let p₁ : P ⟶ T₁ := π ≫ pr₁
  let p₂ : P ⟶ T₂ := π ≫ pr₂
  let _ := bmu2Fib.objGroupoid P
  let _ := bmu2Fib.objGroupoid Q
  let _ := bmu2Fib.objGroupoid T₁
  let _ := bmu2Fib.objGroupoid T₂
  let α : (bmu2Fib.pull p₁).obj x₁ ⟶ (bmu2Fib.pull p₂).obj x₂ :=
    (bmu2Fib.pullComp π pr₁).hom.app x₁ ≫ α₀ ≫ (bmu2Fib.pullComp π pr₂).inv.app x₂
  have hfp : IsStackFiberProductC bmu2Fib x₁ x₂ P p₁ p₂ α := fun W q₁ q₂ β => by
    let q : W ⟶ Q := Over.homMk (Limits.pullback.lift q₁.left q₂.left
      ((Over.w q₁).trans (Over.w q₂).symm))
      (by dsimp [Q]; rw [← Category.assoc, Limits.pullback.lift_fst, Over.w q₁])
    have eq₁ : q ≫ pr₁ = q₁ := Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _)
    have eq₂ : q ≫ pr₂ = q₂ := Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _)
    let _ := bmu2Fib.objGroupoid W
    let β₀ : (bmu2Fib.pull q).obj ((bmu2Fib.pull pr₁).obj x₁) ⟶
        (bmu2Fib.pull q).obj ((bmu2Fib.pull pr₂).obj x₂) :=
      (bmu2Fib.pullComp q pr₁).inv.app x₁ ≫
        eqToHom (congrArg (fun k => (bmu2Fib.pull k).obj x₁) eq₁) ≫ β ≫
        eqToHom (congrArg (fun k => (bmu2Fib.pull k).obj x₂) eq₂.symm) ≫
        (bmu2Fib.pullComp q pr₂).hom.app x₂
    have hiff : ∀ h : W ⟶ P,
        (∃ e : h ≫ π = q, reindexHom bmu2Fib h e e α₀ = β₀) ↔
          (∃ (e₁ : h ≫ p₁ = q₁) (e₂ : h ≫ p₂ = q₂), reindexHom bmu2Fib h e₁ e₂ α = β) :=
      fun h => by
        constructor
        · rintro ⟨e, hre⟩
          have e₁ : h ≫ p₁ = q₁ := (Category.assoc h π pr₁).symm.trans
            ((congrArg (· ≫ pr₁) e).trans eq₁)
          have e₂ : h ≫ p₂ = q₂ := (Category.assoc h π pr₂).symm.trans
            ((congrArg (· ≫ pr₂) e).trans eq₂)
          refine ⟨e₁, e₂, bmu2_mor_ext _ _ fun {Z} m s => ?_⟩
          refine (bmu2_reindexHom_app h e₁ e₂ α m s).trans ?_
          have hαapp : ∀ (n : Z ⟶ P.left) (t : x₁.sec (n ≫ p₁.left)),
              ((bmu2MorEquiv _ _).symm α).app n t =
                secCast x₂ (Category.assoc n π.left pr₂.left)
                  (((bmu2MorEquiv _ _).symm α₀).app n
                    (secCast x₁ (Category.assoc n π.left pr₁.left).symm t)) := fun n t => by
            dsimp only [α]
            rw [bmu2_comp_unshrink, bmu2_comp_unshrink]
            dsimp only [mu2HomComp]
            exact (bmu2_pullComp_inv_app π pr₂ x₂ n _).trans
              (congrArg (fun t => secCast x₂ _ (((bmu2MorEquiv _ _).symm α₀).app n t))
                (bmu2_pullComp_hom_app π pr₁ x₁ n t))
          have hβapp : ∀ (t : x₁.sec ((m ≫ q.left) ≫ pr₁.left)),
              ((bmu2MorEquiv _ _).symm β₀).app m t =
                secCast x₂ ((congrArg (fun k : W ⟶ T₂ => m ≫ k.left) eq₂.symm).trans
                    (Category.assoc m q.left pr₂.left).symm)
                  (((bmu2MorEquiv _ _).symm β).app m
                    (secCast x₁ ((Category.assoc m q.left pr₁.left).trans
                      (congrArg (fun k : W ⟶ T₁ => m ≫ k.left) eq₁)) t)) := fun t => by
            dsimp only [β₀]
            rw [bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink]
            dsimp only [mu2HomComp]
            refine (bmu2_pullComp_hom_app q pr₂ x₂ m _).trans ?_
            refine (congrArg (secCast x₂ _) (bmu2_eqToHom_pull eq₂.symm x₂ m _)).trans ?_
            refine (congrArg (fun r => secCast x₂ _ (secCast x₂ _ (((bmu2MorEquiv _ _).symm β).app
              m r))) ((bmu2_eqToHom_pull eq₁ x₁ m _).trans
              (congrArg (secCast x₁ _) (bmu2_pullComp_inv_app q pr₁ x₁ m t)))).trans ?_
            have hss : secCast x₁ (congrArg (fun k : W ⟶ T₁ => m ≫ k.left) eq₁)
                (secCast x₁ (Category.assoc m q.left pr₁.left) t) =
                secCast x₁ ((Category.assoc m q.left pr₁.left).trans
                  (congrArg (fun k : W ⟶ T₁ => m ≫ k.left) eq₁)) t :=
              eq_of_heq ((secCast_heq x₁ _ _).trans
                ((secCast_heq x₁ _ t).trans (secCast_heq x₁ _ t).symm))
            rw [hss]
            exact eq_of_heq ((secCast_heq x₂ _ _).trans
              ((secCast_heq x₂ _ _).trans (secCast_heq x₂ _ _).symm))
          let s₀ := secCast x₁ ((congrArg (fun k : W ⟶ T₁ => m ≫ k.left) eq₁.symm).trans
            (Category.assoc m q.left pr₁.left).symm) s
          have hre_app := (bmu2_reindexHom_app h e e α₀ m s₀).symm.trans
            ((congrArg (fun γ => ((bmu2MorEquiv _ _).symm γ).app m s₀) hre).trans (hβapp s₀))
          rw [hαapp]
          have hss1 : secCast x₁ (Category.assoc (m ≫ h.left) π.left pr₁.left).symm
              (secCast x₁ ((congrArg (fun k : W ⟶ T₁ => m ≫ k.left) e₁.symm).trans
                (Category.assoc m h.left p₁.left).symm) s) =
              secCast x₁ ((congrArg (fun k : W ⟶ Q => (m ≫ k.left) ≫ pr₁.left) e.symm).trans
                (congrArg (· ≫ pr₁.left) (Category.assoc m h.left π.left).symm))
                (secCast x₁ ((congrArg (fun k : W ⟶ T₁ => m ≫ k.left) eq₁.symm).trans
                  (Category.assoc m q.left pr₁.left).symm) s) :=
            eq_of_heq <| (secCast_heq x₁ _ _).trans <| (secCast_heq x₁ _ s).trans <|
              (secCast_heq x₁ _ s).symm.trans (secCast_heq x₁ _ _).symm
          have hss2 : secCast x₁ ((Category.assoc m q.left pr₁.left).trans
                (congrArg (fun k : W ⟶ T₁ => m ≫ k.left) eq₁))
              (secCast x₁ ((congrArg (fun k : W ⟶ T₁ => m ≫ k.left) eq₁.symm).trans
                (Category.assoc m q.left pr₁.left).symm) s) = s :=
            eq_of_heq ((secCast_heq x₁ _ _).trans (secCast_heq x₁ _ s))
          rw [hss2] at hre_app
          exact eq_of_heq <| (secCast_heq x₂ _ _).trans <| (secCast_heq x₂ _ _).trans <|
            (congrArg (((bmu2MorEquiv _ _).symm α₀).app (m ≫ h.left)) hss1 |> heq_of_eq).trans <|
            (secCast_heq x₂ ((congrArg (· ≫ pr₂.left) (Category.assoc m h.left π.left).symm).trans
              (congrArg (fun k : W ⟶ Q => (m ≫ k.left) ≫ pr₂.left) e)) _).symm.trans <|
            (heq_of_eq hre_app).trans (secCast_heq x₂ _ _)
        · rintro ⟨e₁, e₂, hre⟩
          have e : h ≫ π = q := Over.OverMorphism.ext (Limits.pullback.hom_ext
            (by
              have he1 : (h ≫ p₁).left = q₁.left := congrArg CommaMorphism.left e₁
              exact (Category.assoc h.left π.left pr₁.left).trans
                (he1.trans (Limits.pullback.lift_fst _ _ _).symm))
            (by
              have he2 : (h ≫ p₂).left = q₂.left := congrArg CommaMorphism.left e₂
              exact (Category.assoc h.left π.left pr₂.left).trans
                (he2.trans (Limits.pullback.lift_snd _ _ _).symm)))
          refine ⟨e, bmu2_mor_ext _ _ fun {Z} m s => ?_⟩
          refine (bmu2_reindexHom_app h e e α₀ m s).trans ?_
          have hre_app := congrArg
            (fun γ => ((bmu2MorEquiv _ _).symm γ).app m
              (secCast x₁ ((Category.assoc m q.left pr₁.left).trans
                (congrArg (fun k : W ⟶ T₁ => m ≫ k.left) eq₁)) s)) hre
          rw [bmu2_reindexHom_app] at hre_app
          have hαapp : ∀ (n : Z ⟶ P.left) (t : x₁.sec (n ≫ p₁.left)),
              ((bmu2MorEquiv _ _).symm α).app n t =
                secCast x₂ (Category.assoc n π.left pr₂.left)
                  (((bmu2MorEquiv _ _).symm α₀).app n
                    (secCast x₁ (Category.assoc n π.left pr₁.left).symm t)) := fun n t => by
            dsimp only [α]
            rw [bmu2_comp_unshrink, bmu2_comp_unshrink]
            dsimp only [mu2HomComp]
            exact (bmu2_pullComp_inv_app π pr₂ x₂ n _).trans
              (congrArg (fun t => secCast x₂ _ (((bmu2MorEquiv _ _).symm α₀).app n t))
                (bmu2_pullComp_hom_app π pr₁ x₁ n t))
          have hβapp : ((bmu2MorEquiv _ _).symm β₀).app m s =
              secCast x₂ ((congrArg (fun k : W ⟶ T₂ => m ≫ k.left) eq₂.symm).trans
                  (Category.assoc m q.left pr₂.left).symm)
                (((bmu2MorEquiv _ _).symm β).app m
                  (secCast x₁ ((Category.assoc m q.left pr₁.left).trans
                    (congrArg (fun k : W ⟶ T₁ => m ≫ k.left) eq₁)) s)) := by
            dsimp only [β₀]
            rw [bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink]
            dsimp only [mu2HomComp]
            refine (bmu2_pullComp_hom_app q pr₂ x₂ m _).trans ?_
            refine (congrArg (secCast x₂ _) (bmu2_eqToHom_pull eq₂.symm x₂ m _)).trans ?_
            refine (congrArg (fun r => secCast x₂ _ (secCast x₂ _ (((bmu2MorEquiv _ _).symm β).app
              m r))) ((bmu2_eqToHom_pull eq₁ x₁ m _).trans
              (congrArg (secCast x₁ _) (bmu2_pullComp_inv_app q pr₁ x₁ m s)))).trans ?_
            have hss : secCast x₁ (congrArg (fun k : W ⟶ T₁ => m ≫ k.left) eq₁)
                (secCast x₁ (Category.assoc m q.left pr₁.left) s) =
                secCast x₁ ((Category.assoc m q.left pr₁.left).trans
                  (congrArg (fun k : W ⟶ T₁ => m ≫ k.left) eq₁)) s :=
              eq_of_heq ((secCast_heq x₁ _ _).trans
                ((secCast_heq x₁ _ s).trans (secCast_heq x₁ _ s).symm))
            rw [hss]
            exact eq_of_heq ((secCast_heq x₂ _ _).trans
              ((secCast_heq x₂ _ _).trans (secCast_heq x₂ _ _).symm))
          rw [hαapp] at hre_app
          rw [hβapp]
          refine (secCast_pullMu2_eq x₂ pr₂.left _ _).trans ?_
          refine (congrArg (fun r => secCast x₂ _
            (((bmu2MorEquiv _ _).symm α₀).app (m ≫ h.left) r))
            (secCast_pullMu2_eq x₁ pr₁.left _ s)).trans ?_
          exact mu2Hom_app_secCast_eq x₁ x₂ (((bmu2MorEquiv _ _).symm α₀).app (m ≫ h.left))
            _ _ _ _ _ _ _ _ s _ hre_app
    obtain ⟨h, hh, huniq⟩ := hIsom W q β₀
    exact ⟨h, (hiff h).mp hh, fun h' hh' => huniq h' ((hiff h').mpr hh')⟩
  have _ : Etale π.left := hπEt
  have _ : IsFinite π.left := hπFin
  have _ : Surjective π.left := hπSurj
  refine ⟨P, p₁, p₂, α, hfp, Or.inr fun hFinT => ?_, fun hpt => ?_⟩
  · change IsFinite (π.left ≫ Limits.pullback.fst T₁.hom T₂.hom)
    infer_instance
  · subst hpt
    have _ : IsIso (𝟙 BaseScheme) := inferInstance
    let fst0 : Limits.pullback T₁.hom (𝟙 BaseScheme) ⟶ T₁.left :=
      Limits.pullback.fst T₁.hom (𝟙 BaseScheme)
    have _ : IsIso fst0 := inferInstance
    have _ : IsOpenImmersion fst0 := inferInstance
    have _ : IsClosedImmersion fst0 := inferInstance
    have hEt0 : Etale fst0 := inferInstance
    have hFin0 : IsFinite fst0 := inferInstance
    have hSurj0 : Surjective fst0 := inferInstance
    have hcomp : ∀ {A B C : Scheme.{0}} (a : A ⟶ B) (b : B ⟶ C)
        [Etale a] [Etale b] [IsFinite a] [IsFinite b], Etale (a ≫ b) ∧ IsFinite (a ≫ b) :=
      fun _ _ => ⟨inferInstance, inferInstance⟩
    exact ⟨(@hcomp _ _ _ π.left fst0 hπEt hEt0 hπFin hFin0).1,
      (@hcomp _ _ _ π.left fst0 hπEt hEt0 hπFin hFin0).2,
      ⟨hSurj0.surj.comp hπSurj.surj⟩⟩

/-- Extract the underlying scheme-level transition map of an `EtaleDescentDatumC` on `bmu2Fib`.
-/
private noncomputable def bmu2DescTr {T : ComplexScheme} {ι : Type} {U : ι → ComplexScheme}
    {u : ∀ i, U i ⟶ T} (D : EtaleDescentDatumC bmu2Fib U u) {i j : ι} {Z : Scheme.{0}}
    (b₁ : Z ⟶ (U i).left) (b₂ : Z ⟶ (U j).left) (e : b₁ ≫ (u i).left = b₂ ≫ (u j).left)
    (s : (D.obj i).sec b₁) : (D.obj j).sec b₂ :=
  let W : ComplexScheme := Over.mk (b₁ ≫ (U i).hom)
  let p₁ : W ⟶ U i := Over.homMk b₁ rfl
  let p₂ : W ⟶ U j := Over.homMk b₂ (by
    dsimp [W]; rw [← Over.w (u i), ← Category.assoc, e, Category.assoc, Over.w (u j)])
  secCast (D.obj j) (Category.id_comp b₂)
    (((bmu2MorEquiv (pullMu2 p₁.left (D.obj i)) (pullMu2 p₂.left (D.obj j))).symm
      (D.trans p₁ p₂ (Over.OverMorphism.ext e))).app (𝟙 Z)
      (secCast (D.obj i) (Category.id_comp b₁).symm s))

private lemma bmu2DescTr_nat {T : ComplexScheme} {ι : Type} {U : ι → ComplexScheme}
    {u : ∀ i, U i ⟶ T} (D : EtaleDescentDatumC bmu2Fib U u)
    {i j : ι} {Z' Z : Scheme.{0}} (k : Z' ⟶ Z)
    (b₁ : Z ⟶ (U i).left) (b₂ : Z ⟶ (U j).left) (e : b₁ ≫ (u i).left = b₂ ≫ (u j).left)
    (s : (D.obj i).sec b₁) :
    bmu2DescTr D (k ≫ b₁) (k ≫ b₂) (by simp only [Category.assoc, e]) ((D.obj i).res k b₁ s) =
      (D.obj j).res k b₂ (bmu2DescTr D b₁ b₂ e s) := by
  let W : ComplexScheme := Over.mk (b₁ ≫ (U i).hom)
  let W' : ComplexScheme := Over.mk ((k ≫ b₁) ≫ (U i).hom)
  let kC : W' ⟶ W := Over.homMk k (Category.assoc k b₁ (U i).hom)
  let p₁ : W ⟶ U i := Over.homMk b₁ rfl
  let p₂ : W ⟶ U j := Over.homMk b₂ (by
    dsimp [W]; rw [← Over.w (u i), ← Category.assoc, e, Category.assoc, Over.w (u j)])
  have ep : p₁ ≫ u i = p₂ ≫ u j := Over.OverMorphism.ext e
  have hdn := D.trans_natural kC p₁ p₂ ep
  have happ := congrArg (fun γ => ((bmu2MorEquiv (pullMu2 (kC ≫ p₁).left (D.obj i))
    (pullMu2 (kC ≫ p₂).left (D.obj j))).symm γ).app (𝟙 Z')
    (secCast (D.obj i) (Category.id_comp (k ≫ b₁)).symm ((D.obj i).res k b₁ s))) hdn
  rw [bmu2_reindexHom_app] at happ
  refine (congrArg (secCast (D.obj j) (Category.id_comp (k ≫ b₂))) happ).trans ?_
  let α := (bmu2MorEquiv (pullMu2 p₁.left (D.obj i)) (pullMu2 p₂.left (D.obj j))).symm
    (D.trans p₁ p₂ ep)
  have hnat := α.natural k (𝟙 Z) (secCast (D.obj i) (Category.id_comp b₁).symm s)
  have harg : (pullMu2 p₁.left (D.obj i)).res k (𝟙 Z)
      (secCast (D.obj i) (Category.id_comp b₁).symm s) =
      secCast (D.obj i) (Category.assoc k (𝟙 Z) b₁).symm ((D.obj i).res k b₁ s) :=
    eq_of_heq <| (secCast_heq (D.obj i) (Category.assoc k (𝟙 Z) b₁).symm _).trans <|
      (mu2_res_heq (D.obj i) rfl (Category.id_comp b₁) (secCast_heq (D.obj i) _ s)).trans
      (secCast_heq (D.obj i) _ _).symm
  rw [harg] at hnat
  have hidk : 𝟙 Z' ≫ k = k := Category.id_comp k
  have happ_h : ∀ (m₁ m₂ : Z' ⟶ Z) (em : m₁ = m₂)
      (t₁ : (D.obj i).sec (m₁ ≫ p₁.left)) (t₂ : (D.obj i).sec (m₂ ≫ p₁.left)),
      t₁ ≍ t₂ → α.app m₁ t₁ ≍ α.app m₂ t₂ := by
    rintro _ _ rfl _ _ ht; cases ht; rfl
  exact eq_of_heq <| (secCast_heq (D.obj j) _ _).trans <| (secCast_heq (D.obj j) _ _).trans <|
    (happ_h (𝟙 Z' ≫ k) (k ≫ 𝟙 Z) (hidk.trans (Category.comp_id k).symm) _ _
      ((secCast_heq (D.obj i) _ _).trans
        ((secCast_heq (D.obj i) _ _).trans (secCast_heq (D.obj i) _ _).symm))).trans <|
    (heq_of_eq hnat).trans <| (secCast_heq (D.obj j) (Category.assoc k (𝟙 Z) b₂).symm _).trans
    (mu2_res_heq (D.obj j) rfl (Category.id_comp b₂).symm
      (secCast_heq (D.obj j) (Category.id_comp b₂) _).symm)

private lemma bmu2DescTr_act {T : ComplexScheme} {ι : Type} {U : ι → ComplexScheme}
    {u : ∀ i, U i ⟶ T} (D : EtaleDescentDatumC bmu2Fib U u)
    {i j : ι} {Z : Scheme.{0}} (b₁ : Z ⟶ (U i).left) (b₂ : Z ⟶ (U j).left)
    (e : b₁ ≫ (u i).left = b₂ ≫ (u j).left) (a : Mu2Sec Z) (s : (D.obj i).sec b₁) :
    bmu2DescTr D b₁ b₂ e ((D.obj i).act b₁ a s) = (D.obj j).act b₂ a (bmu2DescTr D b₁ b₂ e s) := by
  let W : ComplexScheme := Over.mk (b₁ ≫ (U i).hom)
  let p₁ : W ⟶ U i := Over.homMk b₁ rfl
  let p₂ : W ⟶ U j := Over.homMk b₂ (by
    dsimp [W]; rw [← Over.w (u i), ← Category.assoc, e, Category.assoc, Over.w (u j)])
  let α := (bmu2MorEquiv (pullMu2 p₁.left (D.obj i)) (pullMu2 p₂.left (D.obj j))).symm
    (D.trans p₁ p₂ (Over.OverMorphism.ext e))
  refine (congrArg (fun t => secCast (D.obj j) (Category.id_comp b₂) (α.app (𝟙 Z) t))
      (secCast_act (D.obj i) (Category.id_comp b₁).symm a s)).trans ?_
  exact (congrArg (secCast (D.obj j) (Category.id_comp b₂)) (α.equivar (𝟙 Z) a _)).trans
    (secCast_act (D.obj j) (Category.id_comp b₂) a _)

private lemma bmu2DescTr_coc {T : ComplexScheme} {ι : Type} {U : ι → ComplexScheme}
    {u : ∀ i, U i ⟶ T} (D : EtaleDescentDatumC bmu2Fib U u)
    {i j l : ι} {Z : Scheme.{0}} (b₁ : Z ⟶ (U i).left) (b₂ : Z ⟶ (U j).left)
    (b₃ : Z ⟶ (U l).left) (e₁₂ : b₁ ≫ (u i).left = b₂ ≫ (u j).left)
    (e₂₃ : b₂ ≫ (u j).left = b₃ ≫ (u l).left) (s : (D.obj i).sec b₁) :
    bmu2DescTr D b₂ b₃ e₂₃ (bmu2DescTr D b₁ b₂ e₁₂ s) = bmu2DescTr D b₁ b₃ (e₁₂.trans e₂₃) s := by
  let W : ComplexScheme := Over.mk (b₁ ≫ (U i).hom)
  let p₁ : W ⟶ U i := Over.homMk b₁ rfl
  let p₂ : W ⟶ U j := Over.homMk b₂ (by
    dsimp [W]; rw [← Over.w (u i), ← Category.assoc, e₁₂, Category.assoc, Over.w (u j)])
  let p₃ : W ⟶ U l := Over.homMk b₃ (by
    dsimp [W]; rw [← Over.w (u i), ← Category.assoc, e₁₂.trans e₂₃, Category.assoc,
      Over.w (u l)])
  have hc := congrArg (fun γ => ((bmu2MorEquiv (pullMu2 p₁.left (D.obj i))
    (pullMu2 p₃.left (D.obj l))).symm γ).app (𝟙 Z)
    (secCast (D.obj i) (Category.id_comp b₁).symm s))
    (D.trans_cocycle p₁ p₂ p₃ (Over.OverMorphism.ext e₁₂) (Over.OverMorphism.ext e₂₃))
  let _ := bmu2Groupoid W
  rw [bmu2_comp_unshrink] at hc
  dsimp only [bmu2DescTr, mu2HomComp] at hc ⊢
  have hss : secCast (D.obj j) (Category.id_comp b₂).symm
      (secCast (D.obj j) (Category.id_comp b₂)
        (((bmu2MorEquiv (pullMu2 p₁.left (D.obj i)) (pullMu2 p₂.left (D.obj j))).symm
          (D.trans p₁ p₂ (Over.OverMorphism.ext e₁₂))).app (𝟙 Z)
          (secCast (D.obj i) (Category.id_comp b₁).symm s))) =
      (((bmu2MorEquiv (pullMu2 p₁.left (D.obj i)) (pullMu2 p₂.left (D.obj j))).symm
        (D.trans p₁ p₂ (Over.OverMorphism.ext e₁₂))).app (𝟙 Z)
        (secCast (D.obj i) (Category.id_comp b₁).symm s)) :=
    eq_of_heq ((secCast_heq (D.obj j) _ _).trans (secCast_heq (D.obj j) _ _))
  have hW₂ : (b₂ ≫ (U j).hom : Z ⟶ BaseScheme) = b₁ ≫ (U i).hom := by
    rw [← Over.w (u j), ← Category.assoc, ← e₁₂, Category.assoc, Over.w (u i)]
  have hw : ∀ (g : Z ⟶ BaseScheme) (eg : g = b₁ ≫ (U i).hom)
      (q₂ : Over.mk g ⟶ U j) (q₃ : Over.mk g ⟶ U l)
      (eq₂ : q₂.left = b₂) (eq₃ : q₃.left = b₃) (ep : q₂ ≫ u j = q₃ ≫ u l)
      (t : (D.obj j).sec (𝟙 Z ≫ b₂)),
      ((bmu2MorEquiv (pullMu2 q₂.left (D.obj j)) (pullMu2 q₃.left (D.obj l))).symm
        (D.trans q₂ q₃ ep)).app (𝟙 Z)
        (secCast (D.obj j) (congrArg (𝟙 Z ≫ ·) eq₂.symm) t) ≍
      ((bmu2MorEquiv (pullMu2 p₂.left (D.obj j)) (pullMu2 p₃.left (D.obj l))).symm
        (D.trans p₂ p₃ (Over.OverMorphism.ext e₂₃))).app (𝟙 Z) t := by
    rintro _ rfl q₂ q₃ eq₂ eq₃ ep t
    have hq2 : q₂ = p₂ := Over.OverMorphism.ext eq₂
    have hq3 : q₃ = p₃ := Over.OverMorphism.ext eq₃
    subst hq2; subst hq3; rfl
  exact eq_of_heq <| (secCast_heq (D.obj l) _ _).trans <|
    (hw _ hW₂ _ _ rfl rfl _ _).trans <|
    (heq_of_eq ((congrArg (((bmu2MorEquiv (pullMu2 p₂.left (D.obj j))
      (pullMu2 p₃.left (D.obj l))).symm
        (D.trans p₂ p₃ (Over.OverMorphism.ext e₂₃))).app (𝟙 Z)) hss).trans hc)).trans
      (secCast_heq (D.obj l) _ _).symm

private def schemeDescCompat {T₀ : Scheme.{0}} {ι : Type} {Ui : ι → Scheme.{0}}
    (ui : ∀ i, Ui i ⟶ T₀) (Fi : ∀ i, Mu2Torsor (Ui i))
    (tr : ∀ {i j : ι} {Z : Scheme.{0}} (b₁ : Z ⟶ Ui i) (b₂ : Z ⟶ Ui j),
      b₁ ≫ ui i = b₂ ≫ ui j → (Fi i).sec b₁ → (Fi j).sec b₂)
    {W : Scheme.{0}} (h : W ⟶ T₀)
    (f : ∀ i : ι, (Fi i).sec (Limits.pullback.snd h (ui i))) : Prop :=
  ∀ (i j : ι) (Z : Scheme.{0}) (a : Z ⟶ W) (b₁ : Z ⟶ Ui i) (b₂ : Z ⟶ Ui j)
    (e₁ : a ≫ h = b₁ ≫ ui i) (e₂ : a ≫ h = b₂ ≫ ui j),
    tr b₁ b₂ (e₁.symm.trans e₂)
      (resEq (Fi i) (Limits.pullback.lift a b₁ e₁) (Limits.pullback.lift_snd _ _ _) (f i)) =
    resEq (Fi j) (Limits.pullback.lift a b₂ e₂) (Limits.pullback.lift_snd _ _ _) (f j)

private noncomputable def schemeDescPbMap {T₀ : Scheme.{0}} {ι : Type} {Ui : ι → Scheme.{0}}
    (ui : ∀ i, Ui i ⟶ T₀) {W₁ W₂ : Scheme.{0}} (k : W₁ ⟶ W₂) (h : W₂ ⟶ T₀) (i : ι) :
    Limits.pullback (k ≫ h) (ui i) ⟶ Limits.pullback h (ui i) :=
  Limits.pullback.lift (Limits.pullback.fst (k ≫ h) (ui i) ≫ k)
    (Limits.pullback.snd (k ≫ h) (ui i))
    (by simp only [Category.assoc, Limits.pullback.condition])

private noncomputable def schemeDescObj {T₀ : Scheme.{0}} {ι : Type} {Ui : ι → Scheme.{0}}
    (ui : ∀ i, Ui i ⟶ T₀) (huEt : ∀ i, Etale (ui i))
    (huSurj : ∀ t : T₀, ∃ i y, (ui i).base y = t)
    (Fi : ∀ i, Mu2Torsor (Ui i))
    (tr : ∀ {i j : ι} {Z : Scheme.{0}} (b₁ : Z ⟶ Ui i) (b₂ : Z ⟶ Ui j),
      b₁ ≫ ui i = b₂ ≫ ui j → (Fi i).sec b₁ → (Fi j).sec b₂)
    (tr_nat : ∀ {i j : ι} {Z' Z : Scheme.{0}} (k : Z' ⟶ Z)
      (b₁ : Z ⟶ Ui i) (b₂ : Z ⟶ Ui j) (e : b₁ ≫ ui i = b₂ ≫ ui j) (s : (Fi i).sec b₁),
      tr (k ≫ b₁) (k ≫ b₂) (by simp only [Category.assoc, e]) ((Fi i).res k b₁ s) =
        (Fi j).res k b₂ (tr b₁ b₂ e s))
    (tr_act : ∀ {i j : ι} {Z : Scheme.{0}} (b₁ : Z ⟶ Ui i) (b₂ : Z ⟶ Ui j)
      (e : b₁ ≫ ui i = b₂ ≫ ui j) (a : Mu2Sec Z) (s : (Fi i).sec b₁),
      tr b₁ b₂ e ((Fi i).act b₁ a s) = (Fi j).act b₂ a (tr b₁ b₂ e s))
    (tr_coc : ∀ {i j l : ι} {Z : Scheme.{0}} (b₁ : Z ⟶ Ui i) (b₂ : Z ⟶ Ui j) (b₃ : Z ⟶ Ui l)
      (e₁₂ : b₁ ≫ ui i = b₂ ≫ ui j) (e₂₃ : b₂ ≫ ui j = b₃ ≫ ui l) (s : (Fi i).sec b₁),
      tr b₂ b₃ e₂₃ (tr b₁ b₂ e₁₂ s) = tr b₁ b₃ (e₁₂.trans e₂₃) s) :
    Mu2Torsor T₀ :=
  let Compat : ∀ {W : Scheme.{0}} (h : W ⟶ T₀),
      (∀ i : ι, (Fi i).sec (Limits.pullback.snd h (ui i))) → Prop :=
    fun h f => schemeDescCompat ui Fi @tr h f
  { sec := fun h => {f : ∀ i : ι, (Fi i).sec (Limits.pullback.snd h (ui i)) // Compat h f}
    res := fun k h f =>
      ⟨fun i => resEq (Fi i) (schemeDescPbMap ui k h i) (Limits.pullback.lift_snd _ _ _) (f.1 i),
       fun i j Z a b₁ b₂ e₁ e₂ => by
         have hl : ∀ (l : ι) (b : Z ⟶ (Ui l)) (el : a ≫ k ≫ h = b ≫ (ui l)),
             resEq (Fi l) (Limits.pullback.lift a b el) (Limits.pullback.lift_snd _ _ _)
               (resEq (Fi l) (schemeDescPbMap ui k h l) (Limits.pullback.lift_snd _ _ _) (f.1 l)) =
             resEq (Fi l) (Limits.pullback.lift (a ≫ k) b (by rw [Category.assoc, el]))
               (Limits.pullback.lift_snd _ _ _) (f.1 l) := fun l b el => by
           refine (resEq_comp (Fi l) (Limits.pullback.lift a b el) (schemeDescPbMap ui k h l)
             (Limits.pullback.lift_snd _ _ _) (Limits.pullback.lift_snd _ _ _) (f.1 l)).trans ?_
           have em : Limits.pullback.lift a b el ≫ schemeDescPbMap ui k h l =
               Limits.pullback.lift (a ≫ k) b (by rw [Category.assoc, el]) :=
             Limits.pullback.hom_ext
               (by dsimp only [schemeDescPbMap]
                   rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
                     Limits.pullback.lift_fst, Limits.pullback.lift_fst])
               (by dsimp only [schemeDescPbMap]
                   rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
                     Limits.pullback.lift_snd])
           exact eq_of_heq ((resEq_heq (Fi l) _ _ _).trans
             ((mu2_res_heq (Fi l) em rfl HEq.rfl).trans (resEq_heq (Fi l) _ _ _).symm))
         rw [hl i b₁ e₁, hl j b₂ e₂]
         exact f.2 i j Z (a ≫ k) b₁ b₂ _ _⟩
    act := fun h a f =>
      ⟨fun i => (Fi i).act _ (mu2Map (Limits.pullback.fst h (ui i)) a) (f.1 i),
       fun i j Z c b₁ b₂ e₁ e₂ => by
         rw [resEq_act, resEq_act, ← mu2Map_comp, ← mu2Map_comp,
           Limits.pullback.lift_fst, Limits.pullback.lift_fst, tr_act]
         exact congrArg ((Fi j).act b₂ (mu2Map c a)) (f.2 i j Z c b₁ b₂ e₁ e₂)⟩
    res_id := fun {W} h f => by
      have hgen : ∀ (q : W ⟶ T₀) (eq : q = h)
          (g : ∀ i, (Fi i).sec (Limits.pullback.snd q (ui i))) (hg : Compat q g),
          (∀ i, resEq (Fi i)
            (Limits.pullback.lift (Limits.pullback.fst q (ui i))
              (Limits.pullback.snd q (ui i))
              (by rw [← eq, Limits.pullback.condition]))
            (Limits.pullback.lift_snd _ _ _) (f.1 i) = g i) →
          (⟨g, hg⟩ : {fn // Compat q fn}) ≍ f := by
        rintro q rfl g hg hfg
        refine heq_of_eq (Subtype.ext (funext fun i => (hfg i).symm.trans ?_))
        have hid : Limits.pullback.lift (Limits.pullback.fst q (ui i))
            (Limits.pullback.snd q (ui i)) Limits.pullback.condition = 𝟙 _ :=
          Limits.pullback.hom_ext
            ((Limits.pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
            ((Limits.pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)
        exact eq_of_heq ((resEq_heq (Fi i) _ _ _).trans
          ((mu2_res_heq (Fi i) hid rfl HEq.rfl).trans ((Fi i).res_id _ _)))
      refine hgen (𝟙 W ≫ h) (Category.id_comp h) _ _ fun i => ?_
      have em : Limits.pullback.lift (Limits.pullback.fst (𝟙 W ≫ h) (ui i))
          (Limits.pullback.snd (𝟙 W ≫ h) (ui i))
          ((congrArg (Limits.pullback.fst (𝟙 W ≫ h) (ui i) ≫ ·) (Category.id_comp h).symm).trans
            Limits.pullback.condition) = schemeDescPbMap ui (𝟙 W) h i :=
        Limits.pullback.hom_ext
          (by dsimp only [schemeDescPbMap]
              rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst, Category.comp_id])
          (by dsimp only [schemeDescPbMap]
              rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd])
      exact eq_of_heq ((resEq_heq (Fi i) _ _ _).trans
        ((mu2_res_heq (Fi i) em rfl HEq.rfl).trans (resEq_heq (Fi i) _ _ _).symm))
    res_comp := fun {W₁ W₂ W₃} k₁ k₂ h f => by
      have hgen : ∀ (q₁ q₂ : W₁ ⟶ T₀) (eq : q₁ = q₂)
          (g₁ : {fn // Compat q₁ fn}) (g₂ : {fn // Compat q₂ fn}),
          (∀ i, g₁.1 i = resEq (Fi i)
            (Limits.pullback.lift (Limits.pullback.fst q₁ (ui i))
              (Limits.pullback.snd q₁ (ui i)) (by rw [← eq, Limits.pullback.condition]))
            (Limits.pullback.lift_snd _ _ _) (g₂.1 i)) → g₁ ≍ g₂ := by
        rintro q _ rfl g₁ g₂ hg
        refine heq_of_eq (Subtype.ext (funext fun i => (hg i).trans ?_))
        have hid : Limits.pullback.lift (Limits.pullback.fst q (ui i))
            (Limits.pullback.snd q (ui i)) Limits.pullback.condition = 𝟙 _ :=
          Limits.pullback.hom_ext
            ((Limits.pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
            ((Limits.pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)
        exact eq_of_heq ((resEq_heq (Fi i) _ _ _).trans
          ((mu2_res_heq (Fi i) hid rfl HEq.rfl).trans ((Fi i).res_id _ _)))
      refine hgen _ _ (Category.assoc k₁ k₂ h).symm _ _ fun i => ?_
      let l₀ : Limits.pullback (k₁ ≫ k₂ ≫ h) (ui i) ⟶
          Limits.pullback ((k₁ ≫ k₂) ≫ h) (ui i) :=
        Limits.pullback.lift (Limits.pullback.fst (k₁ ≫ k₂ ≫ h) (ui i))
          (Limits.pullback.snd (k₁ ≫ k₂ ≫ h) (ui i))
          (by rw [Category.assoc k₁ k₂ h]; exact Limits.pullback.condition)
      have em : schemeDescPbMap ui k₁ (k₂ ≫ h) i ≫ schemeDescPbMap ui k₂ h i =
          l₀ ≫ schemeDescPbMap ui (k₁ ≫ k₂) h i :=
        Limits.pullback.hom_ext
          (by dsimp only [schemeDescPbMap, l₀]
              simp only [Category.assoc, Limits.pullback.lift_fst]
              simp only [← Category.assoc, Limits.pullback.lift_fst])
          (by dsimp only [schemeDescPbMap, l₀]
              simp only [Category.assoc, Limits.pullback.lift_snd])
      refine (resEq_comp (Fi i) (schemeDescPbMap ui k₁ (k₂ ≫ h) i) (schemeDescPbMap ui k₂ h i)
        (Limits.pullback.lift_snd _ _ _) (Limits.pullback.lift_snd _ _ _) (f.1 i)).trans ?_
      refine Eq.trans ?_
        (resEq_comp (Fi i) l₀ (schemeDescPbMap ui (k₁ ≫ k₂) h i)
          (Limits.pullback.lift_snd _ _ _) (Limits.pullback.lift_snd _ _ _) (f.1 i)).symm
      exact eq_of_heq ((resEq_heq (Fi i) _ _ _).trans
        ((mu2_res_heq (Fi i) em rfl HEq.rfl).trans (resEq_heq (Fi i) _ _ _).symm))
    one_act := fun h f => Subtype.ext (funext fun i => by
      change (Fi i).act _ (mu2Map _ (mu2One _)) (f.1 i) = f.1 i
      rw [mu2Map_one, (Fi i).one_act])
    mul_act := fun h a b f => Subtype.ext (funext fun i => by
      change (Fi i).act _ (mu2Map _ (mu2Mul a b)) (f.1 i) = _
      rw [mu2Map_mul, (Fi i).mul_act])
    res_act := fun k h a f => Subtype.ext (funext fun i =>
      (resEq_act (Fi i) (schemeDescPbMap ui k h i) (Limits.pullback.lift_snd _ _ _)
        (mu2Map (Limits.pullback.fst h (ui i)) a) (f.1 i)).trans <| by
        have hfst : schemeDescPbMap ui k h i ≫ Limits.pullback.fst h (ui i) =
            Limits.pullback.fst (k ≫ h) (ui i) ≫ k := Limits.pullback.lift_fst _ _ _
        rw [← mu2Map_comp, hfst, mu2Map_comp])
    free_trans := fun {W} h f₁ f₂ => by
      have hpbcov := pullback_etale_cover h (fun i => (Ui i)) (fun i => (ui i))
        huEt huSurj
      let ζi : ∀ i : ι, Mu2Sec (Limits.pullback h (ui i)) :=
        fun i => ((Fi i).free_trans _ (f₁.1 i) (f₂.1 i)).choose
      have hζi : ∀ i : ι, (Fi i).act _ (ζi i) (f₁.1 i) = f₂.1 i :=
        fun i => ((Fi i).free_trans _ (f₁.1 i) (f₂.1 i)).choose_spec.1
      obtain ⟨ζ, hζ, huniq⟩ := mu2Sec_sheaf _ _ hpbcov.1 hpbcov.2 ζi fun i j Z c₁ c₂ ec => by
        let a : Z ⟶ W := c₁ ≫ Limits.pullback.fst h (ui i)
        let b₁ : Z ⟶ (Ui i) := c₁ ≫ Limits.pullback.snd h (ui i)
        let b₂ : Z ⟶ (Ui j) := c₂ ≫ Limits.pullback.snd h (ui j)
        have e₁ : a ≫ h = b₁ ≫ (ui i) := by
          simp only [a, b₁, Category.assoc, Limits.pullback.condition]
        have e₂ : a ≫ h = b₂ ≫ (ui j) := by
          dsimp only [a, b₂]
          rw [Category.assoc, ← Category.assoc c₁, ec, Category.assoc, Limits.pullback.condition,
            ← Category.assoc]
        have hc1 : Limits.pullback.lift a b₁ e₁ = c₁ :=
          Limits.pullback.hom_ext (Limits.pullback.lift_fst _ _ _)
            (Limits.pullback.lift_snd _ _ _)
        have hc2 : Limits.pullback.lift a b₂ e₂ = c₂ :=
          Limits.pullback.hom_ext ((Limits.pullback.lift_fst _ _ _).trans ec)
            (Limits.pullback.lift_snd _ _ _)
        let y₁ := resEq (Fi j) (Limits.pullback.lift a b₂ e₂)
          (Limits.pullback.lift_snd _ _ _) (f₁.1 j)
        let y₂ := resEq (Fi j) (Limits.pullback.lift a b₂ e₂)
          (Limits.pullback.lift_snd _ _ _) (f₂.1 j)
        apply ((Fi j).free_trans b₂ y₁ y₂).unique
        · dsimp only [y₁, y₂]
          rw [← f₁.2 i j Z a b₁ b₂ e₁ e₂, ← tr_act,
            show mu2Map c₁ (ζi i) = mu2Map (Limits.pullback.lift a b₁ e₁) (ζi i) by rw [hc1],
            ← resEq_act, hζi i, f₂.2 i j Z a b₁ b₂ e₁ e₂]
        · dsimp [y₁, y₂]
          rw [show mu2Map c₂ (ζi j) = mu2Map (Limits.pullback.lift a b₂ e₂) (ζi j) by rw [hc2],
            ← resEq_act, hζi j]
      refine ⟨ζ, Subtype.ext (funext fun i => ?_),
        fun ζ' hζ' => huniq ζ' fun i =>
          ((Fi i).free_trans _ (f₁.1 i) (f₂.1 i)).unique
            (congrFun (congrArg Subtype.val hζ') i) (hζi i)⟩
      change (Fi i).act _ (mu2Map (Limits.pullback.fst h (ui i)) ζ) (f₁.1 i) = f₂.1 i
      rw [hζ i, hζi i]
    sheaf := fun {W} h {κ} V v hvEt hvSurj si hcomp => by
      have hcomp_val : ∀ {Q : Scheme.{0}} (q₁ q₂ : Q ⟶ T₀) (eq : q₁ = q₂)
          (g₁ : {fn // Compat q₁ fn}) (g₂ : {fn // Compat q₂ fn}), g₁ ≍ g₂ →
          ∀ i, g₁.1 i = resEq (Fi i)
            (Limits.pullback.lift (Limits.pullback.fst q₁ (ui i))
              (Limits.pullback.snd q₁ (ui i)) (by rw [eq, Limits.pullback.condition]))
            (Limits.pullback.lift_snd _ _ _) (g₂.1 i) := by
        rintro Q q _ rfl g₁ g₂ hg i
        cases hg
        have hid : Limits.pullback.lift (Limits.pullback.fst q (ui i))
            (Limits.pullback.snd q (ui i)) Limits.pullback.condition = 𝟙 _ :=
          Limits.pullback.hom_ext
            ((Limits.pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
            ((Limits.pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)
        exact eq_of_heq (((Fi i).res_id _ _).symm.trans
          ((mu2_res_heq (Fi i) hid.symm rfl HEq.rfl).trans (resEq_heq (Fi i) _ _ _).symm))
      have hfi : ∀ i : ι, ∃! s : (Fi i).sec (Limits.pullback.snd h (ui i)),
          ∀ r : κ, resEq (Fi i) (schemeDescPbMap ui (v r) h i) (Limits.pullback.lift_snd _ _ _) s =
            (si r).1 i := fun i => by
        let Pi := Limits.pullback h (ui i)
        let Wi : κ → Scheme.{0} := fun r => Limits.pullback (v r ≫ h) (ui i)
        let wi : ∀ r : κ, Wi r ⟶ Pi := fun r => schemeDescPbMap ui (v r) h i
        have hpb : ∀ r : κ, IsPullback (Limits.pullback.fst (v r ≫ h) (ui i)) (wi r)
            (v r) (Limits.pullback.fst h (ui i)) := fun r => by
          have hbig : IsPullback (Limits.pullback.fst (v r ≫ h) (ui i))
              (wi r ≫ Limits.pullback.snd h (ui i)) (v r ≫ h) (ui i) := by
            rw [show wi r ≫ Limits.pullback.snd h (ui i) =
              Limits.pullback.snd (v r ≫ h) (ui i) from Limits.pullback.lift_snd _ _ _]
            exact IsPullback.of_hasPullback (v r ≫ h) (ui i)
          exact IsPullback.of_bot hbig (Limits.pullback.lift_fst _ _ _).symm
            (IsPullback.of_hasPullback h (ui i))
        have hwiEt : ∀ r : κ, Etale (wi r) := fun r =>
          MorphismProperty.of_isPullback (hpb r) (hvEt r)
        let ti : ∀ r : κ, (Fi i).sec (wi r ≫ Limits.pullback.snd h (ui i)) :=
          fun r => secCast (Fi i) (Limits.pullback.lift_snd _ _ _).symm ((si r).1 i)
        obtain ⟨s, hs, huniq⟩ := (Fi i).sheaf (Limits.pullback.snd h (ui i)) Wi wi
          hwiEt (fun p => by
            obtain ⟨r, y, hy⟩ := hvSurj ((Limits.pullback.fst h (ui i)).base p)
            obtain ⟨z, _, hz2⟩ := Scheme.Pullback.exists_preimage_pullback y p hy
            let eIso := (hpb r).isoPullback
            refine ⟨r, eIso.inv.base z, ?_⟩
            have : eIso.inv ≫ wi r = Limits.pullback.snd (v r)
                (Limits.pullback.fst h (ui i)) := by simp [eIso]
            change (eIso.inv ≫ wi r).base z = p; rw [this, hz2]) ti
          fun r₁ r₂ Z c₁ c₂ ec => by
            have hvr : (c₁ ≫ Limits.pullback.fst (v r₁ ≫ h) (ui i)) ≫ v r₁ =
                (c₂ ≫ Limits.pullback.fst (v r₂ ≫ h) (ui i)) ≫ v r₂ := by
              have := congrArg (· ≫ Limits.pullback.fst h (ui i)) ec
              simpa only [Category.assoc, wi, schemeDescPbMap,
                Limits.pullback.lift_fst] using this
            have hc := hcomp r₁ r₂ Z _ _ hvr
            have hcv := hcomp_val _ _ (by rw [← Category.assoc, hvr, Category.assoc]) _ _ hc i
            dsimp only at hcv
            rw [resEq_comp (Fi i) _ (schemeDescPbMap ui _ (v r₂ ≫ h) i)
              (Limits.pullback.lift_snd _ _ _) (Limits.pullback.lift_snd _ _ _)] at hcv
            let l₀ := Limits.pullback.lift
              (Limits.pullback.fst
                ((c₁ ≫ Limits.pullback.fst (v r₁ ≫ h) (ui i)) ≫ v r₁ ≫ h) (ui i))
              (Limits.pullback.snd
                ((c₁ ≫ Limits.pullback.fst (v r₁ ≫ h) (ui i)) ≫ v r₁ ≫ h) (ui i))
              (by rw [← Category.assoc, hvr, Category.assoc, Limits.pullback.condition])
            let l₁ : Z ⟶ Limits.pullback ((c₁ ≫ Limits.pullback.fst _ (ui i)) ≫ v r₁ ≫ h) (ui i) :=
              Limits.pullback.lift (𝟙 Z) (c₁ ≫ Limits.pullback.snd (v r₁ ≫ h) (ui i))
                (by simp only [Category.id_comp, Category.assoc, Limits.pullback.condition])
            have hcvL := resEq_comp (Fi i) l₁
              (schemeDescPbMap ui (c₁ ≫ Limits.pullback.fst (v r₁ ≫ h) (ui i)) (v r₁ ≫ h) i)
              (Limits.pullback.lift_snd _ _ _) (Limits.pullback.lift_snd _ _ _) ((si r₁).1 i)
            have hcvR := resEq_comp (Fi i) l₁
              (l₀ ≫ schemeDescPbMap ui (c₂ ≫ Limits.pullback.fst (v r₂ ≫ h) (ui i)) (v r₂ ≫ h) i)
              ((Category.assoc _ _ _).trans
                ((congrArg (l₀ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
                (Limits.pullback.lift_snd _ _ _)))
              (Limits.pullback.lift_snd _ _ _) ((si r₂).1 i)
            have hcv1 := hcvL.symm.trans
              ((congrArg (resEq (Fi i) l₁ (Limits.pullback.lift_snd _ _ _)) hcv).trans hcvR)
            have em1 : l₁ ≫ schemeDescPbMap ui (c₁ ≫ Limits.pullback.fst (v r₁ ≫ h) (ui i))
                (v r₁ ≫ h) i = c₁ :=
              Limits.pullback.hom_ext
                (by dsimp only [l₁, schemeDescPbMap]
                    rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
                      Limits.pullback.lift_fst, Category.id_comp])
                (by dsimp only [l₁, schemeDescPbMap]
                    rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd])
            have em2 : l₁ ≫ l₀ ≫
                schemeDescPbMap ui
                  (c₂ ≫ Limits.pullback.fst (v r₂ ≫ h) (ui i)) (v r₂ ≫ h) i = c₂ :=
              Limits.pullback.hom_ext
                (by dsimp only [l₁, l₀, schemeDescPbMap]
                    simp only [Category.assoc, Limits.pullback.lift_fst]
                    simp only [← Category.assoc, Limits.pullback.lift_fst, Category.id_comp])
                (by dsimp only [l₁, l₀, schemeDescPbMap]
                    simp only [Category.assoc, Limits.pullback.lift_snd]
                    have hec := congrArg (· ≫ Limits.pullback.snd h (ui i)) ec
                    simpa only [Category.assoc, wi, schemeDescPbMap,
                      Limits.pullback.lift_snd] using hec)
            exact (mu2_res_heq (Fi i) rfl (Limits.pullback.lift_snd _ _ _)
                (secCast_heq (Fi i) _ _)).trans <|
              (mu2_res_heq (Fi i) em1.symm rfl HEq.rfl).trans <|
              (resEq_heq (Fi i) _ _ _).symm.trans <| (heq_of_eq hcv1).trans <|
              (resEq_heq (Fi i) _ _ _).trans <|
              (mu2_res_heq (Fi i) em2 rfl HEq.rfl).trans
              (mu2_res_heq (Fi i) rfl (Limits.pullback.lift_snd _ _ _).symm
                (secCast_heq (Fi i) _ _).symm)
        exact ⟨s, fun r => eq_of_heq ((resEq_heq (Fi i) _ _ s).trans
            ((heq_of_eq (hs r)).trans (secCast_heq (Fi i) _ _))),
          fun s' hs' => huniq s' fun r => eq_of_heq ((resEq_heq (Fi i) _ _ s').symm.trans
            ((heq_of_eq (hs' r)).trans (secCast_heq (Fi i) _ _).symm))⟩
      let f : ∀ i : ι, (Fi i).sec (Limits.pullback.snd h (ui i)) :=
        fun i => (hfi i).choose
      have hf : Compat h f := fun i j Z a b₁ b₂ e₁ e₂ => by
        have hpv := pullback_etale_cover a V v hvEt hvSurj
        refine mu2_sec_locality (Fi j) _ _ hpv.1 hpv.2 fun r => ?_
        rw [← tr_nat]
        let pr₁ := Limits.pullback.fst a (v r)
        let pr₂ := Limits.pullback.snd a (v r)
        have hsub : ∀ (l : ι) (b : Z ⟶ (Ui l)) (el : a ≫ h = b ≫ (ui l)),
            (Fi l).res pr₁ b (resEq (Fi l) (Limits.pullback.lift a b el)
              (Limits.pullback.lift_snd _ _ _) (f l)) =
            resEq (Fi l) (Limits.pullback.lift pr₂ (pr₁ ≫ b)
              (by rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc, el,
                Category.assoc])) (Limits.pullback.lift_snd _ _ _) ((si r).1 l) :=
          fun l b el => by
            refine Eq.trans ?_
              ((congrArg (resEq (Fi l) _ (Limits.pullback.lift_snd _ _ _))
                ((hfi l).choose_spec.1 r)).symm.trans
                (resEq_comp (Fi l) _ (schemeDescPbMap ui (v r) h l)
                  (Limits.pullback.lift_snd _ _ _) (Limits.pullback.lift_snd _ _ _) (f l))).symm
            have em : pr₁ ≫ Limits.pullback.lift a b el =
                Limits.pullback.lift pr₂ (pr₁ ≫ b)
                  (by dsimp only [pr₁, pr₂]
                      rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc, el,
                        ← Category.assoc]) ≫
                  schemeDescPbMap ui (v r) h l :=
              Limits.pullback.hom_ext
                (by dsimp only [schemeDescPbMap, pr₁, pr₂]
                    simp only [Category.assoc, Limits.pullback.lift_fst]
                    rw [← Category.assoc, Limits.pullback.lift_fst, Limits.pullback.condition])
                (by dsimp only [schemeDescPbMap, pr₁, pr₂]
                    simp only [Category.assoc, Limits.pullback.lift_snd])
            exact eq_of_heq <|
              (mu2_res_heq (Fi l) rfl (Limits.pullback.lift_snd _ _ _).symm
                (resEq_heq (Fi l) _ _ _)).trans <|
              ((Fi l).res_comp pr₁ _ _ _).trans <|
              (mu2_res_heq (Fi l) em rfl HEq.rfl).trans (resEq_heq (Fi l) _ _ _).symm
        rw [hsub i b₁ e₁, hsub j b₂ e₂]
        exact (si r).2 i j _ pr₂ (pr₁ ≫ b₁) (pr₁ ≫ b₂) _ _
      exact ⟨⟨f, hf⟩, fun r => Subtype.ext (funext fun i => (hfi i).choose_spec.1 r),
        fun g hg => Subtype.ext (funext fun i => (hfi i).choose_spec.2 (g.1 i) fun r =>
          congrFun (congrArg Subtype.val (hg r)) i)⟩
    loc_nonempty := fun t => by
      obtain ⟨i₀, y₀, hy₀⟩ := huSurj t
      obtain ⟨V, v, z, hvEt, hvz, ⟨s₀⟩⟩ := (Fi i₀).loc_nonempty y₀
      have _ := hvEt; have _ := huEt i₀
      let h : V ⟶ T₀ := v ≫ (ui i₀)
      have hhEt : Etale h := inferInstance
      have hhz : h.base z = t := by
        change (ui i₀).base (v.base z) = t; rw [hvz, hy₀]
      let f : ∀ j : ι, (Fi j).sec (Limits.pullback.snd h (ui j)) := fun j =>
        tr (Limits.pullback.fst h (ui j) ≫ v) (Limits.pullback.snd h (ui j))
          (by simpa only [h, Category.assoc] using Limits.pullback.condition)
          ((Fi i₀).res (Limits.pullback.fst h (ui j)) v s₀)
      have hf : Compat h f := fun j₁ j₂ Z a b₁ b₂ e₁ e₂ => by
        have hside : ∀ (j : ι) (b : Z ⟶ (Ui j)) (ej : a ≫ h = b ≫ (ui j)),
            resEq (Fi j) (Limits.pullback.lift a b ej) (Limits.pullback.lift_snd _ _ _)
              (f j) =
            tr (a ≫ v) b (by simpa only [h, Category.assoc] using ej)
              ((Fi i₀).res a v s₀) := fun j b ej => by
          dsimp [f, resEq]
          rw [← tr_nat]
          have em1 : Limits.pullback.lift a b ej ≫ Limits.pullback.fst h (ui j) ≫ v =
              a ≫ v := by rw [← Category.assoc, Limits.pullback.lift_fst]
          have em2 : Limits.pullback.lift a b ej ≫ Limits.pullback.snd h (ui j) = b :=
            Limits.pullback.lift_snd _ _ _
          have htr_h : ∀ (c₁ c₁' : Z ⟶ (Ui i₀)) (c₂ c₂' : Z ⟶ (Ui j))
              (ec₁ : c₁ = c₁') (ec₂ : c₂ = c₂') (e : c₁ ≫ (ui i₀) = c₂ ≫ (ui j))
              (e' : c₁' ≫ (ui i₀) = c₂' ≫ (ui j))
              (t₁ : (Fi i₀).sec c₁) (t₂ : (Fi i₀).sec c₁'),
              t₁ ≍ t₂ → tr c₁ c₂ e t₁ ≍ tr c₁' c₂' e' t₂ := by
            rintro _ _ _ _ rfl rfl _ _ _ _ ht; cases ht; rfl
          exact eq_of_heq <| (secCast_heq (Fi j) _ _).trans <|
            htr_h _ _ _ _ em1 em2 _ _ _ _
              (((Fi i₀).res_comp _ _ v s₀).trans
                (mu2_res_heq (Fi i₀) (Limits.pullback.lift_fst _ _ _) rfl HEq.rfl))
        rw [hside j₁ b₁ e₁, hside j₂ b₂ e₂, tr_coc]
      exact ⟨V, h, z, hhEt, hhz, ⟨⟨f, hf⟩⟩⟩ }

private noncomputable def bmu2DescPbMap {T : ComplexScheme} {ι : Type} {U : ι → ComplexScheme}
    (u : ∀ i, U i ⟶ T) {W₁ W₂ : Scheme.{0}} (k : W₁ ⟶ W₂) (h : W₂ ⟶ T.left) (i : ι) :
    Limits.pullback (k ≫ h) (u i).left ⟶ Limits.pullback h (u i).left :=
  schemeDescPbMap (fun j => (u j).left) k h i

private noncomputable def bmu2DescObj {T : ComplexScheme} {ι : Type} {U : ι → ComplexScheme}
    {u : ∀ i, U i ⟶ T} (hcov : IsEtaleCoverC U u)
    (D : EtaleDescentDatumC bmu2Fib U u) : Mu2Torsor T.left :=
  schemeDescObj (fun i => (u i).left) hcov.1 hcov.2 (fun i => D.obj i)
    (fun b₁ b₂ e s => bmu2DescTr D b₁ b₂ e s)
    (fun k b₁ b₂ e s => bmu2DescTr_nat D k b₁ b₂ e s)
    (fun b₁ b₂ e a s => bmu2DescTr_act D b₁ b₂ e a s)
    (fun b₁ b₂ b₃ e₁₂ e₂₃ s => bmu2DescTr_coc D b₁ b₂ b₃ e₁₂ e₂₃ s)

/-- Effective descent of `Mu2Torsor` objects along an arbitrary-index etale cover. -/
private lemma bmu2_obj_descent {T : ComplexScheme} {ι : Type} {U : ι → ComplexScheme}
    {u : ∀ i, U i ⟶ T} (hcov : IsEtaleCoverC U u)
    (D : EtaleDescentDatumC bmu2Fib U u) :
    ∃ (x : bmu2Fib.Obj T) (θ : ∀ i : ι,
      letI := bmu2Fib.objGroupoid T
      letI := bmu2Fib.objGroupoid (U i)
      (bmu2Fib.pull (u i)).obj x ⟶ D.obj i),
      ∀ {i j : ι} {W : ComplexScheme} (p₁ : W ⟶ U i) (p₂ : W ⟶ U j)
          (e : p₁ ≫ u i = p₂ ≫ u j),
        letI := bmu2Fib.objGroupoid W
        letI := bmu2Fib.objGroupoid T
        letI := bmu2Fib.objGroupoid (U i)
        letI := bmu2Fib.objGroupoid (U j)
        (bmu2Fib.pull p₁).map (θ i) ≫ D.trans p₁ p₂ e =
          (bmu2Fib.pullComp p₁ (u i)).inv.app x ≫
            eqToHom (congrArg (fun k => (bmu2Fib.pull k).obj x) e) ≫
            (bmu2Fib.pullComp p₂ (u j)).hom.app x ≫
            (bmu2Fib.pull p₂).map (θ j) := by
  let tr : ∀ {i j : ι} {Z : Scheme.{0}} (b₁ : Z ⟶ (U i).left) (b₂ : Z ⟶ (U j).left),
      b₁ ≫ (u i).left = b₂ ≫ (u j).left → (D.obj i).sec b₁ → (D.obj j).sec b₂ :=
    fun b₁ b₂ e s => bmu2DescTr D b₁ b₂ e s
  have tr_nat : ∀ {i j : ι} {Z' Z : Scheme.{0}} (k : Z' ⟶ Z)
      (b₁ : Z ⟶ (U i).left) (b₂ : Z ⟶ (U j).left) (e : b₁ ≫ (u i).left = b₂ ≫ (u j).left)
      (s : (D.obj i).sec b₁),
      tr (k ≫ b₁) (k ≫ b₂) (by simp only [Category.assoc, e]) ((D.obj i).res k b₁ s) =
        (D.obj j).res k b₂ (tr b₁ b₂ e s) := fun k b₁ b₂ e s => bmu2DescTr_nat D k b₁ b₂ e s
  have tr_act : ∀ {i j : ι} {Z : Scheme.{0}} (b₁ : Z ⟶ (U i).left) (b₂ : Z ⟶ (U j).left)
      (e : b₁ ≫ (u i).left = b₂ ≫ (u j).left) (a : Mu2Sec Z) (s : (D.obj i).sec b₁),
      tr b₁ b₂ e ((D.obj i).act b₁ a s) = (D.obj j).act b₂ a (tr b₁ b₂ e s) :=
    fun b₁ b₂ e a s => bmu2DescTr_act D b₁ b₂ e a s
  have tr_coc : ∀ {i j l : ι} {Z : Scheme.{0}} (b₁ : Z ⟶ (U i).left) (b₂ : Z ⟶ (U j).left)
      (b₃ : Z ⟶ (U l).left) (e₁₂ : b₁ ≫ (u i).left = b₂ ≫ (u j).left)
      (e₂₃ : b₂ ≫ (u j).left = b₃ ≫ (u l).left) (s : (D.obj i).sec b₁),
      tr b₂ b₃ e₂₃ (tr b₁ b₂ e₁₂ s) = tr b₁ b₃ (e₁₂.trans e₂₃) s :=
    fun b₁ b₂ b₃ e₁₂ e₂₃ s => bmu2DescTr_coc D b₁ b₂ b₃ e₁₂ e₂₃ s
  -- Define descended `Mu2Torsor T.left`
  let Compat : ∀ {W : Scheme.{0}} (h : W ⟶ T.left),
      (∀ i : ι, (D.obj i).sec (Limits.pullback.snd h (u i).left)) → Prop :=
    fun {W} h f =>
      ∀ (i j : ι) (Z : Scheme.{0}) (a : Z ⟶ W) (b₁ : Z ⟶ (U i).left) (b₂ : Z ⟶ (U j).left)
        (e₁ : a ≫ h = b₁ ≫ (u i).left) (e₂ : a ≫ h = b₂ ≫ (u j).left),
        tr b₁ b₂ (e₁.symm.trans e₂)
          (resEq (D.obj i) (Limits.pullback.lift a b₁ e₁) (Limits.pullback.lift_snd _ _ _)
            (f i)) =
        resEq (D.obj j) (Limits.pullback.lift a b₂ e₂) (Limits.pullback.lift_snd _ _ _) (f j)
  let pbMap : ∀ {W₁ W₂ : Scheme.{0}} (k : W₁ ⟶ W₂) (h : W₂ ⟶ T.left) (i : ι),
      Limits.pullback (k ≫ h) (u i).left ⟶ Limits.pullback h (u i).left :=
    fun k h i => Limits.pullback.lift (Limits.pullback.fst (k ≫ h) (u i).left ≫ k)
      (Limits.pullback.snd (k ≫ h) (u i).left)
      (by simp only [Category.assoc, Limits.pullback.condition])
  let pbMap : ∀ {W₁ W₂ : Scheme.{0}} (k : W₁ ⟶ W₂) (h : W₂ ⟶ T.left) (i : ι),
      Limits.pullback (k ≫ h) (u i).left ⟶ Limits.pullback h (u i).left :=
    fun k h i => bmu2DescPbMap u k h i
  let x : Mu2Torsor T.left := bmu2DescObj hcov D
  let θH : ∀ i : ι, Mu2Hom (pullMu2 (u i).left x) (D.obj i) := fun i =>
    { app := fun {Z} b f =>
        resEq (D.obj i) (Limits.pullback.lift (𝟙 Z) b (Category.id_comp _))
          (Limits.pullback.lift_snd _ _ _) (f.1 i)
      natural := fun {Z₁ Z₂} k b f => by
        have hval : ∀ (q₁ q₂ : Z₁ ⟶ T.left) (eq : q₁ = q₂) (g : x.sec q₁),
            (secCast x eq g).1 i = resEq (D.obj i)
              (Limits.pullback.lift (Limits.pullback.fst q₂ (u i).left)
                (Limits.pullback.snd q₂ (u i).left) (by rw [← eq, Limits.pullback.condition]))
              (Limits.pullback.lift_snd _ _ _) (g.1 i) := by
          rintro q _ rfl g
          have hid : Limits.pullback.lift (Limits.pullback.fst q (u i).left)
              (Limits.pullback.snd q (u i).left) Limits.pullback.condition = 𝟙 _ :=
            Limits.pullback.hom_ext (by simp) (by simp)
          exact eq_of_heq (((D.obj i).res_id _ _).symm.trans
            ((mu2_res_heq (D.obj i) hid.symm rfl HEq.rfl).trans (resEq_heq (D.obj i) _ _ _).symm))
        change resEq (D.obj i) (Limits.pullback.lift (𝟙 Z₁) (k ≫ b) _) _
            ((secCast x (Category.assoc k b (u i).left).symm
              (x.res k (b ≫ (u i).left) f)).1 i) = _
        let l₁ := Limits.pullback.lift (𝟙 Z₁) (k ≫ b)
          (Category.id_comp ((k ≫ b) ≫ (u i).left))
        let l₂ := Limits.pullback.lift
          (Limits.pullback.fst (k ≫ b ≫ (u i).left) (u i).left)
          (Limits.pullback.snd (k ≫ b ≫ (u i).left) (u i).left)
          (by rw [← Category.assoc k b (u i).left, Limits.pullback.condition])
        have hr1 := hval ((k ≫ b) ≫ (u i).left) (k ≫ b ≫ (u i).left)
          (Category.assoc k b (u i).left).symm (x.res k (b ≫ (u i).left) f)
        have hr2 := resEq_comp (D.obj i) l₁ l₂ (Limits.pullback.lift_snd _ _ _)
          (Limits.pullback.lift_snd _ _ _)
          (resEq (D.obj i) (pbMap k (b ≫ (u i).left) i) (Limits.pullback.lift_snd _ _ _) (f.1 i))
        have hr3 := resEq_comp (D.obj i) (l₁ ≫ l₂) (pbMap k (b ≫ (u i).left) i)
          (Limits.pullback.lift_snd _ _ _)
          ((Category.assoc _ _ _).trans ((congrArg (l₁ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
            (Limits.pullback.lift_snd _ _ _))) (f.1 i)
        refine ((congrArg (resEq (D.obj i) l₁ (Limits.pullback.lift_snd _ _ _)) hr1).trans
          (hr2.trans hr3)).trans ?_
        have em : (l₁ ≫ l₂) ≫ pbMap k (b ≫ (u i).left) i =
            k ≫ Limits.pullback.lift (𝟙 Z₂) b (Category.id_comp _) := by
          have hf1 : pbMap k (b ≫ (u i).left) i ≫
              Limits.pullback.fst (b ≫ (u i).left) (u i).left =
              Limits.pullback.fst (k ≫ b ≫ (u i).left) (u i).left ≫ k :=
            Limits.pullback.lift_fst _ _ _
          have hf2 : l₂ ≫ Limits.pullback.fst (k ≫ b ≫ (u i).left) (u i).left =
              Limits.pullback.fst ((k ≫ b) ≫ (u i).left) (u i).left :=
            Limits.pullback.lift_fst _ _ _
          have hf3 : l₁ ≫ Limits.pullback.fst ((k ≫ b) ≫ (u i).left) (u i).left = 𝟙 Z₁ :=
            Limits.pullback.lift_fst _ _ _
          have hs1 : pbMap k (b ≫ (u i).left) i ≫
              Limits.pullback.snd (b ≫ (u i).left) (u i).left =
              Limits.pullback.snd (k ≫ b ≫ (u i).left) (u i).left :=
            Limits.pullback.lift_snd _ _ _
          have hs2 : l₂ ≫ Limits.pullback.snd (k ≫ b ≫ (u i).left) (u i).left =
              Limits.pullback.snd ((k ≫ b) ≫ (u i).left) (u i).left :=
            Limits.pullback.lift_snd _ _ _
          have hs3 : l₁ ≫ Limits.pullback.snd ((k ≫ b) ≫ (u i).left) (u i).left = k ≫ b :=
            Limits.pullback.lift_snd _ _ _
          refine Limits.pullback.hom_ext ?_ ?_
          · have hL1 := (Category.assoc (l₁ ≫ l₂) (pbMap k (b ≫ (u i).left) i) _).trans
              (congrArg ((l₁ ≫ l₂) ≫ ·) hf1)
            have hL2 := (Category.assoc (l₁ ≫ l₂) _ k).symm.trans
              (congrArg (· ≫ k) (((Category.assoc l₁ l₂ _).trans
                (congrArg (l₁ ≫ ·) hf2)).trans hf3))
            have hR : (k ≫ Limits.pullback.lift (𝟙 Z₂) b (Category.id_comp _)) ≫
                Limits.pullback.fst (b ≫ (u i).left) (u i).left = k :=
              (Category.assoc k _ _).trans
                ((congrArg (k ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans (Category.comp_id k))
            exact (hL1.trans (hL2.trans (Category.id_comp k))).trans hR.symm
          · have hL1 := (Category.assoc (l₁ ≫ l₂) (pbMap k (b ≫ (u i).left) i) _).trans
              (congrArg ((l₁ ≫ l₂) ≫ ·) hs1)
            have hL2 := ((Category.assoc l₁ l₂ _).trans (congrArg (l₁ ≫ ·) hs2)).trans hs3
            have hR : (k ≫ Limits.pullback.lift (𝟙 Z₂) b (Category.id_comp _)) ≫
                Limits.pullback.snd (b ≫ (u i).left) (u i).left = k ≫ b :=
              (Category.assoc k _ _).trans (congrArg (k ≫ ·) (Limits.pullback.lift_snd _ _ _))
            exact (hL1.trans hL2).trans hR.symm
        exact eq_of_heq <| (resEq_heq (D.obj i) _ _ _).trans <|
          (mu2_res_heq (D.obj i) em rfl HEq.rfl).trans <|
          ((D.obj i).res_comp k _ _ _).symm.trans
          (mu2_res_heq (D.obj i) rfl (Limits.pullback.lift_snd _ _ _)
            (resEq_heq (D.obj i) _ _ _).symm)
      equivar := fun {Z} b a f => by
        change resEq (D.obj i) _ _ ((D.obj i).act _ _ (f.1 i)) = _
        rw [resEq_act, ← mu2Map_comp, Limits.pullback.lift_fst, mu2Map_id] }
  refine ⟨x, fun i => bmu2MorEquiv _ _ (θH i), fun {i j W} p₁ p₂ e =>
    bmu2_mor_ext _ _ fun {Z} m f => ?_⟩
  rw [bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink]
  dsimp only [mu2HomComp]
  have hpm : ∀ (l : ι) (p : W ⟶ U l) (g : x.sec ((m ≫ p.left) ≫ (u l).left)),
      ((bmu2MorEquiv _ _).symm
        (letI := bmu2Groupoid T; letI := bmu2Groupoid (U l); letI := bmu2Groupoid W
         (bmu2Pull p).map (bmu2MorEquiv _ _ (θH l)))).app m g =
        (θH l).app (m ≫ p.left) g := fun l p g => by
    dsimp [bmu2Pull, pullMu2Hom]; simp only [Equiv.symm_apply_apply]; rfl
  refine (congrArg (((bmu2MorEquiv _ _).symm (D.trans p₁ p₂ e)).app m) (hpm i p₁ f)).trans ?_
  refine Eq.trans ?_ (hpm j p₂ _).symm
  refine Eq.trans ?_ (congrArg ((θH j).app (m ≫ p₂.left))
    ((bmu2_pullComp_hom_app p₂ (u j) x m _).trans
      ((congrArg (secCast x _) (bmu2_eqToHom_pull e x m _)).trans
        (congrArg (fun t => secCast x _ (secCast x _ t))
          (bmu2_pullComp_inv_app p₁ (u i) x m f))))).symm
  have e₂ : 𝟙 Z ≫ ((m ≫ p₁.left) ≫ (u i).left) = (m ≫ p₂.left) ≫ (u j).left :=
    (Category.id_comp _).trans ((Category.assoc m p₁.left (u i).left).trans
      ((congrArg (fun k : W ⟶ T => m ≫ k.left) e).trans
        (Category.assoc m p₂.left (u j).left).symm))
  have hcompat := f.2 i j Z (𝟙 Z) (m ≫ p₁.left) (m ≫ p₂.left)
    (Category.id_comp _) e₂
  have hval : ∀ (q₁ q₂ : Z ⟶ T.left) (eq : q₁ = q₂) (g : x.sec q₁),
      (secCast x eq g).1 j = resEq (D.obj j)
        (Limits.pullback.lift (Limits.pullback.fst q₂ (u j).left)
          (Limits.pullback.snd q₂ (u j).left) (by rw [← eq, Limits.pullback.condition]))
        (Limits.pullback.lift_snd _ _ _) (g.1 j) := by
    rintro q _ rfl g
    have hid : Limits.pullback.lift (Limits.pullback.fst q (u j).left)
        (Limits.pullback.snd q (u j).left) Limits.pullback.condition = 𝟙 _ :=
      Limits.pullback.hom_ext (by simp) (by simp)
    exact eq_of_heq (((D.obj j).res_id _ _).symm.trans
      ((mu2_res_heq (D.obj j) hid.symm rfl HEq.rfl).trans (resEq_heq (D.obj j) _ _ _).symm))
  have hRHS : (θH j).app (m ≫ p₂.left)
      (secCast x (Category.assoc m p₂.left (u j).left).symm
        (secCast x (congrArg (fun k : W ⟶ T => m ≫ k.left) e)
          (secCast x (Category.assoc m p₁.left (u i).left) f))) =
      resEq (D.obj j) (Limits.pullback.lift (𝟙 Z) (m ≫ p₂.left) e₂)
        (Limits.pullback.lift_snd _ _ _) (f.1 j) := by
    have e₁₂ : (m ≫ p₁.left) ≫ (u i).left = (m ≫ p₂.left) ≫ (u j).left :=
      (Category.assoc m p₁.left (u i).left).trans
        ((congrArg (fun k : W ⟶ T => m ≫ k.left) e).trans
          (Category.assoc m p₂.left (u j).left).symm)
    have hsc : secCast x (Category.assoc m p₂.left (u j).left).symm
        (secCast x (congrArg (fun k : W ⟶ T => m ≫ k.left) e)
          (secCast x (Category.assoc m p₁.left (u i).left) f)) =
        secCast x e₁₂ f :=
      eq_of_heq <| (secCast_heq x _ _).trans <| (secCast_heq x _ _).trans <|
        (secCast_heq x _ f).trans (secCast_heq x _ f).symm
    rw [hsc]
    let lA := Limits.pullback.lift (𝟙 Z) (m ≫ p₂.left)
      (Category.id_comp ((m ≫ p₂.left) ≫ (u j).left))
    let lB : Limits.pullback ((m ≫ p₂.left) ≫ (u j).left) (u j).left ⟶
        Limits.pullback ((m ≫ p₁.left) ≫ (u i).left) (u j).left :=
      Limits.pullback.lift (Limits.pullback.fst ((m ≫ p₂.left) ≫ (u j).left) (u j).left)
        (Limits.pullback.snd ((m ≫ p₂.left) ≫ (u j).left) (u j).left)
        (by rw [e₁₂]; exact Limits.pullback.condition)
    refine (congrArg (resEq (D.obj j) lA (Limits.pullback.lift_snd _ _ _))
      (hval ((m ≫ p₁.left) ≫ (u i).left) ((m ≫ p₂.left) ≫ (u j).left) e₁₂ f)).trans ?_
    refine (resEq_comp (D.obj j) lA lB (Limits.pullback.lift_snd _ _ _)
      (Limits.pullback.lift_snd _ _ _) (f.1 j)).trans ?_
    have em : lA ≫ lB = Limits.pullback.lift (𝟙 Z) (m ≫ p₂.left) e₂ :=
      Limits.pullback.hom_ext
        (by dsimp only [lA, lB]
            rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst,
              Limits.pullback.lift_fst])
        (by dsimp only [lA, lB]
            rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
              Limits.pullback.lift_snd])
    exact eq_of_heq ((resEq_heq (D.obj j) _ _ _).trans
      ((mu2_res_heq (D.obj j) em rfl HEq.rfl).trans (resEq_heq (D.obj j) _ _ _).symm))
  rw [hRHS, ← hcompat]
  -- Relate `((bmu2MorEquiv _ _).symm (D.trans p₁ p₂ e)).app m t` to `tr`.
  let t : (D.obj i).sec (m ≫ p₁.left) := (θH i).app (m ≫ p₁.left) f
  change ((bmu2MorEquiv _ _).symm (D.trans p₁ p₂ e)).app m t = tr (m ≫ p₁.left) (m ≫ p₂.left) _ t
  let ZC : ComplexScheme := Over.mk ((m ≫ p₁.left) ≫ (U i).hom)
  let mC : ZC ⟶ W := Over.homMk m (by dsimp [ZC]; rw [Category.assoc, Over.w p₁])
  have hdn := congrArg (fun γ =>
    ((bmu2MorEquiv (pullMu2 (mC ≫ p₁).left (D.obj i))
      (pullMu2 (mC ≫ p₂).left (D.obj j))).symm γ).app (𝟙 Z)
      (secCast (D.obj i) (Category.id_comp (m ≫ p₁.left)).symm t))
    (D.trans_natural mC p₁ p₂ e)
  rw [bmu2_reindexHom_app] at hdn
  refine Eq.trans ?_ (congrArg (secCast (D.obj j) (Category.id_comp (m ≫ p₂.left))) hdn.symm)
  have hidm : 𝟙 Z ≫ m = m := Category.id_comp m
  have happ_h : ∀ (n : Z ⟶ W.left) (en : n = m)
      (s₁ : (D.obj i).sec (n ≫ p₁.left)) (s₂ : (D.obj i).sec (m ≫ p₁.left)),
      s₁ ≍ s₂ → ((bmu2MorEquiv _ _).symm (D.trans p₁ p₂ e)).app n s₁ ≍
        ((bmu2MorEquiv _ _).symm (D.trans p₁ p₂ e)).app m s₂ := by
    rintro _ rfl _ _ hs; cases hs; rfl
  exact eq_of_heq <|
    (happ_h (𝟙 Z ≫ m) hidm _ t
      ((secCast_heq (D.obj i) _ _).trans (secCast_heq (D.obj i) _ t))).symm.trans <|
    (secCast_heq (D.obj j) _ _).symm.trans (secCast_heq (D.obj j) _ _).symm

/-- The separated finite-type Deligne-Mumford stack `B μ₂` over `Spec ℂ`. -/
private lemma bmu2_hom_gluing {T : ComplexScheme} {ι : Type} {U : ι → ComplexScheme}
    {u : ∀ i, U i ⟶ T} (hcov : IsEtaleCoverC U u) (x y : bmu2Fib.Obj T)
    (α : ∀ i : ι, letI := bmu2Fib.objGroupoid T; letI := bmu2Fib.objGroupoid (U i)
      (bmu2Fib.pull (u i)).obj x ⟶ (bmu2Fib.pull (u i)).obj y)
    (hcomp : ∀ (i j : ι) (W : ComplexScheme) (p₁ : W ⟶ U i) (p₂ : W ⟶ U j)
      (e : p₁ ≫ u i = p₂ ≫ u j),
        reindexHom bmu2Fib p₁ e e (α i) = reindexHom bmu2Fib p₂ rfl rfl (α j)) :
    letI := bmu2Fib.objGroupoid T
    ∃ β : x ⟶ y, ∀ i : ι,
      letI := bmu2Fib.objGroupoid (U i)
      (bmu2Fib.pull (u i)).map β = α i := by
  let αi : ∀ i, Mu2Hom (pullMu2 (u i).left x) (pullMu2 (u i).left y) :=
    fun i => (bmu2MorEquiv _ _).symm (α i)
  obtain ⟨β, hβ⟩ := mu2Hom_glue_exists (fun i => (U i).left) (fun i => (u i).left)
    hcov.1 hcov.2 αi fun i j Z p₁ p₂ e s => by
      let W : ComplexScheme := Over.mk (p₁ ≫ (U i).hom)
      let p₁C : W ⟶ U i := Over.homMk p₁ rfl
      let p₂C : W ⟶ U j := Over.homMk p₂ (by
        dsimp [W]; rw [← Over.w (u i), ← Category.assoc, e, Category.assoc, Over.w (u j)])
      have ep : p₁C ≫ u i = p₂C ≫ u j := Over.OverMorphism.ext e
      have hc1 := bmu2_reindexHom_app p₁C ep ep (α i) (𝟙 Z)
        (secCast x (Category.id_comp (p₂ ≫ (u j).left)).symm (secCast x e s))
      have hc2 := bmu2_reindexHom_app p₂C (rfl : p₂C ≫ u j = p₂C ≫ u j)
        (rfl : p₂C ≫ u j = p₂C ≫ u j) (α j) (𝟙 Z)
        (secCast x (Category.id_comp (p₂ ≫ (u j).left)).symm (secCast x e s))
      have hc0 := congrArg (fun γ => ((bmu2MorEquiv (pullMu2 (p₂C ≫ u j).left x)
        (pullMu2 (p₂C ≫ u j).left y)).symm γ).app (𝟙 Z)
        (secCast x (Category.id_comp (p₂ ≫ (u j).left)).symm (secCast x e s)))
        (hcomp i j W p₁C p₂C ep)
      have hc := hc1.symm.trans (hc0.trans hc2)
      have h1 : ∀ (l : ι) (q : Z ⟶ (U l).left) (t₁ : x.sec ((𝟙 Z ≫ q) ≫ (u l).left))
          (t₂ : x.sec (q ≫ (u l).left)), t₁ ≍ t₂ → (αi l).app (𝟙 Z ≫ q) t₁ ≍ (αi l).app q t₂ :=
        fun l q t₁ t₂ ht => by
          have hq : 𝟙 Z ≫ q = q := Category.id_comp q
          have : ∀ (q' : Z ⟶ (U l).left), q' = q → ∀ (r₁ : x.sec (q' ≫ (u l).left)),
              r₁ ≍ t₂ → (αi l).app q' r₁ ≍ (αi l).app q t₂ := by
            rintro _ rfl _ hr; cases hr; rfl
          exact this _ hq t₁ ht
      exact eq_of_heq <| (secCast_heq y e _).trans <|
        (h1 i p₁ _ s ((secCast_heq x _ _).trans
          ((secCast_heq x _ _).trans (secCast_heq x e s)))).symm.trans <|
        (secCast_heq y _ _).symm.trans <| (heq_of_eq hc).trans <|
        (secCast_heq y _ _).trans
        (h1 j p₂ _ (secCast x e s) ((secCast_heq x _ _).trans (secCast_heq x _ _)))
  refine ⟨bmu2MorEquiv x y β, fun i => bmu2_mor_ext _ _ fun p s => ?_⟩
  refine (bmu2_pull_map_app (u i) (bmu2MorEquiv x y β) p s).trans ?_
  rw [(bmu2MorEquiv x y).symm_apply_apply]
  exact congrArg (fun γ => γ.app p s) (hβ i)

private noncomputable abbrev bmu2Stack : DeligneMumfordStackC where
  toFiberedGroupoidC := bmu2Fib
  hom_locality := fun {T ι U u} hcov {x y} α β hloc =>
    (bmu2MorEquiv x y).symm.injective <|
      mu2Hom_eq_of_cover (fun i => (U i).left) (fun i => (u i).left) hcov.1 hcov.2
        fun i {W} p s => by
          have hi := congrArg (fun γ => ((bmu2MorEquiv (pullMu2 (u i).left x)
            (pullMu2 (u i).left y)).symm γ).app p s) (hloc i)
          rw [bmu2_pull_map_app, bmu2_pull_map_app] at hi
          exact hi
  hom_gluing := fun hcov x y α hcomp => bmu2_hom_gluing hcov x y α hcomp
  obj_descent := fun hcov D => bmu2_obj_descent hcov D
  fiberProduct_exists := fun T₁ T₂ x₁ x₂ => by
    obtain ⟨P, p₁, p₂, α, hfp, _, _⟩ := bmu2_fiberProduct_rep T₁ T₂ x₁ x₂
    exact ⟨P, p₁, p₂, α, hfp⟩
  isom_proper := fun T x y => by
    obtain ⟨I, π, α, hI, _, hFin, _⟩ := bmu2_isom_rep T x y
    have _ := hFin
    exact ⟨I, π, α, hI, inferInstance⟩
  etale_atlas := ⟨ptC, trivTorsor ptC.left,
    show LocallyOfFiniteType (𝟙 BaseScheme) from inferInstance,
    show QuasiCompact (𝟙 BaseScheme) from inferInstance,
    fun T x => by
      obtain ⟨P, p₁, p₂, α, hfp, _, hpt⟩ := bmu2_fiberProduct_rep T ptC x (trivTorsor ptC.left)
      obtain ⟨hEt, _, hSurj⟩ := hpt rfl
      exact ⟨P, p₁, p₂, α, hfp, hEt, hSurj⟩⟩

private noncomputable def gmMul {T : ComplexScheme} (g₁ g₂ : T ⟶ glScheme 1) : T ⟶ glScheme 1 :=
  (gmPtsEquiv T).symm (gmPtsEquiv T g₁ * gmPtsEquiv T g₂)

private noncomputable def gmOne {T : ComplexScheme} : T ⟶ glScheme 1 :=
  (gmPtsEquiv T).symm 1

private noncomputable def gmInv {T : ComplexScheme} (g : T ⟶ glScheme 1) : T ⟶ glScheme 1 :=
  (gmPtsEquiv T).symm (gmPtsEquiv T g)⁻¹

private lemma gmPtsEquiv_gmMul {T : ComplexScheme} (g₁ g₂ : T ⟶ glScheme 1) :
    gmPtsEquiv T (gmMul g₁ g₂) = gmPtsEquiv T g₁ * gmPtsEquiv T g₂ :=
  (gmPtsEquiv T).apply_symm_apply _

private lemma gmPtsEquiv_gmOne (T : ComplexScheme) :
    gmPtsEquiv T (@gmOne T) = 1 :=
  (gmPtsEquiv T).apply_symm_apply 1

/-- The connected 1-dimensional linear algebraic group `𝔾_m = GL_{1,ℂ}`. -/
private noncomputable abbrev gmGroup : LinearAlgebraicGroupC where
  carrier := glScheme 1
  mul := gmMul
  one := gmOne
  inv := gmInv
  mul_assoc := fun {T} g₁ g₂ g₃ => by
    apply (gmPtsEquiv T).injective; simp [gmMul, mul_assoc]
  one_mul := fun {T} g => by apply (gmPtsEquiv T).injective; simp [gmMul, gmOne]
  mul_one := fun {T} g => by apply (gmPtsEquiv T).injective; simp [gmMul, gmOne]
  inv_mul_cancel := fun {T} g => by apply (gmPtsEquiv T).injective; simp [gmMul, gmInv, gmOne]
  map_mul := fun {T₁ T₂} f g₁ g₂ => by
    apply (gmPtsEquiv T₁).injective
    simp [gmMul, gmPtsEquiv_comp, map_mul]
  map_one := fun {T₁ T₂} f => by
    apply (gmPtsEquiv T₁).injective
    simp [gmOne, gmPtsEquiv_comp]
  isLinear := ⟨1, 𝟙 (glScheme 1), show IsClosedImmersion (𝟙 (glScheme 1).left) from inferInstance,
    fun {T} g₁ g₂ => by
      ext i j; cases Fin.eq_zero i; cases Fin.eq_zero j
      simp only [Category.comp_id, Matrix.mul_apply, Fin.sum_univ_one,
        ← gmPtsEquiv_val, gmPtsEquiv_gmMul, Units.val_mul],
    fun T => by
      ext i j; cases Fin.eq_zero i; cases Fin.eq_zero j
      simp only [Category.comp_id, ← gmPtsEquiv_val, gmPtsEquiv_gmOne,
        Units.val_one, Matrix.one_apply_eq]⟩

/-- The Kummer `μ₂`-torsor of square roots of a global unit `u ∈ Γ(T, ⊤)ˣ` on a `ℂ`-scheme `T`. -/
private noncomputable def kummerTorsor (T : ComplexScheme) (u : Γ(T.left, ⊤)ˣ) :
    Mu2Torsor T.left where
  sec := fun {W} h => {s : Γ(W, ⊤) // s ^ 2 = h.appTop.hom u.val}
  res := fun k h s => ⟨k.appTop.hom s.1, by
    rw [← map_pow, s.2, Scheme.Hom.comp_appTop]; rfl⟩
  act := fun _ a s => ⟨a.1 * s.1, by rw [mul_pow, a.2, one_mul, s.2]⟩
  res_id := fun {W} h s => by
    have hgen : ∀ (q : W ⟶ T.left) (eq : q = h) (x : Γ(W, ⊤))
        (hx : x ^ 2 = q.appTop.hom u.val), x = s.1 →
        (⟨x, hx⟩ : {r : Γ(W, ⊤) // r ^ 2 = q.appTop.hom u.val}) ≍ s := by
      rintro _ rfl x hx hxs; exact heq_of_eq (Subtype.ext hxs)
    exact hgen (𝟙 W ≫ h) (Category.id_comp h) ((Scheme.Hom.appTop (𝟙 W)).hom s.1) _
      (by rw [Scheme.Hom.id_appTop]; rfl)
  res_comp := fun {W₁ W₂ W₃} k₁ k₂ h s => by
    have hgen : ∀ (q₁ q₂ : W₁ ⟶ T.left) (eq : q₁ = q₂) (x₁ x₂ : Γ(W₁, ⊤))
        (hx₁ : x₁ ^ 2 = q₁.appTop.hom u.val) (hx₂ : x₂ ^ 2 = q₂.appTop.hom u.val),
        x₁ = x₂ → (⟨x₁, hx₁⟩ : {r // r ^ 2 = q₁.appTop.hom u.val}) ≍
          (⟨x₂, hx₂⟩ : {r // r ^ 2 = q₂.appTop.hom u.val}) := by
      rintro q _ rfl x₁ x₂ hx₁ hx₂ hx; exact heq_of_eq (Subtype.ext hx)
    exact hgen _ _ (Category.assoc k₁ k₂ h).symm _ _ _ _
      (by change k₁.appTop.hom (k₂.appTop.hom s.1) = (k₁ ≫ k₂).appTop.hom s.1
          rw [Scheme.Hom.comp_appTop]; rfl)
  one_act := fun _ s => Subtype.ext (one_mul s.1)
  mul_act := fun _ a b s => Subtype.ext (mul_assoc a.1 b.1 s.1)
  res_act := fun k _ a s => Subtype.ext (map_mul k.appTop.hom a.1 s.1)
  free_trans := fun {W} h s₁ s₂ => by
    let ui : Γ(W, ⊤) := h.appTop.hom (↑u⁻¹ : Γ(T.left, ⊤))
    have huu : h.appTop.hom u.val * ui = 1 := by
      dsimp [ui]; rw [← map_mul, Units.mul_inv, map_one]
    have hinv : s₁.1 * (s₁.1 * ui) = 1 := by
      calc s₁.1 * (s₁.1 * ui) = s₁.1 ^ 2 * ui := by ring
        _ = h.appTop.hom u.val * ui := by rw [s₁.2]
        _ = 1 := huu
    let ζ : Mu2Sec W := ⟨s₂.1 * (s₁.1 * ui), by
      calc (s₂.1 * (s₁.1 * ui)) ^ 2 = s₂.1 ^ 2 * s₁.1 ^ 2 * ui ^ 2 := by ring
        _ = (h.appTop.hom u.val * ui) * (h.appTop.hom u.val * ui) := by
            rw [s₁.2, s₂.2]; ring
        _ = 1 := by rw [huu, one_mul]⟩
    refine ⟨ζ, Subtype.ext (by
        change s₂.1 * (s₁.1 * ui) * s₁.1 = s₂.1
        calc s₂.1 * (s₁.1 * ui) * s₁.1 = s₂.1 * (s₁.1 * (s₁.1 * ui)) := by ring
          _ = s₂.1 := by rw [hinv, mul_one]),
      fun ζ' hζ' => Subtype.ext (by
        have hv : ζ'.1 * s₁.1 = s₂.1 := congrArg Subtype.val hζ'
        change ζ'.1 = s₂.1 * (s₁.1 * ui)
        rw [← hv]
        calc ζ'.1 = ζ'.1 * (s₁.1 * (s₁.1 * ui)) := by rw [hinv, mul_one]
          _ = ζ'.1 * s₁.1 * (s₁.1 * ui) := by ring)⟩
  sheaf := fun {W} h {ι} V v hEt hSurj si hcomp => by
    have hval : ∀ {Z : Scheme.{0}} (q₁ q₂ : Z ⟶ T.left) (eq : q₁ = q₂)
        (a : {r : Γ(Z, ⊤) // r ^ 2 = q₁.appTop.hom u.val})
        (b : {r : Γ(Z, ⊤) // r ^ 2 = q₂.appTop.hom u.val}), a ≍ b → a.1 = b.1 := by
      rintro Z q _ rfl a b hab; cases hab; rfl
    obtain ⟨s₀, hs₀, huniq⟩ := globalSec_sheaf_of_etale V v hEt hSurj (fun i => (si i).1)
      fun i j Z a b e => hval _ _ (by rw [← Category.assoc, e, Category.assoc]) _ _
        (hcomp i j Z a b e)
    have hsq : s₀ ^ 2 = h.appTop.hom u.val :=
      (globalSec_sheaf_of_etale V v hEt hSurj (fun i => (v i ≫ h).appTop.hom u.val)
        (fun i j Z a b e => by
          rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            ← Category.assoc, e, Category.assoc])).unique
        (fun i => by rw [map_pow, hs₀ i, (si i).2])
        (fun i => by rw [Scheme.Hom.comp_appTop]; rfl)
    exact ⟨⟨s₀, hsq⟩, fun i => Subtype.ext (hs₀ i),
      fun s' hs' => Subtype.ext (huniq s'.1 fun i => congrArg Subtype.val (hs' i))⟩
  loc_nonempty := fun t => by
    obtain ⟨V, hV, ht, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.left.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top t)
    let Va : T.left.affineOpens := ⟨V, hV⟩
    have _ : IsAffine Va.1.toScheme := hV
    let R : Type := Γ(Va.1.toScheme, ⊤)
    have h2 : IsUnit (2 : R) := isUnit_two_of_toBase (Va.1.ι ≫ T.hom)
    let a : Rˣ := Units.map Va.1.ι.appTop.hom.toMonoidHom u
    have _ : Algebra.Etale R (KummerAlg a) := kummerAlg_etale h2 a
    let pK : Spec (CommRingCat.of (KummerAlg a)) ⟶ Spec (CommRingCat.of R) :=
      specHom (algebraMap R (KummerAlg a))
    have _ : Etale pK := spec_map_etale inferInstance
    let q : Spec (CommRingCat.of (KummerAlg a)) ⟶ T.left :=
      pK ≫ Va.1.toScheme.isoSpec.inv ≫ Va.1.ι
    have hqEt : Etale q := inferInstance
    let xR : PrimeSpectrum R := Va.1.toScheme.isoSpec.hom.base ⟨t, ht⟩
    obtain ⟨y, hy⟩ := kummerAlg_comap_surjective a xR
    have hqy : q.base y = t := by
      have hpKy : pK.base y = xR := hy
      change Va.1.ι.base (Va.1.toScheme.isoSpec.inv.base (pK.base y)) = t
      rw [hpKy]
      change Va.1.ι.base ((Va.1.toScheme.isoSpec.hom ≫ Va.1.toScheme.isoSpec.inv).base
        ⟨t, ht⟩) = t
      rw [Iso.hom_inv_id]; rfl
    let rt : Γ(Spec (CommRingCat.of (KummerAlg a)), ⊤) :=
      specToSec (AdjoinRoot.root (kummerPoly a))
    have hrt : rt ^ 2 = q.appTop.hom u.val := by
      dsimp [rt]
      rw [← map_pow, kummerAlg_root_sq, ← specHom_appTop_specToSec]
      change pK.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (Va.1.ι.appTop.hom u.val)) =
        pK.appTop.hom (Va.1.toScheme.isoSpec.inv.appTop.hom (Va.1.ι.appTop.hom u.val))
      congr 1
      have h1 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv =
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
            Va.1.toScheme.isoSpec.hom.appTop ≫ Va.1.toScheme.isoSpec.inv.appTop := by
        have hid : Va.1.toScheme.isoSpec.inv ≫ Va.1.toScheme.isoSpec.hom =
            𝟙 (Spec (CommRingCat.of R)) := Va.1.toScheme.isoSpec.inv_hom_id
        have hap : Va.1.toScheme.isoSpec.hom.appTop ≫ Va.1.toScheme.isoSpec.inv.appTop =
            𝟙 Γ(Spec (CommRingCat.of R), ⊤) := by
          rw [← Scheme.Hom.comp_appTop, hid, Scheme.Hom.id_appTop]
        rw [hap, Category.comp_id]
      change (Scheme.ΓSpecIso (CommRingCat.of R)).inv =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
          Va.1.toScheme.toSpecΓ.appTop ≫ Va.1.toScheme.isoSpec.inv.appTop at h1
      rw [Scheme.toSpecΓ_appTop Va.1.toScheme] at h1
      have h2 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
          (Scheme.ΓSpecIso Γ(Va.1.toScheme, ⊤)).hom = 𝟙 _ :=
        (Scheme.ΓSpecIso Γ(Va.1.toScheme, ⊤)).inv_hom_id
      rw [← Category.assoc, h2, Category.id_comp] at h1
      rw [h1.symm]
    exact ⟨Spec (CommRingCat.of (KummerAlg a)), q, y, hqEt, hqy, ⟨⟨rt, hrt⟩⟩⟩

private lemma kummerTorsor_sec_val_eq {T : ComplexScheme} {u : Γ(T.left, ⊤)ˣ} {W : Scheme.{0}}
    {h₁ h₂ : W ⟶ T.left} (e : h₁ = h₂) (s : (kummerTorsor T u).sec h₁) :
    (secCast (kummerTorsor T u) e s).1 = s.1 := by
  subst e; rfl

private lemma isomTorsor_res_unshrink {T W₁ W₂ : Scheme.{0}} (F G : Mu2Torsor T)
    (k : W₁ ⟶ W₂) (h : W₂ ⟶ T) (x : (isomTorsor F G).sec h)
    {Z : Scheme.{0}} (m : Z ⟶ W₁) (s : F.sec (m ≫ k ≫ h)) :
    ((isomTorsorEquiv F G (k ≫ h)).symm ((isomTorsor F G).res k h x)).app m s =
      secCast G (Category.assoc m k h).symm
        (((isomTorsorEquiv F G h).symm x).app (m ≫ k) (secCast F (Category.assoc m k h) s)) := by
  have h0 := isomTorsor_res_apply F G k h ((isomTorsorEquiv F G h).symm x) m s
  rwa [(isomTorsorEquiv F G h).apply_symm_apply] at h0

private lemma isomTorsor_act_unshrink {T W : Scheme.{0}} (F G : Mu2Torsor T)
    (h : W ⟶ T) (a : Mu2Sec W) (x : (isomTorsor F G).sec h) :
    (isomTorsorEquiv F G h).symm ((isomTorsor F G).act h a x) =
      mu2HomAct a ((isomTorsorEquiv F G h).symm x) := by
  have h0 := isomTorsor_act_apply F G h a ((isomTorsorEquiv F G h).symm x)
  rwa [(isomTorsorEquiv F G h).apply_symm_apply] at h0

private lemma kummer_pull_res_val {T : ComplexScheme} {u : Γ(T.left, ⊤)ˣ}
    {W₁ W₂ Z : Scheme.{0}} (r : W₁ ⟶ W₂) (l : W₂ ⟶ Z) (q : Z ⟶ T.left)
    (s : (kummerTorsor T u).sec (l ≫ q)) :
    ((pullMu2 q (kummerTorsor T u)).res r l s).1 = r.appTop.hom s.1 :=
  kummerTorsor_sec_val_eq (Category.assoc r l q).symm ((kummerTorsor T u).res r (l ≫ q) s)

private def kummerSecMk {T : ComplexScheme} {u : Γ(T.left, ⊤)ˣ} {W : Scheme.{0}}
    {h : W ⟶ T.left} (v : Γ(W, ⊤)) (hv : v ^ 2 = h.appTop.hom u.val) :
    (kummerTorsor T u).sec h := ⟨v, hv⟩

private lemma kummerSec_eq {T : ComplexScheme} {u : Γ(T.left, ⊤)ˣ} {W : Scheme.{0}}
    {h : W ⟶ T.left} {s₁ s₂ : (kummerTorsor T u).sec h} (hv : s₁.1 = s₂.1) : s₁ = s₂ :=
  Subtype.ext hv

/-- Generic base-change inner hom for `kummerActPullHom`. -/
private noncomputable def kummerPullInner {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂)
    (u₁ : Γ(T₁.left, ⊤)ˣ) (u₂ : Γ(T₂.left, ⊤)ˣ) (hu : u₁.val = f.left.appTop.hom u₂.val)
    (F : Mu2Torsor T₂.left) {W : Scheme.{0}} (h : W ⟶ T₁.left)
    (α : Mu2Hom (pullMu2 (h ≫ f.left) (kummerTorsor T₂ u₂)) (pullMu2 (h ≫ f.left) F)) :
    Mu2Hom (pullMu2 h (kummerTorsor T₁ u₁)) (pullMu2 h (pullMu2 f.left F)) where
  app := fun {Z} m s =>
    secCast F (Category.assoc m h f.left).symm
      (α.app m (kummerSecMk s.1 (by
        rw [s.2, hu, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]; rfl)))
  natural := fun {Z₁ Z₂} l m s => by
    let s' : (kummerTorsor T₂ u₂).sec (m ≫ h ≫ f.left) :=
      kummerSecMk s.1 (by rw [s.2, hu, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]; rfl)
    have hn := α.natural l m s'
    have harg : kummerSecMk ((pullMu2 h (kummerTorsor T₁ u₁)).res l m s).1
        (by rw [((pullMu2 h (kummerTorsor T₁ u₁)).res l m s).2, hu,
          Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]; rfl) =
        (pullMu2 (h ≫ f.left) (kummerTorsor T₂ u₂)).res l m s' :=
      kummerSec_eq ((kummer_pull_res_val l m h s).trans
        (kummer_pull_res_val l m (h ≫ f.left) s').symm)
    exact (congrArg (fun t => secCast F (Category.assoc (l ≫ m) h f.left).symm
        (α.app (l ≫ m) t)) harg).trans
      ((congrArg (secCast F (Category.assoc (l ≫ m) h f.left).symm) hn).trans
        (eq_of_heq <| (secCast_heq F _ _).trans <|
          (secCast_heq F (Category.assoc l m (h ≫ f.left)).symm _).trans <|
          (mu2_res_heq F rfl (Category.assoc m h f.left) (secCast_heq F _ _).symm).trans <|
          (secCast_heq F (Category.assoc l (m ≫ h) f.left).symm _).symm.trans
          (secCast_heq F (congrArg (· ≫ f.left) (Category.assoc l m h).symm) _).symm))
  equivar := fun m a s =>
    (congrArg (secCast F (Category.assoc m h f.left).symm)
      (α.equivar m a (kummerSecMk s.1 (by
        rw [s.2, hu, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]; rfl)))).trans
      (secCast_act F (Category.assoc m h f.left).symm a _)

/-- Generic inner hom `s₂ ↦ α(s₁ * s₂)` for `kummerActMulHom`. -/
private noncomputable def kummerMulInner {T : ComplexScheme}
    (u₁ u₂ u₁₂ : Γ(T.left, ⊤)ˣ) (hu : u₁₂.val = u₁.val * u₂.val)
    (F : Mu2Torsor T.left) {W Z : Scheme.{0}} (h : W ⟶ T.left) (m : Z ⟶ W)
    (α : Mu2Hom (pullMu2 h (kummerTorsor T u₁₂)) (pullMu2 h F))
    (s₁ : (kummerTorsor T u₁).sec (m ≫ h)) :
    Mu2Hom (pullMu2 (m ≫ h) (kummerTorsor T u₂)) (pullMu2 (m ≫ h) F) where
  app := fun l s₂ =>
    secCast F (Category.assoc l m h).symm
      (α.app (l ≫ m) (kummerSecMk (l.appTop.hom s₁.1 * s₂.1) (by
        rw [mul_pow, ← map_pow, s₁.2, s₂.2, hu, map_mul,
          Scheme.Hom.comp_appTop (l ≫ m) h, Scheme.Hom.comp_appTop l (m ≫ h),
          Scheme.Hom.comp_appTop l m, Scheme.Hom.comp_appTop m h]; rfl)))
  natural := fun r l s₂ => by
    let p₀ : (kummerTorsor T u₁₂).sec ((l ≫ m) ≫ h) :=
      kummerSecMk (l.appTop.hom s₁.1 * s₂.1) (by
        rw [mul_pow, ← map_pow, s₁.2, s₂.2, hu, map_mul,
          Scheme.Hom.comp_appTop (l ≫ m) h, Scheme.Hom.comp_appTop l (m ≫ h),
          Scheme.Hom.comp_appTop l m, Scheme.Hom.comp_appTop m h]; rfl)
    have hn := α.natural r (l ≫ m) p₀
    let s₂' := (pullMu2 (m ≫ h) (kummerTorsor T u₂)).res r l s₂
    have hs2sq : s₂'.1 ^ 2 = ((r ≫ l) ≫ m ≫ h).appTop.hom u₂.val := s₂'.2
    have harg : kummerSecMk ((r ≫ l).appTop.hom s₁.1 * s₂'.1) (by
        simp only [mul_pow, ← map_pow, s₁.2, hs2sq, hu, map_mul, ← Category.assoc,
          Scheme.Hom.comp_appTop]; rfl) =
        (pullMu2 h (kummerTorsor T u₁₂)).res r (l ≫ m) p₀ :=
      kummerSec_eq (by
        change (r ≫ l).appTop.hom s₁.1 * s₂'.1 =
          ((pullMu2 h (kummerTorsor T u₁₂)).res r (l ≫ m) p₀).1
        rw [kummer_pull_res_val r (l ≫ m) h p₀]
        have hs2 : s₂'.1 = r.appTop.hom s₂.1 := kummer_pull_res_val r l (m ≫ h) s₂
        rw [hs2]
        change (r ≫ l).appTop.hom s₁.1 * r.appTop.hom s₂.1 =
          r.appTop.hom (l.appTop.hom s₁.1 * s₂.1)
        rw [map_mul, Scheme.Hom.comp_appTop]; rfl)
    exact (congrArg (fun t => secCast F (Category.assoc (r ≫ l) m h).symm
        (α.app ((r ≫ l) ≫ m) t)) harg).trans
      ((congrArg (secCast F (Category.assoc (r ≫ l) m h).symm) hn).trans
        (eq_of_heq <| (secCast_heq F _ _).trans <|
          (secCast_heq F (Category.assoc r (l ≫ m) h).symm _).trans <|
          (mu2_res_heq F rfl (Category.assoc l m h) (secCast_heq F _ _).symm).trans
          (secCast_heq F (Category.assoc r l (m ≫ h)).symm _).symm))
  equivar := fun l a s₂ =>
    (congrArg (fun t => secCast F (Category.assoc l m h).symm (α.app (l ≫ m) t))
      (kummerSec_eq (mul_left_comm (l.appTop.hom s₁.1) a.1 s₂.1))).trans
      ((congrArg (secCast F (Category.assoc l m h).symm) (α.equivar (l ≫ m) a _)).trans
        (secCast_act F (Category.assoc l m h).symm a _))

/-- Generic outer hom `s₁ ↦ (s₂ ↦ α(s₁ * s₂))` for `kummerActMulHom`. -/
private noncomputable def kummerMulOuter {T : ComplexScheme}
    (u₁ u₂ u₁₂ : Γ(T.left, ⊤)ˣ) (hu : u₁₂.val = u₁.val * u₂.val)
    (F : Mu2Torsor T.left) {W : Scheme.{0}} (h : W ⟶ T.left)
    (α : Mu2Hom (pullMu2 h (kummerTorsor T u₁₂)) (pullMu2 h F)) :
    Mu2Hom (pullMu2 h (kummerTorsor T u₁)) (pullMu2 h (isomTorsor (kummerTorsor T u₂) F)) where
  app := fun m s₁ =>
    isomTorsorEquiv (kummerTorsor T u₂) F (m ≫ h) (kummerMulInner u₁ u₂ u₁₂ hu F h m α s₁)
  natural := fun {Z₁ Z₂} r m s₁ => by
    let K₂ := kummerTorsor T u₂
    apply (isomTorsorEquiv K₂ F ((r ≫ m) ≫ h)).symm.injective
    rw [(isomTorsorEquiv K₂ F ((r ≫ m) ≫ h)).symm_apply_apply]
    have hsc : ∀ (q₁ q₂ : Z₁ ⟶ T.left) (eq : q₁ = q₂) (y : (isomTorsor K₂ F).sec q₁)
        {Z : Scheme.{0}} (l : Z ⟶ Z₁) (t : K₂.sec (l ≫ q₂)),
        ((isomTorsorEquiv K₂ F q₂).symm (secCast (isomTorsor K₂ F) eq y)).app l t =
          secCast F (congrArg (l ≫ ·) eq)
            (((isomTorsorEquiv K₂ F q₁).symm y).app l (kummerSecMk t.1 (by rw [t.2, eq]))) := by
      rintro _ _ rfl y Z l t; rfl
    refine mu2Hom_ext fun l s₂ => ?_
    have hR1 := hsc (r ≫ m ≫ h) ((r ≫ m) ≫ h) (Category.assoc r m h).symm
      ((isomTorsor K₂ F).res r (m ≫ h)
        (isomTorsorEquiv K₂ F (m ≫ h) (kummerMulInner u₁ u₂ u₁₂ hu F h m α s₁))) l s₂
    have hs2p : s₂.1 ^ 2 = (l ≫ r ≫ m ≫ h).appTop.hom u₂.val :=
      s₂.2.trans (by simp only [Category.assoc])
    have hR2 := isomTorsor_res_apply K₂ F r (m ≫ h) (kummerMulInner u₁ u₂ u₁₂ hu F h m α s₁) l
      (kummerSecMk s₂.1 hs2p)
    refine Eq.trans ?_ (hR1.trans (congrArg (secCast F _) hR2)).symm
    dsimp only [kummerMulInner]
    have happ_h : ∀ {Q : Scheme.{0}} (q₁ q₂ : Q ⟶ W) (eq : q₁ = q₂)
        (t₁ : (kummerTorsor T u₁₂).sec (q₁ ≫ h)) (t₂ : (kummerTorsor T u₁₂).sec (q₂ ≫ h)),
        t₁.1 = t₂.1 → α.app q₁ t₁ ≍ α.app q₂ t₂ := by
      rintro Q _ _ rfl t₁ t₂ ht; cases kummerSec_eq ht; rfl
    exact eq_of_heq <| (secCast_heq F _ _).trans <|
      (happ_h (l ≫ r ≫ m) ((l ≫ r) ≫ m) (Category.assoc l r m).symm _ _ (by
        have h1 : ((pullMu2 h (kummerTorsor T u₁)).res r m s₁).1 = r.appTop.hom s₁.1 :=
          kummer_pull_res_val r m h s₁
        have h2 : (secCast K₂ (Category.assoc l r (m ≫ h)) (kummerSecMk s₂.1 hs2p)).1 = s₂.1 :=
          kummerTorsor_sec_val_eq (Category.assoc l r (m ≫ h)) (kummerSecMk s₂.1 hs2p)
        change l.appTop.hom ((pullMu2 h (kummerTorsor T u₁)).res r m s₁).1 * s₂.1 =
          (l ≫ r).appTop.hom s₁.1 *
            (secCast K₂ (Category.assoc l r (m ≫ h)) (kummerSecMk s₂.1 hs2p)).1
        rw [h1, h2, Scheme.Hom.comp_appTop l r]; rfl)).trans <|
      (secCast_heq F _ _).symm.trans <| (secCast_heq F _ _).symm.trans
      (secCast_heq F _ _).symm
  equivar := fun m a s₁ => by
    apply (isomTorsorEquiv (kummerTorsor T u₂) F (m ≫ h)).symm.injective
    rw [(isomTorsorEquiv (kummerTorsor T u₂) F (m ≫ h)).symm_apply_apply]
    refine Eq.trans ?_
      (isomTorsor_act_apply (kummerTorsor T u₂) F (m ≫ h) a
        (kummerMulInner u₁ u₂ u₁₂ hu F h m α s₁)).symm
    refine mu2Hom_ext fun l s₂ => ?_
    dsimp only [kummerMulInner, mu2HomAct]
    exact (congrArg (fun t => secCast F (Category.assoc l m h).symm (α.app (l ≫ m) t))
      (kummerSec_eq (by
        change l.appTop.hom (a.1 * s₁.1) * s₂.1 = l.appTop.hom a.1 * (l.appTop.hom s₁.1 * s₂.1)
        rw [map_mul, mul_assoc]))).trans
      ((congrArg (secCast F (Category.assoc l m h).symm) (α.equivar (l ≫ m) (mu2Map l a) _)).trans
        (secCast_act F (Category.assoc l m h).symm (mu2Map l a) _))

/-- The action functor `(kummerActFun g) F = Isom(kummerTorsor T (gmPtsEquiv T g)⁻¹, F)`. -/
private noncomputable abbrev kummerActObj {T : ComplexScheme} (g : T ⟶ glScheme 1)
    (F : Mu2Torsor T.left) : Mu2Torsor T.left :=
  isomTorsor (kummerTorsor T (gmPtsEquiv T g)⁻¹) F

private noncomputable def kummerActMapHom {T : ComplexScheme} (g : T ⟶ glScheme 1)
    {F G : Mu2Torsor T.left} (φ : Mu2Hom F G) :
    Mu2Hom (kummerActObj g F) (kummerActObj g G) :=
  let K := kummerTorsor T (gmPtsEquiv T g)⁻¹
  { app := fun h x =>
      isomTorsorEquiv K G h
        (mu2HomComp ((isomTorsorEquiv K F h).symm x) (pullMu2Hom h φ))
    natural := fun k h x => by
      apply (isomTorsorEquiv K G (k ≫ h)).symm.injective
      rw [(isomTorsorEquiv K G (k ≫ h)).symm_apply_apply]
      refine mu2Hom_ext fun m s => ?_
      have hR := isomTorsor_res_apply K G k h
        (mu2HomComp ((isomTorsorEquiv K F h).symm x) (pullMu2Hom h φ)) m s
      have hL := isomTorsor_res_unshrink K F k h x m s
      refine Eq.trans ?_ hR.symm
      dsimp only [mu2HomComp, pullMu2Hom]
      exact (congrArg (φ.app (m ≫ k ≫ h)) hL).trans
        (mu2Hom_secCast φ (Category.assoc m k h).symm _)
    equivar := fun h a x => by
      apply (isomTorsorEquiv K G h).symm.injective
      rw [(isomTorsorEquiv K G h).symm_apply_apply]
      have hR := isomTorsor_act_apply K G h a
        (mu2HomComp ((isomTorsorEquiv K F h).symm x) (pullMu2Hom h φ))
      have hL := isomTorsor_act_unshrink K F h a x
      refine (congrArg (fun γ => mu2HomComp γ (pullMu2Hom h φ)) hL).trans (Eq.trans ?_ hR.symm)
      exact mu2Hom_ext fun m s => φ.equivar (m ≫ h) (mu2Map m a) _ }

private noncomputable abbrev kummerActFun {T : ComplexScheme} (g : T ⟶ glScheme 1) :
    letI := bmu2Groupoid T
    Mu2Torsor T.left ⥤ Mu2Torsor T.left :=
  letI := bmu2Groupoid T
  { obj := kummerActObj g
    map := fun {F G} φ => bmu2MorEquiv _ _ (kummerActMapHom g ((bmu2MorEquiv F G).symm φ))
    map_id := fun F => bmu2_mor_ext _ _ fun h x => by
      rw [bmu2_id_unshrink, (bmu2MorEquiv _ _).symm_apply_apply, bmu2_id_unshrink]
      exact (isomTorsorEquiv _ F h).apply_symm_apply x
    map_comp := fun {F G H} φ₁ φ₂ => bmu2_mor_ext _ _ fun h x => by
      simp only [bmu2_comp_unshrink, Equiv.symm_apply_apply, kummerActMapHom, mu2HomComp]
      rfl }

private lemma kummer_eqToHom_act {T : ComplexScheme} {g₁ g₂ : T ⟶ glScheme 1} (e : g₁ = g₂)
    {F₁ F₂ : Mu2Torsor T.left} (hF : F₁ = F₂)
    (heq : kummerActObj g₁ F₁ = kummerActObj g₂ F₂) {W : Scheme.{0}} (h : W ⟶ T.left)
    (x : (kummerActObj g₁ F₁).sec h) {Z : Scheme.{0}} (m : Z ⟶ W)
    (s : (kummerTorsor T (gmPtsEquiv T g₂)⁻¹).sec (m ≫ h)) :
    ((isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T g₂)⁻¹) F₂ h).symm
      (((bmu2MorEquiv (kummerActObj g₁ F₁) (kummerActObj g₂ F₂)).symm
        (letI := bmu2Groupoid T; eqToHom heq)).app h x)).app m s =
      cast (by rw [hF]) (((isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T g₁)⁻¹) F₁ h).symm x).app m
        ⟨s.1, s.2.trans (by rw [e])⟩) := by
  subst e; subst hF
  change ((isomTorsorEquiv _ F₁ h).symm (((bmu2MorEquiv _ _).symm
    (bmu2MorEquiv _ _ (mu2HomId _))).app h x)).app m s = _
  rw [Equiv.symm_apply_apply]; rfl

/-- Base-change morphism `f* (g • F) → (f ≫ g) • (f* F)`. -/
private lemma kummer_eqToHom_same {T : ComplexScheme} {g₁ g₂ : T ⟶ glScheme 1} (e : g₁ = g₂)
    (F : Mu2Torsor T.left) (heq : kummerActObj g₁ F = kummerActObj g₂ F)
    {W : Scheme.{0}} (h : W ⟶ T.left) (x : (kummerActObj g₁ F).sec h)
    {Z : Scheme.{0}} (m : Z ⟶ W) (s : (kummerTorsor T (gmPtsEquiv T g₂)⁻¹).sec (m ≫ h)) :
    ((isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T g₂)⁻¹) F h).symm
      (((bmu2MorEquiv (kummerActObj g₁ F) (kummerActObj g₂ F)).symm
        (letI := bmu2Groupoid T; eqToHom heq)).app h x)).app m s =
      ((isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T g₁)⁻¹) F h).symm x).app m
        ⟨s.1, s.2.trans (by rw [e])⟩ :=
  kummer_eqToHom_act e rfl heq h x m s

private noncomputable def kummerActPullHom {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂)
    (g : T₂ ⟶ glScheme 1) (F : Mu2Torsor T₂.left) :
    Mu2Hom (pullMu2 f.left (kummerActObj g F)) (kummerActObj (f ≫ g) (pullMu2 f.left F)) :=
  let u₂ : Γ(T₂.left, ⊤)ˣ := (gmPtsEquiv T₂ g)⁻¹
  let u₁ : Γ(T₁.left, ⊤)ˣ := (gmPtsEquiv T₁ (f ≫ g))⁻¹
  have hu : u₁.val = f.left.appTop.hom u₂.val := by
    dsimp only [u₁, u₂]; rw [gmPtsEquiv_comp, ← map_inv]; rfl
  let K₂ := kummerTorsor T₂ u₂
  let K₁ := kummerTorsor T₁ u₁
  { app := fun h x => isomTorsorEquiv K₁ (pullMu2 f.left F) h
      (kummerPullInner f u₁ u₂ hu F h ((isomTorsorEquiv K₂ F (h ≫ f.left)).symm x))
    natural := fun {W₁ W₂} k h x => by
      apply (isomTorsorEquiv K₁ (pullMu2 f.left F) (k ≫ h)).symm.injective
      rw [(isomTorsorEquiv K₁ (pullMu2 f.left F) (k ≫ h)).symm_apply_apply]
      refine mu2Hom_ext fun m s => ?_
      have hR := isomTorsor_res_apply K₁ (pullMu2 f.left F) k h
        (kummerPullInner f u₁ u₂ hu F h ((isomTorsorEquiv K₂ F (h ≫ f.left)).symm x)) m s
      have hsc : ∀ (q₁ q₂ : W₁ ⟶ T₂.left) (eq : q₁ = q₂) (y : (isomTorsor K₂ F).sec q₁)
          (t : K₂.sec (m ≫ q₂)),
          ((isomTorsorEquiv K₂ F q₂).symm (secCast (isomTorsor K₂ F) eq y)).app m t =
            secCast F (congrArg (m ≫ ·) eq)
              (((isomTorsorEquiv K₂ F q₁).symm y).app m
                (kummerSecMk t.1 (by rw [t.2, eq]))) := by
        rintro _ _ rfl y t; rfl
      refine Eq.trans ?_ hR.symm
      dsimp only [kummerPullInner]
      let t₀ : K₂.sec (m ≫ (k ≫ h) ≫ f.left) := kummerSecMk s.1 (by
        rw [s.2, hu, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]; rfl)
      have ht₀ : s.1 ^ 2 = (m ≫ k ≫ h ≫ f.left).appTop.hom u₂.val := by
        rw [s.2, hu, ← Category.assoc k h f.left, Scheme.Hom.comp_appTop,
          Scheme.Hom.comp_appTop]; rfl
      have hL1 := hsc (k ≫ h ≫ f.left) ((k ≫ h) ≫ f.left) (Category.assoc k h f.left).symm
        ((isomTorsor K₂ F).res k (h ≫ f.left) x) t₀
      have hL2 := isomTorsor_res_unshrink K₂ F k (h ≫ f.left) x m (kummerSecMk s.1 ht₀)
      refine (congrArg (secCast F (Category.assoc m (k ≫ h) f.left).symm)
        (hL1.trans (congrArg (secCast F _) hL2))).trans ?_
      have hsub : secCast K₂ (Category.assoc m k (h ≫ f.left)) (kummerSecMk s.1 ht₀) =
          kummerSecMk (secCast K₁ (Category.assoc m k h) s).1 (by
            rw [(secCast K₁ (Category.assoc m k h) s).2, hu]
            change ((m ≫ k) ≫ h).appTop.hom (f.left.appTop.hom u₂.val) =
              ((m ≫ k) ≫ h ≫ f.left).appTop.hom u₂.val
            rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
              Scheme.Hom.comp_appTop]; rfl) :=
        kummerSec_eq ((kummerTorsor_sec_val_eq (Category.assoc m k (h ≫ f.left))
          (kummerSecMk s.1 ht₀)).trans
          (kummerTorsor_sec_val_eq (Category.assoc m k h) s).symm)
      exact eq_of_heq <| (secCast_heq F _ _).trans <| (secCast_heq F _ _).trans <|
        (secCast_heq F _ _).trans <|
        (heq_of_eq (congrArg
          (((isomTorsorEquiv K₂ F (h ≫ f.left)).symm x).app (m ≫ k)) hsub)).trans <|
        (secCast_heq F (Category.assoc (m ≫ k) h f.left).symm _).symm.trans
        (secCast_heq F (congrArg (· ≫ f.left) (Category.assoc m k h).symm) _).symm
    equivar := fun h a x => by
      apply (isomTorsorEquiv K₁ (pullMu2 f.left F) h).symm.injective
      rw [(isomTorsorEquiv K₁ (pullMu2 f.left F) h).symm_apply_apply]
      have hR := isomTorsor_act_apply K₁ (pullMu2 f.left F) h a
        (kummerPullInner f u₁ u₂ hu F h ((isomTorsorEquiv K₂ F (h ≫ f.left)).symm x))
      have hL := isomTorsor_act_unshrink K₂ F (h ≫ f.left) a x
      refine (congrArg (kummerPullInner f u₁ u₂ hu F h) hL).trans (Eq.trans ?_ hR.symm)
      exact mu2Hom_ext fun m s => secCast_act F (Category.assoc m h f.left).symm _ _ }

/-- Identity-action morphism `(1 • F) → F`, evaluating at the canonical square root `1` of `1`. -/
private noncomputable def kummerActOneHom (T : ComplexScheme) (F : Mu2Torsor T.left) :
    Mu2Hom (kummerActObj (gmGroup.one (T := T)) F) F :=
  let g1 : T ⟶ glScheme 1 := gmGroup.one (T := T)
  let K := kummerTorsor T (gmPtsEquiv T g1)⁻¹
  have h1 : ∀ {W : Scheme.{0}} (h : W ⟶ T.left),
      (1 : Γ(W, ⊤)) ^ 2 = h.appTop.hom ((gmPtsEquiv T g1)⁻¹ : Γ(T.left, ⊤)ˣ).val := fun h => by
    dsimp only [g1, gmGroup]
    rw [gmPtsEquiv_gmOne, inv_one, one_pow, Units.val_one, map_one]
  { app := fun {W} h x =>
      secCast F (Category.id_comp h)
        (((isomTorsorEquiv K F h).symm x).app (𝟙 W) (kummerSecMk 1 (h1 (𝟙 W ≫ h))))
    natural := fun {W₁ W₂} k h x => by
      let α := (isomTorsorEquiv K F h).symm x
      have hL := isomTorsor_res_unshrink K F k h x (𝟙 W₁) (kummerSecMk 1 (h1 (𝟙 W₁ ≫ k ≫ h)))
      have hn := α.natural k (𝟙 W₂) (kummerSecMk 1 (h1 (𝟙 W₂ ≫ h)))
      have harg : (pullMu2 h K).res k (𝟙 W₂) (kummerSecMk 1 (h1 (𝟙 W₂ ≫ h))) =
          kummerSecMk 1 (h1 ((k ≫ 𝟙 W₂) ≫ h)) :=
        kummerSec_eq ((kummer_pull_res_val k (𝟙 W₂) h _).trans (map_one k.appTop.hom))
      rw [harg] at hn
      have happ_h : ∀ (q₁ q₂ : W₁ ⟶ W₂) (eq : q₁ = q₂)
          (s₁ : K.sec (q₁ ≫ h)) (s₂ : K.sec (q₂ ≫ h)), s₁.1 = s₂.1 →
          α.app q₁ s₁ ≍ α.app q₂ s₂ := by
        rintro _ _ rfl s₁ s₂ hs; cases kummerSec_eq hs; rfl
      refine (congrArg (secCast F (Category.id_comp (k ≫ h))) hL).trans ?_
      exact eq_of_heq <| (secCast_heq F _ _).trans <| (secCast_heq F _ _).trans <|
        (happ_h (𝟙 W₁ ≫ k) (k ≫ 𝟙 W₂) ((Category.id_comp k).trans (Category.comp_id k).symm)
          _ _ (kummerTorsor_sec_val_eq _ _)).trans <|
        (heq_of_eq hn).trans <| (secCast_heq F (Category.assoc k (𝟙 W₂) h).symm _).trans
        (mu2_res_heq F rfl (Category.id_comp h).symm (secCast_heq F _ _).symm)
    equivar := fun {W} h a x => by
      have hL := isomTorsor_act_unshrink K F h a x
      refine (congrArg (fun γ => secCast F (Category.id_comp h)
        (γ.app (𝟙 W) (kummerSecMk 1 (h1 (𝟙 W ≫ h))))) hL).trans ?_
      dsimp only [mu2HomAct]
      exact (congrArg (fun a' => secCast F (Category.id_comp h) (F.act (𝟙 W ≫ h) a' _))
        (mu2Map_id a)).trans (secCast_act F (Category.id_comp h) a _) }

/-- Multiplicativity morphism `((g₁ * g₂) • F) → g₁ • (g₂ • F)`, sending `γ` to
`s₁ ↦ (s₂ ↦ γ(s₁ * s₂))`. -/
private noncomputable def kummerActMulHom {T : ComplexScheme} (g₁ g₂ : T ⟶ glScheme 1)
    (F : Mu2Torsor T.left) :
    Mu2Hom (kummerActObj (gmGroup.mul g₁ g₂) F) (kummerActObj g₁ (kummerActObj g₂ F)) :=
  let u₁ : Γ(T.left, ⊤)ˣ := (gmPtsEquiv T g₁)⁻¹
  let u₂ : Γ(T.left, ⊤)ˣ := (gmPtsEquiv T g₂)⁻¹
  let u₁₂ : Γ(T.left, ⊤)ˣ := (gmPtsEquiv T (gmGroup.mul g₁ g₂))⁻¹
  have hu : u₁₂.val = u₁.val * u₂.val := by
    dsimp only [u₁, u₂, u₁₂, gmGroup]
    rw [gmPtsEquiv_gmMul, mul_inv, Units.val_mul]
  let K₁ := kummerTorsor T u₁
  let K₂ := kummerTorsor T u₂
  let K₁₂ := kummerTorsor T u₁₂
  { app := fun h x => isomTorsorEquiv K₁ (isomTorsor K₂ F) h
      (kummerMulOuter u₁ u₂ u₁₂ hu F h ((isomTorsorEquiv K₁₂ F h).symm x))
    natural := fun {W₁ W₂} k h x => by
      apply (isomTorsorEquiv K₁ (isomTorsor K₂ F) (k ≫ h)).symm.injective
      rw [(isomTorsorEquiv K₁ (isomTorsor K₂ F) (k ≫ h)).symm_apply_apply]
      refine mu2Hom_ext fun m s₁ => ?_
      have hR := isomTorsor_res_apply K₁ (isomTorsor K₂ F) k h
        (kummerMulOuter u₁ u₂ u₁₂ hu F h ((isomTorsorEquiv K₁₂ F h).symm x)) m s₁
      refine Eq.trans ?_ hR.symm
      apply (isomTorsorEquiv K₂ F (m ≫ k ≫ h)).symm.injective
      have hsc : ∀ {Q : Scheme.{0}} (q₁ q₂ : Q ⟶ T.left) (eq : q₁ = q₂)
          (y : (isomTorsor K₂ F).sec q₁) {Z : Scheme.{0}} (l : Z ⟶ Q) (t : K₂.sec (l ≫ q₂)),
          ((isomTorsorEquiv K₂ F q₂).symm (secCast (isomTorsor K₂ F) eq y)).app l t =
            secCast F (congrArg (l ≫ ·) eq)
              (((isomTorsorEquiv K₂ F q₁).symm y).app l (kummerSecMk t.1 (by rw [t.2, eq]))) := by
        rintro Q _ _ rfl y Z l t; rfl
      refine mu2Hom_ext fun l s₂ => ?_
      dsimp only [kummerMulOuter]
      have hLHS : ((isomTorsorEquiv K₂ F (m ≫ k ≫ h)).symm
          (isomTorsorEquiv K₂ F (m ≫ k ≫ h)
            (kummerMulInner u₁ u₂ u₁₂ hu F (k ≫ h) m
              ((isomTorsorEquiv K₁₂ F (k ≫ h)).symm ((isomTorsor K₁₂ F).res k h x)) s₁))).app
            l s₂ =
          (kummerMulInner u₁ u₂ u₁₂ hu F (k ≫ h) m
            ((isomTorsorEquiv K₁₂ F (k ≫ h)).symm ((isomTorsor K₁₂ F).res k h x)) s₁).app l s₂ :=
        congrArg (fun γ => γ.app l s₂) ((isomTorsorEquiv K₂ F (m ≫ k ≫ h)).symm_apply_apply _)
      let inn := kummerMulInner u₁ u₂ u₁₂ hu F h (m ≫ k)
        ((isomTorsorEquiv K₁₂ F h).symm x) (secCast K₁ (Category.assoc m k h) s₁)
      have hs2q : s₂.1 ^ 2 = (l ≫ (m ≫ k) ≫ h).appTop.hom u₂.val :=
        s₂.2.trans (by simp only [Category.assoc])
      have hRHS : ((isomTorsorEquiv K₂ F (m ≫ k ≫ h)).symm
          (secCast (isomTorsor K₂ F) (Category.assoc m k h).symm
            (isomTorsorEquiv K₂ F ((m ≫ k) ≫ h) inn))).app l s₂ =
          secCast F (congrArg (l ≫ ·) (Category.assoc m k h).symm)
            (inn.app l (kummerSecMk s₂.1 hs2q)) :=
        (hsc ((m ≫ k) ≫ h) (m ≫ k ≫ h) (Category.assoc m k h).symm
          (isomTorsorEquiv K₂ F ((m ≫ k) ≫ h) inn) l s₂).trans
          (congrArg (secCast F (congrArg (l ≫ ·) (Category.assoc m k h).symm))
            (congrArg (fun γ => γ.app l (kummerSecMk s₂.1 hs2q))
              ((isomTorsorEquiv K₂ F ((m ≫ k) ≫ h)).symm_apply_apply inn)))
      refine hLHS.trans (Eq.trans ?_ hRHS.symm)
      dsimp only [kummerMulInner]
      let α := (isomTorsorEquiv K₁₂ F h).symm x
      let t₀ : K₁₂.sec ((l ≫ m) ≫ k ≫ h) := kummerSecMk (l.appTop.hom s₁.1 * s₂.1) (by
        rw [mul_pow, ← map_pow, s₁.2, s₂.2, hu, map_mul,
          Scheme.Hom.comp_appTop (l ≫ m) (k ≫ h), Scheme.Hom.comp_appTop l (m ≫ k ≫ h),
          Scheme.Hom.comp_appTop l m, Scheme.Hom.comp_appTop m (k ≫ h)]; rfl)
      have hL := isomTorsor_res_unshrink K₁₂ F k h x (l ≫ m) t₀
      refine (congrArg (secCast F (Category.assoc l m (k ≫ h)).symm) hL).trans ?_
      have happ_h : ∀ {Q : Scheme.{0}} (q₁ q₂ : Q ⟶ W₂) (eq : q₁ = q₂)
          (t₁ : K₁₂.sec (q₁ ≫ h)) (t₂ : K₁₂.sec (q₂ ≫ h)), t₁.1 = t₂.1 →
          α.app q₁ t₁ ≍ α.app q₂ t₂ := by
        rintro Q _ _ rfl t₁ t₂ ht; cases kummerSec_eq ht; rfl
      exact eq_of_heq <| (secCast_heq F _ _).trans <| (secCast_heq F _ _).trans <|
        (happ_h ((l ≫ m) ≫ k) (l ≫ m ≫ k) (Category.assoc l m k) _ _ (by
          have ha1 := kummerTorsor_sec_val_eq (Category.assoc (l ≫ m) k h) t₀
          have ha2 := kummerTorsor_sec_val_eq (Category.assoc m k h) s₁
          exact ha1.trans (congrArg (fun v => l.appTop.hom v * s₂.1) ha2.symm))).trans <|
        (secCast_heq F (Category.assoc l (m ≫ k) h).symm _).symm.trans
        (secCast_heq F (congrArg (l ≫ ·) (Category.assoc m k h).symm) _).symm
    equivar := fun h a x => by
      apply (isomTorsorEquiv K₁ (isomTorsor K₂ F) h).symm.injective
      rw [(isomTorsorEquiv K₁ (isomTorsor K₂ F) h).symm_apply_apply]
      have hR := isomTorsor_act_apply K₁ (isomTorsor K₂ F) h a
        (kummerMulOuter u₁ u₂ u₁₂ hu F h ((isomTorsorEquiv K₁₂ F h).symm x))
      refine Eq.trans ?_ hR.symm
      refine mu2Hom_ext fun m s₁ => ?_
      apply (isomTorsorEquiv K₂ F (m ≫ h)).symm.injective
      dsimp only [kummerMulOuter, mu2HomAct]
      rw [(isomTorsorEquiv K₂ F (m ≫ h)).symm_apply_apply]
      have hR2 := isomTorsor_act_apply K₂ F (m ≫ h) (mu2Map m a)
        (kummerMulInner u₁ u₂ u₁₂ hu F h m ((isomTorsorEquiv K₁₂ F h).symm x) s₁)
      refine Eq.trans ?_ hR2.symm
      refine mu2Hom_ext fun l s₂ => ?_
      dsimp only [kummerMulInner, mu2HomAct]
      have hL := isomTorsor_act_unshrink K₁₂ F h a x
      let t₀ : K₁₂.sec ((l ≫ m) ≫ h) := kummerSecMk (l.appTop.hom s₁.1 * s₂.1) (by
        rw [mul_pow, ← map_pow, s₁.2, s₂.2, hu, map_mul,
          Scheme.Hom.comp_appTop (l ≫ m) h, Scheme.Hom.comp_appTop l (m ≫ h),
          Scheme.Hom.comp_appTop l m, Scheme.Hom.comp_appTop m h]; rfl)
      refine (congrArg (fun γ => secCast F (Category.assoc l m h).symm
        (γ.app (l ≫ m) t₀)) hL).trans ?_
      dsimp only [mu2HomAct]
      exact (secCast_act F (Category.assoc l m h).symm (mu2Map (l ≫ m) a) _).trans
        (congrArg (fun a' => F.act (l ≫ m ≫ h) a' _) (mu2Map_comp l m a)) }

/-- Helper naturality for `kummerActPullHom` (kept standalone for instant checking). -/
private lemma kummerActPullHom_nat {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂) (g : T₂ ⟶ glScheme 1)
    {F G : Mu2Torsor T₂.left} (φ : Mu2Hom F G) :
    mu2HomComp (pullMu2Hom f.left (kummerActMapHom g φ)) (kummerActPullHom f g G) =
      mu2HomComp (kummerActPullHom f g F) (kummerActMapHom (f ≫ g) (pullMu2Hom f.left φ)) :=
  mu2Hom_ext fun h x => (isomTorsorEquiv _ (pullMu2 f.left G) h).symm.injective <|
    mu2Hom_ext fun m s => by
      dsimp only [mu2HomComp, pullMu2Hom, kummerActPullHom, kummerPullInner, kummerActMapHom]
      simp only [Equiv.symm_apply_apply]
      exact (mu2Hom_secCast φ (Category.assoc m h f.left).symm _).symm

/-- Helper naturality for `kummerActMulHom` (kept standalone for instant checking). -/
private lemma kummerActMulHom_nat {T : ComplexScheme} (g₁ g₂ : T ⟶ glScheme 1)
    {F G : Mu2Torsor T.left} (φ : Mu2Hom F G) :
    mu2HomComp (kummerActMapHom (gmGroup.mul g₁ g₂) φ) (kummerActMulHom g₁ g₂ G) =
      mu2HomComp (kummerActMulHom g₁ g₂ F) (kummerActMapHom g₁ (kummerActMapHom g₂ φ)) :=
  mu2Hom_ext fun h x => (isomTorsorEquiv _ _ h).symm.injective <|
    mu2Hom_ext fun m s₁ => (isomTorsorEquiv _ G (m ≫ h)).symm.injective <|
      mu2Hom_ext fun l s₂ => by
        dsimp only [mu2HomComp, pullMu2Hom, kummerActMulHom, kummerMulOuter, kummerMulInner,
          kummerActMapHom]
        simp only [Equiv.symm_apply_apply]
        exact (mu2Hom_secCast φ (Category.assoc l m h).symm _).symm

private lemma kummerActOneHom_nat (T : ComplexScheme) {F G : Mu2Torsor T.left} (φ : Mu2Hom F G) :
    mu2HomComp (kummerActMapHom (@gmOne T) φ) (kummerActOneHom T G) =
      mu2HomComp (kummerActOneHom T F) φ :=
  mu2Hom_ext fun h x => by
    dsimp only [mu2HomComp, kummerActOneHom, kummerActMapHom, pullMu2Hom]
    rw [(isomTorsorEquiv _ G h).symm_apply_apply]
    exact (mu2Hom_secCast φ (Category.id_comp h) _).symm

private noncomputable def kummerActPullIso {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂)
    (g : T₂ ⟶ glScheme 1) :
    letI := bmu2Groupoid T₁; letI := bmu2Groupoid T₂
    kummerActFun g ⋙ bmu2Pull f ≅ bmu2Pull f ⋙ kummerActFun (f ≫ g) :=
  letI := bmu2Groupoid T₁; letI := bmu2Groupoid T₂
  NatIso.ofComponents (fun F => bmu2IsoOfHom (kummerActPullHom f g F))
    fun {F G} φ => (bmu2MorEquiv _ _).symm.injective <| by
      rw [bmu2_comp_unshrink, bmu2_comp_unshrink]
      have h1 : (bmu2MorEquiv _ _).symm ((bmu2Pull f).map ((kummerActFun g).map φ)) =
          pullMu2Hom f.left (kummerActMapHom g ((bmu2MorEquiv F G).symm φ)) :=
        ((bmu2MorEquiv _ _).symm_apply_apply _).trans
          (congrArg (pullMu2Hom f.left)
            ((bmu2MorEquiv (kummerActObj g F) (kummerActObj g G)).symm_apply_apply _))
      have h2 : (bmu2MorEquiv _ _).symm (bmu2IsoOfHom (kummerActPullHom f g G)).hom =
          kummerActPullHom f g G :=
        (bmu2MorEquiv (pullMu2 f.left (kummerActObj g G))
          (kummerActObj (f ≫ g) (pullMu2 f.left G))).symm_apply_apply _
      have h3 : (bmu2MorEquiv _ _).symm (bmu2IsoOfHom (kummerActPullHom f g F)).hom =
          kummerActPullHom f g F :=
        (bmu2MorEquiv (pullMu2 f.left (kummerActObj g F))
          (kummerActObj (f ≫ g) (pullMu2 f.left F))).symm_apply_apply _
      have h4 : (bmu2MorEquiv _ _).symm ((kummerActFun (f ≫ g)).map ((bmu2Pull f).map φ)) =
          kummerActMapHom (f ≫ g) (pullMu2Hom f.left ((bmu2MorEquiv F G).symm φ)) :=
        ((bmu2MorEquiv (kummerActObj (f ≫ g) (pullMu2 f.left F))
            (kummerActObj (f ≫ g) (pullMu2 f.left G))).symm_apply_apply _).trans
          (congrArg (kummerActMapHom (f ≫ g))
            ((bmu2MorEquiv (pullMu2 f.left F) (pullMu2 f.left G)).symm_apply_apply _))
      exact (congrArg₂ mu2HomComp h1 h2).trans
        ((kummerActPullHom_nat f g ((bmu2MorEquiv F G).symm φ)).trans
          (congrArg₂ mu2HomComp h3 h4).symm)

private noncomputable def kummerActOneIso (T : ComplexScheme) :
    letI := bmu2Groupoid T
    kummerActFun (@gmOne T) ≅ 𝟭 (Mu2Torsor T.left) :=
  letI := bmu2Groupoid T
  NatIso.ofComponents (fun F => bmu2IsoOfHom (kummerActOneHom T F))
    fun {F G} φ => (bmu2MorEquiv _ _).symm.injective <| by
      rw [bmu2_comp_unshrink, bmu2_comp_unshrink]
      have h1 : (bmu2MorEquiv _ _).symm ((kummerActFun (@gmOne T)).map φ) =
          kummerActMapHom (@gmOne T) ((bmu2MorEquiv F G).symm φ) :=
        (bmu2MorEquiv (kummerActObj (@gmOne T) F)
          (kummerActObj (@gmOne T) G)).symm_apply_apply _
      have h2 : (bmu2MorEquiv _ _).symm (bmu2IsoOfHom (kummerActOneHom T G)).hom =
          kummerActOneHom T G :=
        (bmu2MorEquiv (kummerActObj (@gmOne T) G) G).symm_apply_apply _
      have h3 : (bmu2MorEquiv _ _).symm (bmu2IsoOfHom (kummerActOneHom T F)).hom =
          kummerActOneHom T F :=
        (bmu2MorEquiv (kummerActObj (@gmOne T) F) F).symm_apply_apply _
      exact (congrArg₂ mu2HomComp h1 h2).trans
        ((kummerActOneHom_nat T ((bmu2MorEquiv F G).symm φ)).trans
          (congrArg₂ mu2HomComp h3 rfl).symm)

private noncomputable def kummerActMulIso {T : ComplexScheme} (g₁ g₂ : T ⟶ glScheme 1) :
    letI := bmu2Groupoid T
    kummerActFun (gmMul g₁ g₂) ≅ kummerActFun g₂ ⋙ kummerActFun g₁ :=
  letI := bmu2Groupoid T
  NatIso.ofComponents (fun F => bmu2IsoOfHom (kummerActMulHom g₁ g₂ F))
    fun {F G} φ => (bmu2MorEquiv _ _).symm.injective <| by
      rw [bmu2_comp_unshrink, bmu2_comp_unshrink]
      have h1 : (bmu2MorEquiv _ _).symm ((kummerActFun (gmMul g₁ g₂)).map φ) =
          kummerActMapHom (gmMul g₁ g₂) ((bmu2MorEquiv F G).symm φ) :=
        (bmu2MorEquiv (kummerActObj (gmMul g₁ g₂) F)
          (kummerActObj (gmMul g₁ g₂) G)).symm_apply_apply _
      have h2 : (bmu2MorEquiv _ _).symm (bmu2IsoOfHom (kummerActMulHom g₁ g₂ G)).hom =
          kummerActMulHom g₁ g₂ G :=
        (bmu2MorEquiv (kummerActObj (gmMul g₁ g₂) G)
          (kummerActObj g₁ (kummerActObj g₂ G))).symm_apply_apply _
      have h3 : (bmu2MorEquiv _ _).symm (bmu2IsoOfHom (kummerActMulHom g₁ g₂ F)).hom =
          kummerActMulHom g₁ g₂ F :=
        (bmu2MorEquiv (kummerActObj (gmMul g₁ g₂) F)
          (kummerActObj g₁ (kummerActObj g₂ F))).symm_apply_apply _
      have h4 : (bmu2MorEquiv _ _).symm ((kummerActFun g₁).map ((kummerActFun g₂).map φ)) =
          kummerActMapHom g₁ (kummerActMapHom g₂ ((bmu2MorEquiv F G).symm φ)) :=
        ((bmu2MorEquiv (kummerActObj g₁ (kummerActObj g₂ F))
            (kummerActObj g₁ (kummerActObj g₂ G))).symm_apply_apply _).trans
          (congrArg (kummerActMapHom g₁)
            ((bmu2MorEquiv (kummerActObj g₂ F) (kummerActObj g₂ G)).symm_apply_apply _))
      exact (congrArg₂ mu2HomComp h1 h2).trans
        ((kummerActMulHom_nat g₁ g₂ ((bmu2MorEquiv F G).symm φ)).trans
          (congrArg₂ mu2HomComp h3 h4).symm)

private lemma kummerActPullIso_app {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂)
    (g : T₂ ⟶ glScheme 1) (F : Mu2Torsor T₂.left) :
    (bmu2MorEquiv (pullMu2 f.left (kummerActObj g F))
      (kummerActObj (f ≫ g) (pullMu2 f.left F))).symm
      (letI := bmu2Groupoid T₁; letI := bmu2Groupoid T₂
       (kummerActPullIso f g).hom.app F) = kummerActPullHom f g F :=
  (bmu2MorEquiv _ _).symm_apply_apply _

private lemma kummerActOneIso_app (T : ComplexScheme) (F : Mu2Torsor T.left) :
    (bmu2MorEquiv (kummerActObj (@gmOne T) F) F).symm
      (letI := bmu2Groupoid T; (kummerActOneIso T).hom.app F) = kummerActOneHom T F :=
  (bmu2MorEquiv _ _).symm_apply_apply _

private lemma kummerActMulIso_app {T : ComplexScheme} (g₁ g₂ : T ⟶ glScheme 1)
    (F : Mu2Torsor T.left) :
    (bmu2MorEquiv (kummerActObj (gmMul g₁ g₂) F)
      (kummerActObj g₁ (kummerActObj g₂ F))).symm
      (letI := bmu2Groupoid T; (kummerActMulIso g₁ g₂).hom.app F) = kummerActMulHom g₁ g₂ F :=
  (bmu2MorEquiv _ _).symm_apply_apply _

private lemma kummerActFun_map_eq {T : ComplexScheme} (g : T ⟶ glScheme 1)
    {F G : Mu2Torsor T.left} (φ : @Quiver.Hom _ (bmu2Groupoid T).toQuiver F G) :
    (bmu2MorEquiv (kummerActObj g F) (kummerActObj g G)).symm
      (letI := bmu2Groupoid T; (kummerActFun g).map φ) =
      kummerActMapHom g ((bmu2MorEquiv F G).symm φ) :=
  (bmu2MorEquiv _ _).symm_apply_apply _

private lemma bmu2Pull_map_eq {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂)
    {F G : Mu2Torsor T₂.left} (φ : @Quiver.Hom _ (bmu2Groupoid T₂).toQuiver F G) :
    (bmu2MorEquiv (pullMu2 f.left F) (pullMu2 f.left G)).symm
      (letI := bmu2Groupoid T₁; letI := bmu2Groupoid T₂; (bmu2Pull f).map φ) =
      pullMu2Hom f.left ((bmu2MorEquiv F G).symm φ) :=
  (bmu2MorEquiv _ _).symm_apply_apply _

private lemma bmu2PullId_app {T : ComplexScheme} (F : Mu2Torsor T.left) :
    (bmu2MorEquiv (pullMu2 (CommaMorphism.left (𝟙 T)) F) F).symm
      (letI := bmu2Groupoid T; (bmu2Fib.pullId T).hom.app F) = bmu2PullIdHom F :=
  (bmu2MorEquiv _ _).symm_apply_apply _

private lemma bmu2PullComp_app {T₁ T₂ T₃ : ComplexScheme} (f₁ : T₁ ⟶ T₂) (f₂ : T₂ ⟶ T₃)
    (F : Mu2Torsor T₃.left) :
    (bmu2MorEquiv (pullMu2 (f₁ ≫ f₂).left F) (pullMu2 f₁.left (pullMu2 f₂.left F))).symm
      (letI := bmu2Groupoid T₁; letI := bmu2Groupoid T₂; letI := bmu2Groupoid T₃
       (bmu2Fib.pullComp f₁ f₂).hom.app F) = bmu2PullCompHom f₁ f₂ F :=
  (bmu2MorEquiv _ _).symm_apply_apply _

private lemma kummerActPullHom_app {T₁ T₂ : ComplexScheme} (f : T₁ ⟶ T₂)
    (g : T₂ ⟶ glScheme 1) (F : Mu2Torsor T₂.left) {W : Scheme.{0}} (h : W ⟶ T₁.left)
    (x : (kummerActObj g F).sec (h ≫ f.left)) {Z : Scheme.{0}} (m : Z ⟶ W)
    (s : (kummerTorsor T₁ (gmPtsEquiv T₁ (f ≫ g))⁻¹).sec (m ≫ h)) :
    ((isomTorsorEquiv (kummerTorsor T₁ (gmPtsEquiv T₁ (f ≫ g))⁻¹) (pullMu2 f.left F) h).symm
      ((kummerActPullHom f g F).app h x)).app m s =
      secCast F (Category.assoc m h f.left)
        (((isomTorsorEquiv (kummerTorsor T₂ (gmPtsEquiv T₂ g)⁻¹) F (h ≫ f.left)).symm x).app m
          ⟨s.1, by
            rw [s.2, gmPtsEquiv_comp, ← map_inv, Units.coe_map]
            change (m ≫ h).appTop.hom (f.left.appTop.hom ↑(gmPtsEquiv T₂ g)⁻¹) =
              (m ≫ h ≫ f.left).appTop.hom ↑(gmPtsEquiv T₂ g)⁻¹
            rw [← Category.assoc m h f.left, Scheme.Hom.comp_appTop]
            rfl⟩) := by
  dsimp only [kummerActPullHom]
  rw [(isomTorsorEquiv _ _ h).symm_apply_apply]
  rfl

private lemma kummerActMapHom_app {T : ComplexScheme} (g : T ⟶ glScheme 1)
    {F G : Mu2Torsor T.left} (φ : Mu2Hom F G) {W : Scheme.{0}} (h : W ⟶ T.left)
    (x : (kummerActObj g F).sec h) {Z : Scheme.{0}} (m : Z ⟶ W)
    (s : (kummerTorsor T (gmPtsEquiv T g)⁻¹).sec (m ≫ h)) :
    ((isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T g)⁻¹) G h).symm
      ((kummerActMapHom g φ).app h x)).app m s =
      φ.app (m ≫ h) (((isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T g)⁻¹) F h).symm x).app m s) :=
  by dsimp only [kummerActMapHom]; rw [(isomTorsorEquiv _ _ h).symm_apply_apply]; rfl

private lemma kummerActMulHom_app {T : ComplexScheme} (g₁ g₂ : T ⟶ glScheme 1)
    (F : Mu2Torsor T.left) {W : Scheme.{0}} (h : W ⟶ T.left)
    (x : (kummerActObj (gmMul g₁ g₂) F).sec h) {Z₁ : Scheme.{0}} (m : Z₁ ⟶ W)
    (s₁ : (kummerTorsor T (gmPtsEquiv T g₁)⁻¹).sec (m ≫ h)) {Z₂ : Scheme.{0}} (l : Z₂ ⟶ Z₁)
    (s₂ : (kummerTorsor T (gmPtsEquiv T g₂)⁻¹).sec (l ≫ m ≫ h)) :
    ((isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T g₂)⁻¹) F (m ≫ h)).symm
      (((isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T g₁)⁻¹)
          (kummerActObj g₂ F) h).symm ((kummerActMulHom g₁ g₂ F).app h x)).app m s₁)).app l s₂ =
      secCast F (Category.assoc l m h).symm
        (((isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T (gmMul g₁ g₂))⁻¹) F h).symm x).app
          (l ≫ m) ⟨l.appTop.hom s₁.1 * s₂.1, by
            rw [mul_pow, ← map_pow, s₁.2, s₂.2, gmPtsEquiv_gmMul, mul_inv, Units.val_mul,
              map_mul, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
            rfl⟩) := by
  dsimp only [kummerActMulHom, kummerMulOuter]
  rw [(isomTorsorEquiv _ _ h).symm_apply_apply]
  dsimp only [kummerMulOuter]
  rw [(isomTorsorEquiv _ _ (m ≫ h)).symm_apply_apply]
  rfl

private lemma kummerActObj_secCast_app {T : ComplexScheme} (g : T ⟶ glScheme 1)
    (F : Mu2Torsor T.left) {W : Scheme.{0}} {q₁ q₂ : W ⟶ T.left} (eq : q₁ = q₂)
    (y : (kummerActObj g F).sec q₁) {Z : Scheme.{0}} (m : Z ⟶ W)
    (t : (kummerTorsor T (gmPtsEquiv T g)⁻¹).sec (m ≫ q₂)) :
    ((isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T g)⁻¹) F q₂).symm
      (secCast (kummerActObj g F) eq y)).app m t =
      secCast F (congrArg (m ≫ ·) eq)
        (((isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T g)⁻¹) F q₁).symm y).app m
          ⟨t.1, by rw [t.2, eq]⟩) := by
  subst eq; rfl

/-- The Kummer action of `𝔾_m` on `B μ₂` induced by the central extension
`1 → μ₂ → 𝔾_m →^{z²} 𝔾_m → 1`. -/
private noncomputable def kummerAction : StackGroupActionC gmGroup bmu2Stack where
  act := kummerActFun
  actPull := kummerActPullIso
  actPull_id := fun {T} g (F : Mu2Torsor T.left) => bmu2_mor_ext _ _ fun h x => by
    rw [bmu2_comp_unshrink, bmu2_comp_unshrink]
    dsimp only [Functor.comp_obj, Functor.id_obj, gmGroup]
    rw [kummerActPullIso_app, kummerActFun_map_eq, bmu2PullId_app, bmu2PullId_app]
    dsimp only [mu2HomComp]
    apply (isomTorsorEquiv _ F h).symm.injective
    refine mu2Hom_ext fun m s => ?_
    refine (kummer_eqToHom_act (Category.id_comp g) rfl _ h _ m s).trans ?_
    dsimp only [cast_eq]
    refine (kummerActMapHom_app (𝟙 T ≫ g) (bmu2PullIdHom F) h _ m _).trans ?_
    dsimp only [bmu2PullIdHom]
    refine (congrArg (secCast F _) (kummerActPullHom_app (𝟙 T) g F h x m _)).trans ?_
    refine Eq.trans ?_ (kummerActObj_secCast_app g F (Category.comp_id h) x m s).symm
    exact eq_of_heq <| (secCast_heq F _ _).trans <| (secCast_heq F _ _).trans
      (secCast_heq F _ _).symm
  actPull_comp := fun f₁ f₂ g (F : Mu2Torsor _) => bmu2_mor_ext _ _ fun h x => by
    rw [bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink]
    dsimp only [Functor.comp_obj, Functor.id_obj, gmGroup]
    rw [kummerActPullIso_app, kummerActFun_map_eq, bmu2PullComp_app, bmu2PullComp_app,
      bmu2Pull_map_eq, kummerActPullIso_app, kummerActPullIso_app]
    dsimp only [mu2HomComp]
    apply (isomTorsorEquiv _ _ h).symm.injective
    refine mu2Hom_ext fun m s => ?_
    refine (kummer_eqToHom_act (Category.assoc f₁ f₂ g) rfl _ h _ m s).trans ?_
    dsimp only [cast_eq]
    refine (kummerActMapHom_app ((f₁ ≫ f₂) ≫ g) (bmu2PullCompHom f₁ f₂ F) h _ m _).trans ?_
    dsimp only [bmu2PullCompHom, pullMu2Hom]
    refine (congrArg (secCast F _) (kummerActPullHom_app (f₁ ≫ f₂) g F h x m _)).trans ?_
    refine Eq.trans ?_ (kummerActPullHom_app f₁ (f₂ ≫ g) (pullMu2 f₂.left F) h _ m s).symm
    refine Eq.trans ?_
      (congrArg (secCast (pullMu2 f₂.left F) (Category.assoc m h f₁.left))
        (kummerActPullHom_app f₂ g F (h ≫ f₁.left) _ m _)).symm
    refine Eq.trans ?_
      (congrArg (fun r => secCast (pullMu2 f₂.left F) (Category.assoc m h f₁.left)
        (secCast F (Category.assoc m (h ≫ f₁.left) f₂.left) r))
        (kummerActObj_secCast_app g F (Category.assoc h f₁.left f₂.left).symm x m _)).symm
    exact eq_of_heq <| (secCast_heq F _ _).trans <| (secCast_heq F _ _).trans <|
      (secCast_heq F _ _).symm.trans <| (secCast_heq F _ _).symm.trans
      (secCast_heq (pullMu2 f₂.left F) _ _).symm
  actOne := kummerActOneIso
  actOne_pull := fun {T₁ T₂} f (F : Mu2Torsor T₂.left) => bmu2_mor_ext _ _ fun {W} h x => by
    rw [bmu2_comp_unshrink, bmu2_comp_unshrink]
    dsimp only [Functor.comp_obj, Functor.id_obj, gmGroup]
    rw [kummerActPullIso_app, kummerActOneIso_app, bmu2Pull_map_eq, kummerActOneIso_app]
    dsimp only [mu2HomComp, kummerActOneHom, pullMu2Hom]
    refine (congrArg (secCast (pullMu2 f.left F) (Category.id_comp h))
      (kummer_eqToHom_same (gmGroup.map_one f) (pullMu2 f.left F) _ h _ (𝟙 W) _)).trans ?_
    refine (congrArg (secCast (pullMu2 f.left F) (Category.id_comp h))
      (kummerActPullHom_app f gmOne F h x (𝟙 W) _)).trans ?_
    exact eq_of_heq <| (secCast_heq (pullMu2 f.left F) _ _).trans <|
      (secCast_heq F _ _).trans (secCast_heq F _ _).symm
  actMul := kummerActMulIso
  actMul_pull := fun f g₁ g₂ (F : Mu2Torsor _) => bmu2_mor_ext _ _ fun h x => by
    rw [bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink]
    dsimp only [Functor.comp_obj, Functor.id_obj, gmGroup]
    rw [bmu2Pull_map_eq, kummerActMulIso_app, kummerActPullIso_app, kummerActFun_map_eq,
      kummerActPullIso_app, kummerActPullIso_app, kummerActMulIso_app]
    dsimp only [mu2HomComp, pullMu2Hom]
    apply (isomTorsorEquiv _ _ h).symm.injective
    refine mu2Hom_ext fun m s₁ => ?_
    apply (isomTorsorEquiv _ _ (m ≫ h)).symm.injective
    refine mu2Hom_ext fun l s₂ => ?_
    refine (kummerActMulHom_app (f ≫ g₁) (f ≫ g₂) (pullMu2 f.left F) h _ m s₁ l s₂).trans ?_
    refine (congrArg (secCast (pullMu2 f.left F) (Category.assoc l m h).symm)
      (kummer_eqToHom_same (gmGroup.map_mul f g₁ g₂) (pullMu2 f.left F) _ h _ (l ≫ m) _)).trans ?_
    refine (congrArg (secCast (pullMu2 f.left F) (Category.assoc l m h).symm)
      (kummerActPullHom_app f (gmMul g₁ g₂) F h x (l ≫ m) _)).trans ?_
    refine Eq.trans ?_
      (congrArg (fun γ => ((isomTorsorEquiv (kummerTorsor _ (gmPtsEquiv _ (f ≫ g₂))⁻¹)
        (pullMu2 f.left F) (m ≫ h)).symm γ).app l s₂)
        (kummerActMapHom_app (f ≫ g₁) (kummerActPullHom f g₂ F) h _ m s₁)).symm
    refine Eq.trans ?_
      (congrArg (fun γ => ((isomTorsorEquiv (kummerTorsor _ (gmPtsEquiv _ (f ≫ g₂))⁻¹)
        (pullMu2 f.left F) (m ≫ h)).symm ((kummerActPullHom f g₂ F).app (m ≫ h) γ)).app l s₂)
        (kummerActPullHom_app f g₁ (kummerActObj g₂ F) h _ m s₁)).symm
    refine Eq.trans ?_ (kummerActPullHom_app f g₂ F (m ≫ h) _ l s₂).symm
    refine Eq.trans ?_
      (congrArg (secCast F (Category.assoc l (m ≫ h) f.left))
        (kummerActObj_secCast_app g₂ F (Category.assoc m h f.left) _ l _)).symm
    refine Eq.trans ?_
      (congrArg (fun r => secCast F (Category.assoc l (m ≫ h) f.left)
        (secCast F (congrArg (l ≫ ·) (Category.assoc m h f.left)) r))
        (kummerActMulHom_app g₁ g₂ F (h ≫ f.left) x m _ l _)).symm
    exact eq_of_heq <| (secCast_heq (pullMu2 f.left F) _ _).trans <|
      (secCast_heq F _ _).trans <| (secCast_heq F _ _).symm.trans <|
      (secCast_heq F _ _).symm.trans (secCast_heq F _ _).symm
  actMul_assoc := fun {T} g₁ g₂ g₃ (F : Mu2Torsor T.left) =>
    bmu2_mor_ext _ _ fun {W₀} h x => by
    rw [bmu2_comp_unshrink, bmu2_comp_unshrink, bmu2_comp_unshrink]
    dsimp only [Functor.comp_obj, Functor.id_obj, gmGroup]
    rw [kummerActMulIso_app, kummerActFun_map_eq, kummerActMulIso_app, kummerActMulIso_app,
      kummerActMulIso_app]
    dsimp only [mu2HomComp]
    apply (isomTorsorEquiv _ _ h).symm.injective
    refine mu2Hom_ext fun m s₁ => ?_
    apply (isomTorsorEquiv _ _ (m ≫ h)).symm.injective
    refine mu2Hom_ext fun l s₂ => ?_
    apply (isomTorsorEquiv _ _ (l ≫ m ≫ h)).symm.injective
    refine mu2Hom_ext fun {Z₃} r s₃ => ?_
    let K₂ := kummerTorsor T (gmPtsEquiv T g₂)⁻¹
    let K₃ := kummerTorsor T (gmPtsEquiv T g₃)⁻¹
    refine (congrArg (fun γ => ((isomTorsorEquiv K₃ F (l ≫ m ≫ h)).symm
      (((isomTorsorEquiv K₂ (kummerActObj g₃ F) (m ≫ h)).symm γ).app l s₂)).app r s₃)
      (kummerActMapHom_app g₁ (kummerActMulHom g₂ g₃ F) h _ m s₁)).trans ?_
    refine (kummerActMulHom_app g₂ g₃ F (m ≫ h) _ l s₂ r s₃).trans ?_
    refine (congrArg (secCast F (Category.assoc r l (m ≫ h)).symm)
      (kummerActMulHom_app g₁ (gmMul g₂ g₃) F h _ m s₁ (r ≫ l) _)).trans ?_
    refine (congrArg (fun z => secCast F (Category.assoc r l (m ≫ h)).symm
      (secCast F (Category.assoc (r ≫ l) m h).symm z))
      (kummer_eqToHom_same (gmGroup.mul_assoc g₁ g₂ g₃) F _ h x ((r ≫ l) ≫ m) _)).trans ?_
    refine Eq.trans ?_
      (congrArg (fun γ => ((isomTorsorEquiv K₃ F (l ≫ m ≫ h)).symm γ).app r s₃)
        (kummerActMulHom_app g₁ g₂ (kummerActObj g₃ F) h _ m s₁ l s₂)).symm
    refine Eq.trans ?_ (kummerActObj_secCast_app g₃ F (Category.assoc l m h).symm _ r s₃).symm
    refine Eq.trans ?_
      (congrArg (secCast F (congrArg (r ≫ ·) (Category.assoc l m h).symm))
        (kummerActMulHom_app (gmMul g₁ g₂) g₃ F h x (l ≫ m) _ r _)).symm
    let α := (isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T (gmMul (gmMul g₁ g₂) g₃))⁻¹)
      F h).symm x
    have hsc : ∀ (q₁ q₂ : Z₃ ⟶ W₀) (eq : q₁ = q₂) (t₁ : (kummerTorsor T _).sec (q₁ ≫ h))
        (t₂ : (kummerTorsor T _).sec (q₂ ≫ h)), t₁.1 = t₂.1 → α.app q₁ t₁ ≍ α.app q₂ t₂ := by
      rintro _ _ rfl t₁ t₂ ht; cases kummerSec_eq ht; rfl
    exact eq_of_heq <| (secCast_heq F _ _).trans <| (secCast_heq F _ _).trans <|
      (hsc ((r ≫ l) ≫ m) (r ≫ l ≫ m) (Category.assoc r l m) _ _ (by
        change (r ≫ l).appTop.hom s₁.1 * (r.appTop.hom s₂.1 * s₃.1) =
          r.appTop.hom (l.appTop.hom s₁.1 * s₂.1) * s₃.1
        rw [map_mul, ← mul_assoc, Scheme.Hom.comp_appTop]; rfl)).trans <|
      (secCast_heq F _ _).symm.trans (secCast_heq F _ _).symm
  actMul_one_left := fun {T} g (F : Mu2Torsor T.left) => bmu2_mor_ext _ _ fun {W} h x => by
    rw [bmu2_comp_unshrink]
    dsimp only [Functor.comp_obj, Functor.id_obj, gmGroup]
    rw [kummerActMulIso_app, kummerActOneIso_app]
    dsimp only [mu2HomComp, kummerActOneHom]
    apply (isomTorsorEquiv _ _ h).symm.injective
    refine mu2Hom_ext fun {Z} m s => ?_
    refine (kummerActObj_secCast_app g F (Category.id_comp h) _ m s).trans ?_
    refine (congrArg (secCast F _) (kummerActMulHom_app gmOne g F h x (𝟙 W) _ m _)).trans ?_
    refine Eq.trans ?_ (kummer_eqToHom_act (gmGroup.one_mul g) rfl _ h x m s).symm
    let α := (isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T (gmMul gmOne g))⁻¹) F h).symm x
    have happ_h : ∀ (q : Z ⟶ W) (eq : q = m)
        (t₁ : (kummerTorsor T _).sec (q ≫ h)) (t₂ : (kummerTorsor T _).sec (m ≫ h)),
        t₁.1 = t₂.1 → α.app q t₁ ≍ α.app m t₂ := by
      rintro _ rfl t₁ t₂ ht; cases kummerSec_eq ht; rfl
    exact eq_of_heq <| (secCast_heq F _ _).trans <| (secCast_heq F _ _).trans <|
      happ_h (m ≫ 𝟙 W) (Category.comp_id m) _ _ (by
        change m.appTop.hom 1 * s.1 = s.1; rw [map_one, one_mul])
  actMul_one_right := fun {T} g (F : Mu2Torsor T.left) => bmu2_mor_ext _ _ fun {W} h x => by
    rw [bmu2_comp_unshrink]
    dsimp only [Functor.comp_obj, Functor.id_obj, gmGroup]
    rw [kummerActMulIso_app, kummerActFun_map_eq, kummerActOneIso_app]
    dsimp only [mu2HomComp]
    apply (isomTorsorEquiv _ _ h).symm.injective
    refine mu2Hom_ext fun {Z} m s => ?_
    refine (kummerActMapHom_app g (kummerActOneHom T F) h _ m s).trans ?_
    dsimp only [kummerActOneHom]
    refine (congrArg (secCast F _) (kummerActMulHom_app g gmOne F h x m s (𝟙 Z) _)).trans ?_
    refine Eq.trans ?_ (kummer_eqToHom_act (gmGroup.mul_one g) rfl _ h x m s).symm
    let α := (isomTorsorEquiv (kummerTorsor T (gmPtsEquiv T (gmMul g gmOne))⁻¹) F h).symm x
    have happ_h : ∀ (q : Z ⟶ W) (eq : q = m)
        (t₁ : (kummerTorsor T _).sec (q ≫ h)) (t₂ : (kummerTorsor T _).sec (m ≫ h)),
        t₁.1 = t₂.1 → α.app q t₁ ≍ α.app m t₂ := by
      rintro _ rfl t₁ t₂ ht; cases kummerSec_eq ht; rfl
    exact eq_of_heq <| (secCast_heq F _ _).trans <| (secCast_heq F _ _).trans <|
      happ_h (𝟙 Z ≫ m) (Category.id_comp m) _ _ (by
        change (Scheme.Hom.appTop (𝟙 Z)).hom s.1 * 1 = s.1
        rw [mul_one, Scheme.Hom.id_appTop]; rfl)

/-- Abstract Kummer non-triviality criterion: if endomorphisms of `G` are represented by units of
`Γ(G, ⊤)` whose only square roots of `1` are `±1` with `2 ≠ 0`, then the tautological Kummer
`μ₂`-torsor over `G` admits no morphism to the trivial `μ₂`-torsor. -/
private lemma no_kummer_triv_of_units {G : ComplexScheme}
    (eqv : (G ⟶ G) ≃ Γ(G.left, ⊤)ˣ)
    (hcomp : ∀ f g : G ⟶ G, eqv (f ≫ g) = Units.map f.left.appTop.hom.toMonoidHom (eqv g))
    (hpm : ∀ z : Γ(G.left, ⊤), z ^ 2 = 1 → z = 1 ∨ z = -1)
    (h2 : (2 : Γ(G.left, ⊤)) ≠ 0) :
    IsEmpty (Mu2Hom (pullMu2 (𝟙 G.left) (kummerTorsor G (eqv (𝟙 G))⁻¹))
      (pullMu2 (𝟙 G.left) (trivTorsor G.left))) := by
  refine ⟨fun β => h2 ?_⟩
  let uId : Γ(G.left, ⊤)ˣ := eqv (𝟙 G)
  let sqG : G ⟶ G := eqv.symm (uId ^ 2)
  let negG : G ⟶ G := eqv.symm (-uId)
  have hcomp_app : ∀ (f : G ⟶ G), f.left.appTop.hom uId.val = (eqv f).val := fun f => by
    have hc := congrArg Units.val (hcomp f (𝟙 G))
    rw [Category.comp_id] at hc
    exact hc.symm
  have hcomp_app_inv : ∀ (f : G ⟶ G),
      f.left.appTop.hom (↑uId⁻¹ : Γ(G.left, ⊤)) = (↑(eqv f)⁻¹ : Γ(G.left, ⊤)) :=
    fun f => by
      have hc := hcomp f (𝟙 G)
      rw [Category.comp_id] at hc
      exact (congrArg Units.val ((Units.map f.left.appTop.hom.toMonoidHom).map_inv uId)).symm.trans
        (congrArg (fun v : Γ(G.left, ⊤)ˣ => (↑v⁻¹ : Γ(G.left, ⊤))) hc).symm
  have hneg_sq : negG ≫ sqG = sqG := by
    apply eqv.injective
    rw [hcomp, Equiv.apply_symm_apply]
    ext
    change negG.left.appTop.hom ((uId ^ 2 : Γ(G.left, ⊤)ˣ) : Γ(G.left, ⊤)) =
      ((uId ^ 2 : Γ(G.left, ⊤)ˣ) : Γ(G.left, ⊤))
    rw [Units.val_pow_eq_pow_val, map_pow, hcomp_app negG, Equiv.apply_symm_apply, Units.val_neg]
    exact neg_sq uId.val
  have hs_sq : (↑uId⁻¹ : Γ(G.left, ⊤)) ^ 2 =
      (sqG.left ≫ 𝟙 G.left).appTop.hom (↑uId⁻¹ : Γ(G.left, ⊤)) := by
    rw [Category.comp_id, hcomp_app_inv sqG, Equiv.apply_symm_apply, ← inv_pow,
      Units.val_pow_eq_pow_val]
  let sSqrt : (pullMu2 (𝟙 G.left) (kummerTorsor G uId⁻¹)).sec sqG.left :=
    kummerSecMk (↑uId⁻¹) hs_sq
  let ζ : Mu2Sec G.left := β.app sqG.left sSqrt
  have hneg_inv : negG.left.appTop.hom (↑uId⁻¹ : Γ(G.left, ⊤)) = -(↑uId⁻¹ : Γ(G.left, ⊤)) := by
    have hmul : -uId.val * negG.left.appTop.hom (↑uId⁻¹ : Γ(G.left, ⊤)) = 1 := by
      have h1 : -uId.val = negG.left.appTop.hom uId.val := by
        rw [hcomp_app negG, Equiv.apply_symm_apply, Units.val_neg]
      rw [h1, ← map_mul, Units.mul_inv, map_one]
    have hlinv : -(↑uId⁻¹ : Γ(G.left, ⊤)) * (-uId.val) = 1 := by
      rw [neg_mul_neg, Units.inv_mul]
    calc negG.left.appTop.hom (↑uId⁻¹ : Γ(G.left, ⊤))
        = (-(↑uId⁻¹ : Γ(G.left, ⊤)) * (-uId.val)) *
            negG.left.appTop.hom (↑uId⁻¹ : Γ(G.left, ⊤)) := by rw [hlinv, one_mul]
      _ = -(↑uId⁻¹ : Γ(G.left, ⊤)) *
            (-uId.val * negG.left.appTop.hom (↑uId⁻¹ : Γ(G.left, ⊤))) := mul_assoc _ _ _
      _ = -(↑uId⁻¹ : Γ(G.left, ⊤)) := by rw [hmul, mul_one]
  let negOne : Mu2Sec G.left := ⟨-1, neg_one_sq⟩
  have hnat_ζ : negG.left.appTop.hom ζ.1 = -ζ.1 := by
    have hn := β.natural negG.left sqG.left sSqrt
    have hnl : negG.left ≫ sqG.left = sqG.left := congrArg CommaMorphism.left hneg_sq
    have hres_s : (pullMu2 (𝟙 G.left) (kummerTorsor G uId⁻¹)).res negG.left sqG.left sSqrt =
        kummerSecMk (-(↑uId⁻¹ : Γ(G.left, ⊤))) (by rw [hnl, neg_sq]; exact hs_sq) :=
      kummerSec_eq ((kummer_pull_res_val negG.left sqG.left (𝟙 G.left) sSqrt).trans hneg_inv)
    have happ_eq : β.app (negG.left ≫ sqG.left)
        ((pullMu2 (𝟙 G.left) (kummerTorsor G uId⁻¹)).res negG.left sqG.left sSqrt) =
        mu2Mul negOne ζ := by
      rw [hres_s]
      have happ_h : ∀ (q : G.left ⟶ G.left) (eq : q = sqG.left)
          (t₁ : (kummerTorsor G uId⁻¹).sec (q ≫ 𝟙 G.left))
          (t₂ : (kummerTorsor G uId⁻¹).sec (sqG.left ≫ 𝟙 G.left)),
          t₁.1 = t₂.1 → β.app q t₁ = β.app sqG.left t₂ := by
        rintro _ rfl t₁ t₂ ht; cases kummerSec_eq ht; rfl
      refine (happ_h (negG.left ≫ sqG.left) hnl
        (kummerSecMk (-(↑uId⁻¹ : Γ(G.left, ⊤))) (by rw [hnl, neg_sq]; exact hs_sq))
        ((kummerTorsor G uId⁻¹).act (sqG.left ≫ 𝟙 G.left) negOne sSqrt)
        (neg_one_mul (↑uId⁻¹ : Γ(G.left, ⊤))).symm).trans
        (β.equivar sqG.left negOne sSqrt)
    have hv := congrArg Subtype.val (hn.symm.trans happ_eq)
    change negG.left.appTop.hom ζ.1 = -1 * ζ.1 at hv
    simpa using hv
  rcases hpm ζ.1 ζ.2 with h1 | hm1
  · have heq : (1 : Γ(G.left, ⊤)) = -1 := by
      rw [h1, map_one] at hnat_ζ; exact hnat_ζ
    calc (2 : Γ(G.left, ⊤)) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := congrArg (1 + ·) heq
      _ = 0 := add_neg_cancel 1
  · have heq : (-1 : Γ(G.left, ⊤)) = 1 := by
      rw [hm1, map_neg, map_one, neg_neg] at hnat_ζ; exact hnat_ζ
    calc (2 : Γ(G.left, ⊤)) = 1 + 1 := one_add_one_eq_two.symm
      _ = (-1) + 1 := congrArg (· + 1) heq.symm
      _ = 0 := neg_add_cancel 1

/-- In `Γ(GL_{1,ℂ}, ⊤) ≅ ℂ[t, t⁻¹]`, the only square roots of `1` are `±1`. -/
private lemma gl1Scheme_Γ_sq_eq_one (z : Γ((glScheme 1).left, ⊤)) (hz : z ^ 2 = 1) :
    z = 1 ∨ z = -1 := by
  let eR := Scheme.ΓSpecIso (CommRingCat.of (glRing 1))
  let φ : Γ((glScheme 1).left, ⊤) →+* glRing 1 := eR.hom.hom
  have hsqR : φ z ^ 2 = 1 := by rw [← map_pow φ, hz, map_one φ]
  have hpmR : φ z = 1 ∨ φ z = -1 := by
    have _ : IsDomain (glRing 1) := gl1Ring_isDomain
    exact sq_eq_one_iff.mp hsqR
  have hinj : Function.Injective φ := fun a b hab => by
    have h1 := congrArg eR.inv.hom hab
    change (eR.hom ≫ eR.inv).hom a = (eR.hom ≫ eR.inv).hom b at h1
    rwa [eR.hom_inv_id] at h1
  refine hpmR.imp (fun h => hinj (h.trans (map_one φ).symm)) (fun h => hinj ?_)
  rw [h, map_neg φ, map_one φ]

/-- In `Γ(GL_{1,ℂ}, ⊤) ≅ ℂ[t, t⁻¹]`, `2 ≠ 0`. -/
private lemma gl1Scheme_Γ_two_ne_zero : (2 : Γ((glScheme 1).left, ⊤)) ≠ 0 := fun h2 =>
  gl1Ring_two_ne_zero <| by
    let φ : Γ((glScheme 1).left, ⊤) →+* glRing 1 :=
      (Scheme.ΓSpecIso (CommRingCat.of (glRing 1))).hom.hom
    have hm : φ 2 = φ 0 := congrArg φ h2
    rwa [map_ofNat φ 2, map_zero φ] at hm

/-- The tautological Kummer `μ₂`-torsor over `𝔾_m = GL_{1,ℂ}` admits no morphism to `trivTorsor`.
-/
private lemma no_kummer_triv_over_gm :
    let G : ComplexScheme := glScheme 1
    let uId : Γ(G.left, ⊤)ˣ := gmPtsEquiv G (𝟙 G)
    IsEmpty (Mu2Hom (pullMu2 (𝟙 G.left) (kummerTorsor G uId⁻¹))
      (pullMu2 (𝟙 G.left) (trivTorsor G.left))) :=
  no_kummer_triv_of_units (gmPtsEquiv (glScheme 1)) (fun f g => gmPtsEquiv_comp f g)
    gl1Scheme_Γ_sq_eq_one gl1Scheme_Γ_two_ne_zero

private lemma bmu2_inv_app_iff {C : ComplexScheme} {A B : Mu2Torsor C.left}
    (δ : @Quiver.Hom _ (bmu2Groupoid C).toQuiver A B) {Z' : Scheme.{0}} (l : Z' ⟶ C.left)
    (u₁ : A.sec l) (u₂ : B.sec l) :
    ((bmu2MorEquiv B A).symm (@Groupoid.inv _ (bmu2Groupoid C) A B δ)).app l u₂ = u₁ ↔
      ((bmu2MorEquiv A B).symm δ).app l u₁ = u₂ := by
  let _ := bmu2Groupoid C
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have h0 := congrArg (fun γ => ((bmu2MorEquiv B B).symm γ).app l u₂) (Groupoid.inv_comp δ)
    rw [bmu2_comp_unshrink] at h0; dsimp only [mu2HomComp] at h0; rw [hi] at h0
    refine h0.trans ?_
    change ((bmu2MorEquiv B B).symm (bmu2MorEquiv B B (mu2HomId B))).app l u₂ = u₂
    rw [Equiv.symm_apply_apply]; rfl
  · have h0 := congrArg (fun γ => ((bmu2MorEquiv A A).symm γ).app l u₁) (Groupoid.comp_inv δ)
    rw [bmu2_comp_unshrink] at h0; dsimp only [mu2HomComp] at h0; rw [hi] at h0
    refine h0.trans ?_
    change ((bmu2MorEquiv A A).symm (bmu2MorEquiv A A (mu2HomId A))).app l u₁ = u₁
    rw [Equiv.symm_apply_apply]; rfl

/-- Disproof of the equivariant Chow's lemma question for Deligne-Mumford stacks (`mo-286981`):
`X = B μ₂` over `Spec ℂ` with the Kummer action of `G = 𝔾_m = GL_{1,ℂ}` admits no scheme `Y`
with a `G`-action and a `G`-equivariant, surjective, generically finite morphism `Y → X`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286981.main) := by
  intro hmain
  obtain ⟨Y, actY, yObj, _, ⟨eqv⟩, _, hSurj, hGenFin⟩ :=
    hmain bmu2Stack gmGroup gl1Scheme_connected kummerAction
  -- Step 1: Extract a `ℂ`-point `v₀ : ptC ⟶ V` of the dense open `V ⊆ U` where `Y ×_X V → V` is
  -- finite.
  obtain ⟨U, u, V, j, hAtlasU, hOpenJ, hDenseJ, hFinV⟩ := hGenFin
  have _ : IsOpenImmersion j.left := hOpenJ
  let _ := bmu2Stack.objGroupoid U
  let _ := bmu2Stack.objGroupoid V
  let _ := bmu2Stack.objGroupoid Y
  let _ := bmu2Stack.objGroupoid ptC
  obtain ⟨P₀, p₀₁, p₀₂, α₀, hfp₀, hEt₀, hSurj₀⟩ := hAtlasU ptC (trivTorsor ptC.left)
  have _ : Etale p₀₁.left := hEt₀
  have hneP₀ : Nonempty P₀.left := by
    obtain ⟨z, _⟩ := hSurj₀.surj basePt
    exact ⟨z⟩
  have hneU : Nonempty U.left := ⟨p₀₂.left.base hneP₀.some⟩
  have hneV : Nonempty V.left := by
    obtain ⟨v, _⟩ := hDenseJ.exists_mem_open isOpen_univ ⟨hneU.some, trivial⟩
    exact ⟨v⟩
  -- Show `p₀₂.left : P₀.left ⟶ U.left` is surjective by comparing with our canonical 2-fiber
  -- product of `u` and `trivTorsor ptC.left`:
  have hSurjP₀₂ : Surjective p₀₂.left := ⟨fun uPt => by
    obtain ⟨Q₀, q₀₁, q₀₂, β₀, hfpQ, _, hptQ⟩ :=
      bmu2_fiberProduct_rep U ptC u (trivTorsor ptC.left)
    obtain ⟨_, _, hSurjQ⟩ := hptQ rfl
    obtain ⟨qPt, hqPt⟩ := hSurjQ.surj uPt
    let _ := bmu2Stack.objGroupoid Q₀
    obtain ⟨m, ⟨_, hm₂, _⟩, _⟩ := hfp₀ Q₀ q₀₂ q₀₁ (Groupoid.inv β₀)
    exact ⟨m.left.base qPt, by
      change (m ≫ p₀₂).left.base qPt = uPt
      rw [hm₂]; exact hqPt⟩⟩
  -- Pull back the open immersion `j.left : V.left ⟶ U.left` along `p₀₂.left` to a nonempty
  -- locally-of-finite-type `ℂ`-scheme `V₀`, and pick a `ℂ`-point via the Nullstellensatz:
  let V₀ : ComplexScheme := Over.mk (Limits.pullback.fst p₀₂.left j.left ≫ P₀.hom)
  have _ : LocallyOfFiniteType P₀.hom := by
    have _ : LocallyOfFiniteType p₀₁.left := inferInstance
    have heq : P₀.hom = p₀₁.left := (Over.w p₀₁).symm.trans (Category.comp_id p₀₁.left)
    rwa [heq]
  have _ : LocallyOfFiniteType V₀.hom := by
    dsimp [V₀]; infer_instance
  have _ : Nonempty V₀.left := by
    let vPt : V.left := hneV.some
    obtain ⟨pPt, hpPt⟩ := hSurjP₀₂.surj (j.left.base vPt)
    obtain ⟨wPt, _, _⟩ := Scheme.Pullback.exists_preimage_pullback pPt vPt hpPt
    exact ⟨wPt⟩
  obtain ⟨w₀⟩ := exists_complex_point V₀
  let v₀ : ptC ⟶ V := w₀ ≫ Over.homMk (Limits.pullback.snd p₀₂.left j.left) (by
    dsimp [V₀]; rw [← Over.w p₀₂, ← Category.assoc, Limits.pullback.condition,
      Category.assoc, Over.w j])
  -- Step 2: Pull back `Y → B μ₂` to `V` (finite & surjective) and then along `v₀ : ptC ⟶ V` to
  -- obtain a finite surjective `ℂ`-scheme `P_Y ⟶ Y`; deduce `Finite Y.left ∧ T1Space Y.left` and
  -- a `ℂ`-point `y₀ : ptC ⟶ Y`.
  let uV : Mu2Torsor V.left := (bmu2Stack.pull j).obj u
  obtain ⟨PV, qV₁, qV₂, αV, hfpV, _, _⟩ := bmu2_fiberProduct_rep V Y uV yObj
  have _ : IsFinite qV₁.left := hFinV PV qV₁ qV₂ αV hfpV
  have hSurjQV₁ : Surjective qV₁.left := hSurj V uV PV qV₁ qV₂ αV hfpV
  let PY : ComplexScheme := Over.mk (Limits.pullback.fst v₀.left qV₁.left ≫ (𝟙 BaseScheme))
  let r₁ : PY ⟶ ptC := Over.homMk (Limits.pullback.fst v₀.left qV₁.left) rfl
  let r₂ : PY ⟶ Y := Over.homMk (Limits.pullback.snd v₀.left qV₁.left ≫ qV₂.left) (by
    change (Limits.pullback.snd v₀.left qV₁.left ≫ qV₂.left) ≫ Y.hom =
      Limits.pullback.fst v₀.left qV₁.left ≫ ptC.hom
    rw [Category.assoc, Over.w qV₂, ← Over.w qV₁, ← Category.assoc,
      ← Limits.pullback.condition, Category.assoc, Over.w v₀])
  have _ : IsFinite r₁.left :=
    inferInstanceAs (IsFinite (Limits.pullback.fst v₀.left qV₁.left))
  have _ : IsFinite PY.hom := by
    have heq : PY.hom = r₁.left := Category.comp_id _
    rwa [heq]
  have _ : Nonempty PY.left := by
    obtain ⟨pPt, hpPt⟩ := hSurjQV₁.surj (v₀.left.base basePt)
    obtain ⟨zPt, _, _⟩ := Scheme.Pullback.exists_preimage_pullback basePt pPt hpPt.symm
    exact ⟨zPt⟩
  -- Prove `PY` is the 2-fiber product of `x₀ := v₀* uV` and `yObj`, hence `r₂.left` is both
  -- surjective and finite (in particular closed)!
  let x₀ : Mu2Torsor ptC.left := (bmu2Stack.pull v₀).obj uV
  let prPV : PY ⟶ PV := Over.homMk (Limits.pullback.snd v₀.left qV₁.left) (by
    change Limits.pullback.snd v₀.left qV₁.left ≫ PV.hom =
      Limits.pullback.fst v₀.left qV₁.left ≫ ptC.hom
    rw [← Over.w qV₁, ← Category.assoc, ← Limits.pullback.condition,
      Category.assoc, Over.w v₀])
  have hrcond : r₁ ≫ v₀ = prPV ≫ qV₁ := Over.OverMorphism.ext Limits.pullback.condition
  have hr₂eq : prPV ≫ qV₂ = r₂ := Over.OverMorphism.ext rfl
  let _ := bmu2Stack.objGroupoid PY
  let αY : (bmu2Fib.pull r₁).obj x₀ ⟶ (bmu2Fib.pull r₂).obj yObj :=
    (bmu2Fib.pullComp r₁ v₀).inv.app uV ≫ reindexHom bmu2Fib prPV hrcond.symm hr₂eq αV
  have hfpY : IsStackFiberProductC bmu2Fib x₀ yObj PY r₁ r₂ αY := fun W s₁ s₂ β => by
    let _ := bmu2Stack.objGroupoid W
    let β' : (bmu2Fib.pull (s₁ ≫ v₀)).obj uV ⟶ (bmu2Fib.pull s₂).obj yObj :=
      (bmu2Fib.pullComp s₁ v₀).hom.app uV ≫ β
    obtain ⟨mV, ⟨emV₁, emV₂, hmVre⟩, hmVuniq⟩ := hfpV W (s₁ ≫ v₀) s₂ β'
    let m : W ⟶ PY := Over.homMk
      (Limits.pullback.lift s₁.left mV.left (congrArg CommaMorphism.left emV₁.symm))
      ((Category.assoc _ _ (𝟙 BaseScheme)).symm.trans
        ((congrArg (· ≫ 𝟙 BaseScheme) (Limits.pullback.lift_fst _ _ _)).trans (Over.w s₁)))
    have em₁ : m ≫ r₁ = s₁ := Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _)
    have emPV : m ≫ prPV = mV := Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _)
    have em₂ : m ≫ r₂ = s₂ := by rw [← hr₂eq, ← Category.assoc, emPV, emV₂]
    have hre_check : ∀ (k : W ⟶ PY) (ek₁ : k ≫ r₁ = s₁) (ek₂ : k ≫ r₂ = s₂),
        reindexHom bmu2Fib k ek₁ ek₂ αY = β ↔
          reindexHom bmu2Fib (k ≫ prPV)
            (by rw [Category.assoc, ← hrcond, ← Category.assoc, ek₁])
            (by rw [Category.assoc, hr₂eq, ek₂]) αV = β' := fun k ek₁ ek₂ => by
      have hrel : ∀ {Z : Scheme.{0}} (n : Z ⟶ W.left) (t : uV.sec (n ≫ (s₁ ≫ v₀).left)),
          ((bmu2MorEquiv _ _).symm (reindexHom bmu2Fib (k ≫ prPV)
            (by rw [Category.assoc, ← hrcond, ← Category.assoc, ek₁])
            (by rw [Category.assoc, hr₂eq, ek₂]) αV)).app n t =
          ((bmu2MorEquiv _ _).symm ((bmu2Fib.pullComp s₁ v₀).hom.app uV ≫
            reindexHom bmu2Fib k ek₁ ek₂ αY)).app n t := fun {Z} n t => by
        refine (bmu2_reindexHom_app (k ≫ prPV) _ _ αV n t).trans ?_
        rw [bmu2_comp_unshrink]
        dsimp only [mu2HomComp]
        let t₁ : uV.sec ((n ≫ s₁.left) ≫ v₀.left) :=
          ((bmu2MorEquiv (pullMu2 (s₁ ≫ v₀).left uV)
            (pullMu2 s₁.left (pullMu2 v₀.left uV))).symm
              ((bmu2Fib.pullComp s₁ v₀).hom.app uV)).app n t
        have ht₁ : t₁ = secCast uV (Category.assoc n s₁.left v₀.left).symm t :=
          bmu2_pullComp_hom_app s₁ v₀ uV n t
        refine Eq.trans ?_ (bmu2_reindexHom_app k ek₁ ek₂ αY n t₁).symm
        dsimp only [αY]
        rw [bmu2_comp_unshrink]
        dsimp only [mu2HomComp]
        let t₁' : uV.sec (((n ≫ k.left) ≫ r₁.left) ≫ v₀.left) :=
          secCast (pullMu2 v₀.left uV)
            ((congrArg (fun q : W ⟶ ptC => n ≫ q.left) ek₁.symm).trans
              (Category.assoc n k.left r₁.left).symm) t₁
        let t₂ : uV.sec ((n ≫ k.left) ≫ (r₁ ≫ v₀).left) :=
          ((bmu2MorEquiv (pullMu2 r₁.left (pullMu2 v₀.left uV))
            (pullMu2 (r₁ ≫ v₀).left uV)).symm
              ((bmu2Fib.pullComp r₁ v₀).inv.app uV)).app (n ≫ k.left) t₁'
        have ht₂ : t₂ = secCast uV (Category.assoc (n ≫ k.left) r₁.left v₀.left) t₁' :=
          bmu2_pullComp_inv_app r₁ v₀ uV (n ≫ k.left) t₁'
        refine Eq.trans ?_
          (congrArg (secCast yObj _)
            (bmu2_reindexHom_app prPV hrcond.symm hr₂eq αV (n ≫ k.left) t₂)).symm
        let γ := (bmu2MorEquiv _ _).symm αV
        have happ_h : ∀ (q₁ q₂ : Z ⟶ PV.left) (eq : q₁ = q₂)
            (sA : uV.sec (q₁ ≫ qV₁.left)) (sB : uV.sec (q₂ ≫ qV₁.left)),
            sA ≍ sB → γ.app q₁ sA ≍ γ.app q₂ sB := by
          rintro _ _ rfl _ _ ht; cases ht; rfl
        have ht₂h : t₂ ≍ t := (heq_of_eq ht₂).trans <|
          (secCast_heq uV (Category.assoc (n ≫ k.left) r₁.left v₀.left) t₁').trans <|
          (secCast_heq (pullMu2 v₀.left uV)
            ((congrArg (fun q : W ⟶ ptC => n ≫ q.left) ek₁.symm).trans
              (Category.assoc n k.left r₁.left).symm) t₁).trans <|
          (heq_of_eq ht₁).trans (secCast_heq uV _ t)
        exact eq_of_heq <| (secCast_heq yObj _ _).trans <|
          (happ_h (n ≫ (k ≫ prPV).left) ((n ≫ k.left) ≫ prPV.left)
            (Category.assoc n k.left prPV.left).symm _ _
            ((secCast_heq uV _ t).trans <| ht₂h.symm.trans
              (secCast_heq uV _ t₂).symm)).trans <|
          (secCast_heq yObj _ _).symm.trans (secCast_heq yObj _ _).symm
      constructor
      · intro hk
        exact bmu2_mor_ext _ _ fun n t => (hrel n t).trans
          (congrArg (fun δ => ((bmu2MorEquiv _ _).symm
            ((bmu2Fib.pullComp s₁ v₀).hom.app uV ≫ δ)).app n t) hk)
      · intro hk
        have hce : (bmu2Fib.pullComp s₁ v₀).hom.app uV ≫ reindexHom bmu2Fib k ek₁ ek₂ αY =
            (bmu2Fib.pullComp s₁ v₀).hom.app uV ≫ β :=
          bmu2_mor_ext _ _ fun n t => (hrel n t).symm.trans
            (congrArg (fun δ => ((bmu2MorEquiv _ _).symm δ).app n t) hk)
        exact (cancel_epi ((bmu2Fib.pullComp s₁ v₀).hom.app uV)).mp hce
    refine ⟨m, ⟨em₁, em₂, (hre_check m em₁ em₂).mpr ?_⟩, fun k ⟨ek₁, ek₂, hkre⟩ => ?_⟩
    · convert hmVre using 1
      -- Both sides reindex `αV` along `m ≫ prPV = mV`:
      exact bmu2_mor_ext _ _ fun {Z} n t => by
        refine (bmu2_reindexHom_app (m ≫ prPV) _ _ αV n t).trans
          (Eq.trans ?_ (bmu2_reindexHom_app mV emV₁ emV₂ αV n t).symm)
        have happ_h : ∀ (q₁ q₂ : Z ⟶ PV.left) (eq : q₁ = q₂)
            (t₁ : uV.sec (q₁ ≫ qV₁.left)) (t₂ : uV.sec (q₂ ≫ qV₁.left)),
            t₁ ≍ t₂ → ((bmu2MorEquiv _ _).symm αV).app q₁ t₁ ≍
              ((bmu2MorEquiv _ _).symm αV).app q₂ t₂ := by
          rintro _ _ rfl _ _ ht; cases ht; rfl
        exact eq_of_heq <| (secCast_heq yObj _ _).trans <|
          (happ_h _ _ (congrArg (fun d : W ⟶ PV => n ≫ d.left) emPV) _ _
            ((secCast_heq uV _ t).trans (secCast_heq uV _ t).symm)).trans
          (secCast_heq yObj _ _).symm
    · have hkPV : k ≫ prPV = mV := hmVuniq (k ≫ prPV)
        ⟨by rw [Category.assoc, ← hrcond, ← Category.assoc, ek₁],
         by rw [Category.assoc, hr₂eq, ek₂], (hre_check k ek₁ ek₂).mp hkre⟩
      exact Over.OverMorphism.ext (Limits.pullback.hom_ext
        ((congrArg CommaMorphism.left ek₁).trans (Limits.pullback.lift_fst _ _ _).symm)
        ((congrArg CommaMorphism.left hkPV).trans (Limits.pullback.lift_snd _ _ _).symm))
  -- Compare `(PY, r₂, r₁)` with our canonical 2-fiber product of `yObj` and `x₀` over `Y`:
  obtain ⟨QY, sY₁, sY₂, βY, hfpQY, _, hptQY⟩ := bmu2_fiberProduct_rep Y ptC yObj x₀
  obtain ⟨_, hFinSY₁, hSurjSY₁⟩ := hptQY rfl
  let _ := bmu2Groupoid QY
  obtain ⟨φPQ, ⟨hφ₁, hφ₂, hφre⟩, _⟩ := hfpY QY sY₂ sY₁ (Groupoid.inv βY)
  obtain ⟨φQP, ⟨hψ₁, hψ₂, hψre⟩, _⟩ := hfpQY PY r₂ r₁ (Groupoid.inv αY)
  have hPQ_id : φQP ≫ φPQ = 𝟙 PY := by
    refine ((hfpY PY r₁ r₂ αY).unique ⟨Category.id_comp r₁, Category.id_comp r₂, by
      refine bmu2_mor_ext _ _ fun {Z} n t => (bmu2_reindexHom_app (𝟙 PY) _ _ αY n t).trans ?_
      have happ_h : ∀ (q : Z ⟶ PY.left) (eq : q = n)
          (t₁ : x₀.sec (q ≫ r₁.left)) (t₂ : x₀.sec (n ≫ r₁.left)),
          t₁ ≍ t₂ → ((bmu2MorEquiv _ _).symm αY).app q t₁ ≍
            ((bmu2MorEquiv _ _).symm αY).app n t₂ := by
        rintro _ rfl _ _ ht; cases ht; rfl
      exact eq_of_heq ((secCast_heq yObj _ _).trans
        (happ_h (n ≫ 𝟙 PY.left) (Category.comp_id n) _ t (secCast_heq x₀ _ t)))⟩ ?_).symm
    refine ⟨by rw [Category.assoc, hφ₁, hψ₂], by rw [Category.assoc, hφ₂, hψ₁], ?_⟩
    -- Check `reindexHom (φQP ≫ φPQ) αY = inv (inv αY) = αY`:
    refine bmu2_mor_ext _ _ fun {Z} n t => (bmu2_reindexHom_app (φQP ≫ φPQ) _ _ αY n t).trans ?_
    have h1 := (bmu2_reindexHom_app φPQ hφ₁ hφ₂ αY (n ≫ φQP.left)
        (secCast x₀ (Category.assoc n φQP.left sY₂.left).symm
          (secCast x₀ (congrArg (fun k : PY ⟶ ptC => n ≫ k.left) hψ₂.symm) t))).symm.trans
      (congrArg (fun γ => ((bmu2MorEquiv _ _).symm γ).app (n ≫ φQP.left)
        (secCast x₀ (Category.assoc n φQP.left sY₂.left).symm
          (secCast x₀ (congrArg (fun k : PY ⟶ ptC => n ≫ k.left) hψ₂.symm) t))) hφre)
    have h2' : ((bmu2MorEquiv _ _).symm (Groupoid.inv βY)).app (n ≫ φQP.left)
        (secCast x₀ (Category.assoc n φQP.left sY₂.left).symm
          (secCast x₀ (congrArg (fun k : PY ⟶ ptC => n ≫ k.left) hψ₂.symm) t)) =
        secCast yObj (Category.assoc n φQP.left sY₁.left).symm
          (secCast yObj (congrArg (fun k : PY ⟶ Y => n ≫ k.left) hψ₁.symm)
            (((bmu2MorEquiv _ _).symm αY).app n t)) := by
      refine (bmu2_inv_app_iff βY (n ≫ φQP.left) _ _).mpr ?_
      have h2a := (bmu2_inv_app_iff αY n t (((bmu2MorEquiv _ _).symm αY).app n t)).mpr rfl
      have h2b := (bmu2_reindexHom_app φQP hψ₁ hψ₂ βY n
        (((bmu2MorEquiv _ _).symm αY).app n t)).symm.trans
        ((congrArg (fun γ => ((bmu2MorEquiv _ _).symm γ).app n
          (((bmu2MorEquiv _ _).symm αY).app n t)) hψre).trans h2a)
      exact eq_of_heq <| (secCast_heq x₀ _ _).symm.trans <| (heq_of_eq h2b).trans <|
        (secCast_heq x₀ _ t).symm.trans (secCast_heq x₀ _ _).symm
    have h12 := h1.trans h2'
    have happ_h : ∀ (q₁ q₂ : Z ⟶ PY.left) (eq : q₁ = q₂)
        (t₁ : x₀.sec (q₁ ≫ r₁.left)) (t₂ : x₀.sec (q₂ ≫ r₁.left)),
        t₁ ≍ t₂ → ((bmu2MorEquiv _ _).symm αY).app q₁ t₁ ≍
          ((bmu2MorEquiv _ _).symm αY).app q₂ t₂ := by
      rintro _ _ rfl _ _ ht; cases ht; rfl
    exact eq_of_heq <| (secCast_heq yObj _ _).trans <|
      (happ_h (n ≫ (φQP ≫ φPQ).left) ((n ≫ φQP.left) ≫ φPQ.left)
        (Category.assoc n φQP.left φPQ.left).symm _ _
        ((secCast_heq x₀ _ t).trans <| (secCast_heq x₀ _ t).symm.trans <|
          (secCast_heq x₀ _ _).symm.trans (secCast_heq x₀ _ _).symm)).trans <|
      (secCast_heq yObj _ _).symm.trans <| (heq_of_eq h12).trans <|
      (secCast_heq yObj _ _).trans (secCast_heq yObj _ _)
  have hQP_id : φPQ ≫ φQP = 𝟙 QY := by
    refine ((hfpQY QY sY₁ sY₂ βY).unique ⟨Category.id_comp _, Category.id_comp _, by
      refine bmu2_mor_ext _ _ fun {Z} n t => (bmu2_reindexHom_app (𝟙 QY) _ _ βY n t).trans ?_
      have happ_h : ∀ (q : Z ⟶ QY.left) (eq : q = n)
          (t₁ : yObj.sec (q ≫ sY₁.left)) (t₂ : yObj.sec (n ≫ sY₁.left)),
          t₁ ≍ t₂ → ((bmu2MorEquiv _ _).symm βY).app q t₁ ≍
            ((bmu2MorEquiv _ _).symm βY).app n t₂ := by
        rintro _ rfl _ _ ht; cases ht; rfl
      exact eq_of_heq ((secCast_heq x₀ _ _).trans
        (happ_h (n ≫ 𝟙 QY.left) (Category.comp_id n) _ t (secCast_heq yObj _ t)))⟩ ?_).symm
    refine ⟨by rw [Category.assoc, hψ₁, hφ₂], by rw [Category.assoc, hψ₂, hφ₁], ?_⟩
    -- Pull back via `φPQ` (which has left inverse `φQP`!):
    refine bmu2_mor_ext _ _ fun {Z} n t => (bmu2_reindexHom_app (φPQ ≫ φQP) _ _ βY n t).trans ?_
    have h1 := (bmu2_reindexHom_app φQP hψ₁ hψ₂ βY (n ≫ φPQ.left)
        (secCast yObj (Category.assoc n φPQ.left r₂.left).symm
          (secCast yObj (congrArg (fun k : QY ⟶ Y => n ≫ k.left) hφ₂.symm) t))).symm.trans
      (congrArg (fun γ => ((bmu2MorEquiv _ _).symm γ).app (n ≫ φPQ.left)
        (secCast yObj (Category.assoc n φPQ.left r₂.left).symm
          (secCast yObj (congrArg (fun k : QY ⟶ Y => n ≫ k.left) hφ₂.symm) t))) hψre)
    have h2' : ((bmu2MorEquiv _ _).symm (Groupoid.inv αY)).app (n ≫ φPQ.left)
        (secCast yObj (Category.assoc n φPQ.left r₂.left).symm
          (secCast yObj (congrArg (fun k : QY ⟶ Y => n ≫ k.left) hφ₂.symm) t)) =
        secCast x₀ (Category.assoc n φPQ.left r₁.left).symm
          (secCast x₀ (congrArg (fun k : QY ⟶ ptC => n ≫ k.left) hφ₁.symm)
            (((bmu2MorEquiv _ _).symm βY).app n t)) := by
      refine (bmu2_inv_app_iff αY (n ≫ φPQ.left) _ _).mpr ?_
      have h2a := (bmu2_inv_app_iff βY n t (((bmu2MorEquiv _ _).symm βY).app n t)).mpr rfl
      have h2b := (bmu2_reindexHom_app φPQ hφ₁ hφ₂ αY n
        (((bmu2MorEquiv _ _).symm βY).app n t)).symm.trans
        ((congrArg (fun γ => ((bmu2MorEquiv _ _).symm γ).app n
          (((bmu2MorEquiv _ _).symm βY).app n t)) hφre).trans h2a)
      exact eq_of_heq <| (secCast_heq yObj _ _).symm.trans <| (heq_of_eq h2b).trans <|
        (secCast_heq yObj _ t).symm.trans (secCast_heq yObj _ _).symm
    have h12 := h1.trans h2'
    have happ_h : ∀ (q₁ q₂ : Z ⟶ QY.left) (eq : q₁ = q₂)
        (t₁ : yObj.sec (q₁ ≫ sY₁.left)) (t₂ : yObj.sec (q₂ ≫ sY₁.left)),
        t₁ ≍ t₂ → ((bmu2MorEquiv _ _).symm βY).app q₁ t₁ ≍
          ((bmu2MorEquiv _ _).symm βY).app q₂ t₂ := by
      rintro _ _ rfl _ _ ht; cases ht; rfl
    exact eq_of_heq <| (secCast_heq x₀ _ _).trans <|
      (happ_h (n ≫ (φPQ ≫ φQP).left) ((n ≫ φPQ.left) ≫ φQP.left)
        (Category.assoc n φPQ.left φQP.left).symm _ _
        ((secCast_heq yObj _ t).trans <| (secCast_heq yObj _ t).symm.trans <|
          (secCast_heq yObj _ _).symm.trans (secCast_heq yObj _ _).symm)).trans <|
      (secCast_heq x₀ _ _).symm.trans <| (heq_of_eq h12).trans <|
      (secCast_heq x₀ _ _).trans (secCast_heq x₀ _ _)
  have _ : IsIso φQP.left := ⟨φPQ.left, congrArg CommaMorphism.left hPQ_id,
    congrArg CommaMorphism.left hQP_id⟩
  have _ : IsFinite sY₁.left := hFinSY₁
  have hr₂_fac : r₂.left = φQP.left ≫ sY₁.left := (congrArg CommaMorphism.left hψ₁).symm
  have _ : IsFinite r₂.left := by rw [hr₂_fac]; infer_instance
  have _ : IsProper r₂.left := inferInstance
  have hSurjR₂ : Function.Surjective r₂.left.base := by
    have _ : Surjective sY₁.left := hSurjSY₁
    have h : Surjective r₂.left := by rw [hr₂_fac]; infer_instance
    exact h.surj
  obtain ⟨hFinPY, hT1PY⟩ := finite_and_t1_of_isFinite_over_C PY
  have hFinY : Finite Y.left := @Finite.of_surjective _ _ hFinPY _ hSurjR₂
  have hT1Y : T1Space Y.left := ⟨fun yPt => by
    obtain ⟨zPt, rfl⟩ := hSurjR₂ yPt
    have hcl : IsClosed ({zPt} : Set PY.left) := @isClosed_singleton _ _ hT1PY zPt
    simpa only [Set.image_singleton] using r₂.left.isClosedMap {zPt} hcl⟩
  -- Pick a `ℂ`-point `z₀ : ptC ⟶ PY` and set `y₀ := z₀ ≫ r₂ : ptC ⟶ Y`
  obtain ⟨z₀⟩ := exists_complex_point PY
  let y₀ : ptC ⟶ Y := z₀ ≫ r₂
  -- Step 3: Since `G = glScheme 1` is the spectrum of a domain and `Y` is finite `T₁`,
  -- the `G`-orbit morphism of `y₀` is constant: `actY.smul (𝟙 G) (πG ≫ y₀) = πG ≫ y₀`!
  let G : ComplexScheme := glScheme 1
  let πG : G ⟶ ptC := Over.homMk G.hom (Category.comp_id G.hom)
  let orb : G ⟶ Y := actY.smul (𝟙 G) (πG ≫ y₀)
  let e₁ : ptC ⟶ G := gmGroup.one (T := ptC)
  have he₁_orb : e₁ ≫ orb = y₀ := by
    refine (actY.map_smul e₁ (𝟙 gmGroup.carrier) (πG ≫ y₀)).trans ?_
    have he₁g : e₁ ≫ 𝟙 gmGroup.carrier = e₁ := Category.comp_id e₁
    have he₁π : e₁ ≫ πG = 𝟙 ptC := Over.OverMorphism.ext (Over.w e₁)
    rw [he₁g, ← Category.assoc e₁ πG y₀, he₁π, Category.id_comp]
    exact actY.one_smul y₀
  have horb_eq : orb = πG ≫ y₀ :=
    @orbit_eq_const_of_domain (glRing 1) _ _ gl1Ring_isDomain Y hFinY hT1Y y₀ e₁ orb he₁_orb
  -- Step 4: Trivialize `y₀* yObj` over `ptC = Spec ℂ` (every `μ₂`-torsor over `Spec ℂ` has a
  -- `ℂ`-point), hence `(πG ≫ y₀)* yObj ≅ trivTorsor G.left`.
  let F₀ : Mu2Torsor ptC.left := pullMu2 y₀.left yObj
  obtain ⟨TF₀, pTF, eTF, _, hFinTF, hSurjTF, _⟩ := global_mu2Torsor_rep ptC F₀
  let TF : ComplexScheme := Over.mk pTF
  have _ : IsFinite TF.hom := hFinTF
  have _ : Nonempty TF.left := ⟨(hSurjTF.surj basePt).choose⟩
  obtain ⟨secTF⟩ := exists_complex_point TF
  have hsecTF : secTF.left ≫ pTF = 𝟙 BaseScheme := Over.w secTF
  let s₀F : F₀.sec (𝟙 ptC.left) := resEq F₀ secTF.left hsecTF eTF
  let τG : Mu2Hom (trivTorsor G.left) (pullMu2 (πG ≫ y₀).left yObj) :=
    mu2HomOfSec (pullMu2 (πG ≫ y₀).left yObj)
      (resEq yObj πG.left (Category.id_comp (πG ≫ y₀).left).symm
        (secCast yObj (Category.id_comp y₀.left) s₀F))
  -- Step 5: Combine `eqv.equiv (𝟙 G) (πG ≫ y₀)` with `horb_eq` and `τG` to get a morphism
  -- `β : Mu2Hom (kummerTorsor G uId⁻¹) (trivTorsor G.left)` — impossible for the Kummer cover!
  let uId : Γ(G.left, ⊤)ˣ := gmPtsEquiv G (𝟙 G)
  let eqvH : Mu2Hom (pullMu2 (πG ≫ y₀).left yObj)
      (isomTorsor (kummerTorsor G uId⁻¹) (pullMu2 (πG ≫ y₀).left yObj)) :=
    (bmu2MorEquiv _ _).symm
      (letI := bmu2Groupoid G
       letI := bmu2Groupoid Y
       eqToHom (congrArg (fun k : G ⟶ Y => (bmu2Pull k).obj yObj) horb_eq.symm) ≫
         eqv.equiv (𝟙 G) (πG ≫ y₀))
  let compH : Mu2Hom (trivTorsor G.left)
      (isomTorsor (kummerTorsor G uId⁻¹) (trivTorsor G.left)) :=
    mu2HomComp (mu2HomComp τG eqvH) (kummerActMapHom (𝟙 G) (mu2HomInv τG))
  let β : Mu2Hom (pullMu2 (𝟙 G.left) (kummerTorsor G uId⁻¹))
      (pullMu2 (𝟙 G.left) (trivTorsor G.left)) :=
    (isomTorsorEquiv (kummerTorsor G uId⁻¹) (trivTorsor G.left) (𝟙 G.left)).symm
      (compH.app (𝟙 G.left) (mu2One G.left))
  exact no_kummer_triv_over_gm.false β
end
