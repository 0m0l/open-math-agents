import Mathlib

/-!
# H^{1,1}(X) in positive characteristic

Source: https://mathoverflow.net/questions/433178
Credit: @chenyangsu (following blueprint by @TeranUpchurch, note #2869415)

Let X be a smooth projective variety (of positive dimension) over an algebraically closed field k
of characteristic p > 0.
(1) Is h^{1,1}(X) = dim_k H^1(X, Omega_X) > 0?
(2) Is the natural logarithmic derivative map dlog : Pic(X) = H^1(X, O_X^*) -> H^1(X, Omega_X)
    non-zero?

Formalization notes:
- A smooth projective variety over k is modeled as an integral scheme X with a smooth morphism
  f : X -> Spec k that factors as a closed immersion into projective space Proj k[x_0, ..., x_n]
  over Spec k for some n : N.
- Positive dimension (0 < topologicalKrullDim X) is included since for a 0-dimensional point
  X = Spec k one has Omega_X = 0 and H^1(X, Omega_X) = 0 even over C.
- The sheaf of units O_X^* and the sheaf of relative Kahler differentials Omega_{X/k} are built
  as abelian sheaves on the Zariski site (Opens X, Opens.grothendieckTopology X) via sheafification
  (presheafToSheaf) of U |-> Additive (Gamma(X, U)^*) and U |-> KaehlerDifferential k Gamma(X, U),
  with the logarithmic derivative morphism u |-> u^{-1} • d u.
- Since H^1(X, Omega_{X/k}) is a k-vector space, dim_k H^1(X, Omega_{X/k}) > 0 is equivalent to
  Nontrivial (H1Omega f).
-/

namespace OMA.S_mo_433178

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

/-- Projective n-space over a field k, constructed as Proj k[x_0, ..., x_n]. -/
noncomputable def projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

/-- The canonical ring isomorphism from k to the degree-0 homogeneous part of k[x_0, ..., x_n]. -/
noncomputable def degreeZeroRingHom (k : Type u) [Field k] (n : ℕ) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
    k →+* ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  algebraMap k _

/-- The canonical structure morphism from projective n-space over k to Spec k. -/
noncomputable def projectiveSpaceStruct (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (.of k) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
    Spec.map (CommRingCat.ofHom (degreeZeroRingHom k n))

/-- A k-scheme f : X -> Spec k is projective if it admits a closed immersion over Spec k
into projective n-space for some n : N. -/
def IsProjective {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace k n),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceStruct k n = f

/-- The k-algebra structure ring homomorphism k -> Gamma(X, U) induced by f : X -> Spec k. -/
noncomputable def sectionRingHom {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (U : Opens X) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom

/-- Restriction of sections on X as a k-algebra homomorphism. -/
noncomputable def restrictionAlgHom {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    letI := (sectionRingHom f U.unop).toAlgebra
    letI := (sectionRingHom f V.unop).toAlgebra
    Γ(X, U.unop) →ₐ[k] Γ(X, V.unop) :=
  letI := (sectionRingHom f U.unop).toAlgebra
  letI := (sectionRingHom f V.unop).toAlgebra
  { (X.presheaf.map i).hom with
    commutes' := fun c => by
      change (X.presheaf.map i).hom
          (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.unop (by simp)).hom c) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V.unop (by simp)).hom c
      have h : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.unop (by simp) ≫ X.presheaf.map i =
          (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V.unop (by simp) := by
        simp only [Scheme.Hom.appLE, Category.assoc, ← Functor.map_comp]
        rfl
      simpa [Category.assoc] using congrArg (fun g => g.hom c) h }

/-- The induced additive map on relative Kahler differentials along a k-algebra homomorphism. -/
noncomputable def kaehlerAlgMap {k : Type u} [Field k] {A B : Type u}
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) :
    KaehlerDifferential k A →+ KaehlerDifferential k B :=
  letI : Algebra A B := φ.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  (KaehlerDifferential.map k k A B).toAddMonoidHom

/-- The presheaf of multiplicative units O_X^* on X, written additively in AddCommGrpCat. -/
noncomputable def unitsPresheaf (X : Scheme.{u}) :
    (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (Additive (Γ(X, U.unop)ˣ))
  map i := AddCommGrpCat.ofHom (MonoidHom.toAdditive (Units.map (X.presheaf.map i).hom.toMonoidHom))
  map_id U := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Additive.toMul.injective
    apply Units.ext
    change (X.presheaf.map (𝟙 U)).hom (Additive.toMul x).val = (Additive.toMul x).val
    rw [X.presheaf.map_id]
    rfl
  map_comp i j := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Additive.toMul.injective
    apply Units.ext
    change (X.presheaf.map (i ≫ j)).hom (Additive.toMul x).val =
      (X.presheaf.map j).hom ((X.presheaf.map i).hom (Additive.toMul x).val)
    rw [X.presheaf.map_comp]
    rfl

/-- The presheaf U |-> Omega_{Gamma(X, U)/k} of relative Kahler differentials on X. -/
noncomputable def kaehlerPresheaf {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U :=
    letI := (sectionRingHom f U.unop).toAlgebra
    AddCommGrpCat.of (KaehlerDifferential k Γ(X, U.unop))
  map {U V} i :=
    letI := (sectionRingHom f U.unop).toAlgebra
    letI := (sectionRingHom f V.unop).toAlgebra
    AddCommGrpCat.ofHom (kaehlerAlgMap (restrictionAlgHom f i))
  map_id U := by
    let _ : Algebra k Γ(X, U.unop) := (sectionRingHom f U.unop).toAlgebra
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro ω
    change kaehlerAlgMap (restrictionAlgHom f (𝟙 U)) ω = ω
    have hφ : restrictionAlgHom f (𝟙 U) = AlgHom.id k Γ(X, U.unop) := by
      ext a
      change (X.presheaf.map (𝟙 U)).hom a = a
      rw [X.presheaf.map_id]
      rfl
    rw [hφ]
    let _ : Algebra Γ(X, U.unop) Γ(X, U.unop) := (AlgHom.id k Γ(X, U.unop)).toRingHom.toAlgebra
    let _ : IsScalarTower k Γ(X, U.unop) Γ(X, U.unop) :=
      IsScalarTower.of_algebraMap_eq' (AlgHom.id k Γ(X, U.unop)).comp_algebraMap.symm
    have hL : KaehlerDifferential.map k k Γ(X, U.unop) Γ(X, U.unop) =
        LinearMap.id (R := Γ(X, U.unop)) (M := KaehlerDifferential k Γ(X, U.unop)) := by
      apply Derivation.liftKaehlerDifferential_unique
      ext a
      change KaehlerDifferential.map k k Γ(X, U.unop) Γ(X, U.unop)
          (KaehlerDifferential.D k Γ(X, U.unop) a) =
        KaehlerDifferential.D k Γ(X, U.unop) a
      rw [KaehlerDifferential.map_D]
      rfl
    exact congrArg (fun g => g ω) hL
  map_comp {U V W} i j := by
    let _ : Algebra k Γ(X, U.unop) := (sectionRingHom f U.unop).toAlgebra
    let _ : Algebra k Γ(X, V.unop) := (sectionRingHom f V.unop).toAlgebra
    let _ : Algebra k Γ(X, W.unop) := (sectionRingHom f W.unop).toAlgebra
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro ω
    change kaehlerAlgMap (restrictionAlgHom f (i ≫ j)) ω =
      kaehlerAlgMap (restrictionAlgHom f j) (kaehlerAlgMap (restrictionAlgHom f i) ω)
    have hcomp : restrictionAlgHom f (i ≫ j) =
        (restrictionAlgHom f j).comp (restrictionAlgHom f i) := by
      ext a
      change (X.presheaf.map (i ≫ j)).hom a = (X.presheaf.map j).hom ((X.presheaf.map i).hom a)
      rw [X.presheaf.map_comp]
      rfl
    rw [hcomp]
    let _ : Algebra Γ(X, U.unop) Γ(X, V.unop) := (restrictionAlgHom f i).toRingHom.toAlgebra
    let _ : Algebra Γ(X, V.unop) Γ(X, W.unop) := (restrictionAlgHom f j).toRingHom.toAlgebra
    let _ : Algebra Γ(X, U.unop) Γ(X, W.unop) :=
      ((restrictionAlgHom f j).comp (restrictionAlgHom f i)).toRingHom.toAlgebra
    let _ : IsScalarTower k Γ(X, U.unop) Γ(X, V.unop) :=
      IsScalarTower.of_algebraMap_eq' (restrictionAlgHom f i).comp_algebraMap.symm
    let _ : IsScalarTower k Γ(X, V.unop) Γ(X, W.unop) :=
      IsScalarTower.of_algebraMap_eq' (restrictionAlgHom f j).comp_algebraMap.symm
    let _ : IsScalarTower k Γ(X, U.unop) Γ(X, W.unop) :=
      IsScalarTower.of_algebraMap_eq'
        ((restrictionAlgHom f j).comp (restrictionAlgHom f i)).comp_algebraMap.symm
    let _ : IsScalarTower Γ(X, U.unop) Γ(X, V.unop) Γ(X, W.unop) :=
      IsScalarTower.of_algebraMap_eq' rfl
    let L1 : KaehlerDifferential k Γ(X, U.unop) →ₗ[Γ(X, U.unop)] KaehlerDifferential k Γ(X, W.unop) :=
      KaehlerDifferential.map k k Γ(X, U.unop) Γ(X, W.unop)
    let L2 : KaehlerDifferential k Γ(X, U.unop) →ₗ[Γ(X, U.unop)] KaehlerDifferential k Γ(X, W.unop) :=
      ((KaehlerDifferential.map k k Γ(X, V.unop) Γ(X, W.unop)).restrictScalars Γ(X, U.unop)).comp
        (KaehlerDifferential.map k k Γ(X, U.unop) Γ(X, V.unop))
    have hL : L1 = L2 := by
      apply Derivation.liftKaehlerDifferential_unique
      ext a
      change L1 (KaehlerDifferential.D k Γ(X, U.unop) a) =
        L2 (KaehlerDifferential.D k Γ(X, U.unop) a)
      simp [L1, L2, KaehlerDifferential.map_D]
      rfl
    exact congrArg (fun g => g ω) hL

/-- The logarithmic derivative homomorphism A^* -> Omega_{A/k}, u |-> u^{-1} • d u. -/
noncomputable def dlogMap {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] :
    Additive Aˣ →+ KaehlerDifferential k A where
  toFun u := ((Additive.toMul u)⁻¹ : Aˣ).val • KaehlerDifferential.D k A (Additive.toMul u).val
  map_zero' := by
    simp
  map_add' u v := by
    simp only [toMul_add, mul_inv, Units.val_mul, Derivation.leibniz, smul_add, smul_smul]
    have h1 : ((Additive.toMul u)⁻¹ : Aˣ).val * ((Additive.toMul v)⁻¹ : Aˣ).val *
        (Additive.toMul u).val = ((Additive.toMul v)⁻¹ : Aˣ).val := by
      rw [mul_comm ((Additive.toMul u)⁻¹ : Aˣ).val, mul_assoc, Units.inv_mul, mul_one]
    have h2 : ((Additive.toMul u)⁻¹ : Aˣ).val * ((Additive.toMul v)⁻¹ : Aˣ).val *
        (Additive.toMul v).val = ((Additive.toMul u)⁻¹ : Aˣ).val := by
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [h1, h2, add_comm]

/-- The presheaf morphism dlog : O_X^* -> Omega^{pre}_{X/k}. -/
noncomputable def dlogPresheafHom {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : unitsPresheaf X ⟶ kaehlerPresheaf f where
  app U :=
    letI := (sectionRingHom f U.unop).toAlgebra
    AddCommGrpCat.ofHom (dlogMap (k := k) (A := Γ(X, U.unop)))
  naturality {U V} i := by
    let _ : Algebra k Γ(X, U.unop) := (sectionRingHom f U.unop).toAlgebra
    let _ : Algebra k Γ(X, V.unop) := (sectionRingHom f V.unop).toAlgebra
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro u
    change dlogMap (Additive.ofMul (Units.map (X.presheaf.map i).hom.toMonoidHom (Additive.toMul u))) =
      kaehlerAlgMap (restrictionAlgHom f i) (dlogMap u)
    dsimp only [dlogMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, kaehlerAlgMap]
    let _ : Algebra Γ(X, U.unop) Γ(X, V.unop) := (restrictionAlgHom f i).toRingHom.toAlgebra
    let _ : IsScalarTower k Γ(X, U.unop) Γ(X, V.unop) :=
      IsScalarTower.of_algebraMap_eq' (restrictionAlgHom f i).comp_algebraMap.symm
    change ((Units.map (X.presheaf.map i).hom.toMonoidHom (Additive.toMul u))⁻¹ : Γ(X, V.unop)ˣ).val •
        KaehlerDifferential.D k Γ(X, V.unop)
          ((Units.map (X.presheaf.map i).hom.toMonoidHom (Additive.toMul u)) : Γ(X, V.unop)ˣ).val =
      KaehlerDifferential.map k k Γ(X, U.unop) Γ(X, V.unop)
        (((Additive.toMul u)⁻¹ : Γ(X, U.unop)ˣ).val •
          KaehlerDifferential.D k Γ(X, U.unop) (Additive.toMul u).val)
    rw [map_smul, KaehlerDifferential.map_D]
    rfl

/-- The abelian sheaf of units O_X^* on the Zariski site of X. -/
noncomputable def unitsSheaf (X : Scheme.{u}) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (unitsPresheaf X)

/-- The abelian sheaf of relative Kahler differentials Omega_{X/k} on the Zariski site of X. -/
noncomputable def omegaSheaf {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (kaehlerPresheaf f)

/-- The sheaf morphism dlog : O_X^* -> Omega_{X/k} obtained by sheafifying dlogPresheafHom. -/
noncomputable def dlogSheafHom {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : unitsSheaf X ⟶ omegaSheaf f :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map (dlogPresheafHom f)

/-- The first sheaf cohomology group H^1(X, O_X^*) = Pic(X). -/
noncomputable abbrev H1Units (X : Scheme.{u}) : Type u :=
  letI : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    hasExt_of_enoughInjectives _
  Sheaf.H (unitsSheaf X) 1

/-- The first sheaf cohomology group H^1(X, Omega_{X/k}) = H^{1,1}(X). -/
noncomputable abbrev H1Omega {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : Type u :=
  letI : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    hasExt_of_enoughInjectives _
  Sheaf.H (omegaSheaf f) 1

/-- The natural map dlog : Pic(X) = H^1(X, O_X^*) -> H^1(X, Omega_{X/k}) induced on H^1. -/
noncomputable def dlogH1 {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : H1Units X →+ H1Omega f :=
  letI : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    hasExt_of_enoughInjectives _
  Sheaf.H.map (dlogSheafHom f) 1

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
      (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
      [IsIntegral X] [Smooth f],
      IsProjective f → 0 < topologicalKrullDim X →
        Nontrivial (H1Omega f) ∧ dlogH1 f ≠ 0 := by
  sorry

end OMA.S_mo_433178
