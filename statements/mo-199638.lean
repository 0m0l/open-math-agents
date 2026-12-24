import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.FieldTheory.KrullTopology
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Local duality for abelian varieties

Source: https://mathoverflow.net/questions/199638

Let `A` be an abelian variety over a `p`-adic field `K` (a finite extension of `ℚ_[p]`), modeled as
a proper, geometrically integral group scheme over `Spec K` (automatically smooth over `K`, and
commutative by `AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`). Let `I` be
the inertia subgroup of the absolute Galois group `Gal(ℚ̄_p / K)`, so that the unramified Galois
group `Gal(ℚ̄_p / K) ⧸ I` is topologically isomorphic to `ZHat`. In the abelian category of discrete
continuous `ZHat`-modules (as in Milne, *Arithmetic Duality Theorems*, Chapter I), Yoneda
composition of `Ext`-groups together with the invariant isomorphism
`H²(ZHat, ℤ) = Ext²_{ZHat}(ℤ, ℤ) ≃+ ℚ ⧸ ℤ` defines the pairing
`Hⁿ(ZHat, A^I) × Ext^{2-n}_{ZHat}(A^I, ℤ) → ℚ ⧸ ℤ`
for `0 ≤ n ≤ 2`. The question asks whether this pairing is non-degenerate.
-/

namespace OMA.S_mo_199638

open AlgebraicGeometry CategoryTheory
open scoped MonObj

/-- The profinite completion `ZHat = lim_{← N} (ℤ ⧸ Nℤ)` of `ℤ`. -/
def ZHat : Type :=
  { z : ∀ N : ℕ+, ZMod N //
    ∀ (M N : ℕ+) (h : (M : ℕ) ∣ (N : ℕ)), ZMod.castHom h (ZMod M) (z N) = z M }

instance instTopologicalSpaceZHat : TopologicalSpace ZHat :=
  letI : ∀ N : ℕ+, TopologicalSpace (ZMod N) := fun _ => ⊥
  instTopologicalSpaceSubtype

instance instAddCommGroupZHat : AddCommGroup ZHat where
  zero := ⟨0, fun _ _ _ => map_zero _⟩
  add z₁ z₂ := ⟨z₁.1 + z₂.1, fun M N h =>
    (map_add (ZMod.castHom h (ZMod M)) (z₁.1 N) (z₂.1 N)).trans
      (congrArg₂ (· + ·) (z₁.2 M N h) (z₂.2 M N h))⟩
  neg z := ⟨-z.1, fun M N h =>
    (map_neg (ZMod.castHom h (ZMod M)) (z.1 N)).trans (congrArg Neg.neg (z.2 M N h))⟩
  sub z₁ z₂ := ⟨z₁.1 - z₂.1, fun M N h =>
    (map_sub (ZMod.castHom h (ZMod M)) (z₁.1 N) (z₂.1 N)).trans
      (congrArg₂ (· - ·) (z₁.2 M N h) (z₂.2 M N h))⟩
  nsmul n z := ⟨n • z.1, fun M N h =>
    (map_nsmul (ZMod.castHom h (ZMod M)) n (z.1 N)).trans (congrArg (n • ·) (z.2 M N h))⟩
  zsmul n z := ⟨n • z.1, fun M N h =>
    (map_zsmul (ZMod.castHom h (ZMod M)) n (z.1 N)).trans (congrArg (n • ·) (z.2 M N h))⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  nsmul_zero a := Subtype.ext (zero_nsmul a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' a := Subtype.ext (zero_zsmul a.1)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)

instance instTopologicalSpaceMultZHat : TopologicalSpace (Multiplicative ZHat) :=
  instTopologicalSpaceZHat

/-- Object property on `ℤ`-linear representations of `ZHat` cutting out the discrete continuous
`ZHat`-modules (every element has open stabilizer in `ZHat`). -/
def isDiscreteZHatMod : ObjectProperty (Rep.{0} ℤ (Multiplicative ZHat)) :=
  fun M => ∀ m : M.V, IsOpen {g : Multiplicative ZHat | M.ρ g m = m}

/-- The category of discrete continuous `ZHat`-modules. -/
abbrev DiscreteZHatMod : Type 1 :=
  isDiscreteZHatMod.FullSubcategory

/-- An abelian group equipped with the trivial `ZHat`-action as a discrete `ZHat`-module. -/
abbrev trivialZHatMod (M : Type) [AddCommGroup M] : DiscreteZHatMod :=
  ⟨Rep.trivial ℤ (Multiplicative ZHat) M,
    fun _ => (Set.eq_univ_of_forall fun _ => rfl).symm ▸ isOpen_univ⟩

/-- The trivial discrete `ZHat`-module `ℤ`. -/
abbrev trivialZ : DiscreteZHatMod :=
  trivialZHatMod ℤ

/-- The quotient group `ℚ ⧸ ℤ`. -/
abbrev QModZ : Type :=
  ℚ ⧸ (Int.castAddHom ℚ).range

/-- The Yoneda pairing `Hⁿ(ZHat, M) × Ext^{2-n}_{ZHat}(M, ℤ) → ℚ ⧸ ℤ` in the abelian category
`DiscreteZHatMod` (for `0 ≤ n ≤ 2`), where `Hⁿ(ZHat, M) = Extⁿ_{ZHat}(ℤ, M)`. -/
noncomputable def yonedaPairing
    [isDiscreteZHatMod.ContainsZero]
    [isDiscreteZHatMod.IsClosedUnderKernels]
    [isDiscreteZHatMod.IsClosedUnderCokernels]
    [isDiscreteZHatMod.IsClosedUnderFiniteProducts]
    (M : DiscreteZHatMod)
    (inv :
      letI : HasExt.{1} DiscreteZHatMod := HasExt.standard DiscreteZHatMod
      Abelian.Ext.{1} trivialZ trivialZ 2 ≃+ QModZ)
    (n : ℕ) (hn : n ≤ 2) :
    letI : HasExt.{1} DiscreteZHatMod := HasExt.standard DiscreteZHatMod
    Abelian.Ext.{1} trivialZ M n → Abelian.Ext.{1} M trivialZ (2 - n) → QModZ :=
  letI : HasExt.{1} DiscreteZHatMod := HasExt.standard DiscreteZHatMod
  fun α β => inv (α.comp β (Nat.add_sub_of_le hn))

/-- A pairing `A × B → C` is non-degenerate if both its left and right kernels are trivial. -/
def IsNondegeneratePairing {A B C : Type*} [Zero A] [Zero B] [Zero C]
    (P : A → B → C) : Prop :=
  (∀ a : A, (∀ b : B, P a b = 0) → a = 0) ∧
    (∀ b : B, (∀ a : A, P a b = 0) → b = 0)

/-- The absolute Galois group `Gal(ℚ̄_p / K)` of a `p`-adic field `K ⊆ ℚ̄_p`. -/
abbrev AbsGal {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) : Type :=
  PadicAlgCl p ≃ₐ[K] PadicAlgCl p

/-- Carrier of the inertia subgroup `I_K ⊆ Gal(ℚ̄_p / K)`: automorphisms acting trivially on the
residue field of the valuation ring `{x ∈ ℚ̄_p | ‖x‖ ≤ 1}`. -/
def inertiaSet {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Set (AbsGal K) :=
  {g : AbsGal K | ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1}

/-- `Spec ℚ̄_p` as a scheme over `Spec K`. -/
noncomputable def algClOver {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) : Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (PadicAlgCl p))))

/-- Automorphism of `Spec ℚ̄_p` over `Spec K` induced by `g ∈ Gal(ℚ̄_p / K)`. -/
noncomputable def algClOverMap {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (g : AbsGal K) :
    algClOver K ⟶ algClOver K :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom))
    ((Spec.map_comp (CommRingCat.ofHom (algebraMap K (PadicAlgCl p)))
        (CommRingCat.ofHom g.toRingHom)).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext g.commutes))))

/-- Additive abelian group of `ℚ̄_p`-rational points `A(ℚ̄_p)` of an abelian variety `A`
over `K`. -/
abbrev AbVarPoints {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (A : Over (Spec (CommRingCat.of K))) : Type :=
  Additive (algClOver K ⟶ A)

noncomputable instance instAddCommGroupAbVarPoints {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (A : Over (Spec (CommRingCat.of K)))
    [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A] :
    AddCommGroup (AbVarPoints K A) :=
  letI : IsCommMonObj A := isCommMonObj_of_isProper_of_geometricallyIntegral A
  inferInstance

/-- Left action of `g ∈ Gal(ℚ̄_p / K)` on the abelian group `A(ℚ̄_p)`. -/
noncomputable def galAbVarMap {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (A : Over (Spec (CommRingCat.of K)))
    [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A]
    (g : AbsGal K) :
    AbVarPoints K A →+ AbVarPoints K A :=
  letI : IsCommMonObj A := isCommMonObj_of_isProper_of_geometricallyIntegral A
  { toFun := fun P => Additive.ofMul (algClOverMap K g ≫ Additive.toMul P)
    map_zero' := MonObj.comp_one (algClOverMap K g)
    map_add' := fun P Q =>
      MonObj.comp_mul (algClOverMap K g) (Additive.toMul P) (Additive.toMul Q) }

/-- The subgroup `A(ℚ̄_p)^I` of inertia-invariant points of `A(ℚ̄_p)`. -/
def inertiaInvariants {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (A : Over (Spec (CommRingCat.of K)))
    [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A]
    (I : Subgroup (AbsGal K)) :
    AddSubgroup (AbVarPoints K A) where
  carrier := {P | ∀ g ∈ I, galAbVarMap K A g P = P}
  zero_mem' g _ := map_zero (galAbVarMap K A g)
  add_mem' {P Q} hP hQ g hg :=
    (map_add (galAbVarMap K A g) P Q).trans (congrArg₂ (· + ·) (hP g hg) (hQ g hg))
  neg_mem' {P} hP g hg :=
    (map_neg (galAbVarMap K A g) P).trans (congrArg Neg.neg (hP g hg))

/-- Action of a quotient element `q ∈ Gal(ℚ̄_p / K) ⧸ I` on `A(ℚ̄_p)^I`. -/
noncomputable def unramifiedGalAction {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (A : Over (Spec (CommRingCat.of K)))
    [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A]
    (I : Subgroup (AbsGal K)) [hN : I.Normal]
    (q : AbsGal K ⧸ I) (P : inertiaInvariants K A I) :
    inertiaInvariants K A I :=
  let hmul : ∀ (g₁ g₂ : AbsGal K) (Q : AbVarPoints K A),
      galAbVarMap K A (g₁ * g₂) Q = galAbVarMap K A g₁ (galAbVarMap K A g₂ Q) :=
    fun g₁ g₂ Q =>
      (congrArg (fun f => Additive.ofMul (f ≫ Additive.toMul Q))
        (Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom g₂.toRingHom)
          (CommRingCat.ofHom g₁.toRingHom)))).trans
        (Category.assoc (algClOverMap K g₁) (algClOverMap K g₂) (Additive.toMul Q))
  Quotient.liftOn' q
    (fun g => ⟨galAbVarMap K A g P.1, fun i hi =>
      (hmul i g P.1).symm.trans
        ((congrArg (fun k => galAbVarMap K A k P.1)
            ((one_mul (i * g)).symm.trans
              ((congrArg (· * (i * g)) (mul_inv_cancel g).symm).trans
                ((mul_assoc g g⁻¹ (i * g)).trans
                  (congrArg (g * ·) (mul_assoc g⁻¹ i g).symm))))).trans
          ((hmul g (g⁻¹ * i * g) P.1).trans
            (congrArg (galAbVarMap K A g) (P.2 (g⁻¹ * i * g) (hN.conj_mem' i hi g)))))⟩)
    (fun g₁ g₂ hrel => Subtype.ext
      (let hmem : g₁⁻¹ * g₂ ∈ I := QuotientGroup.leftRel_apply.mp hrel
       ((congrArg (fun k => galAbVarMap K A k P.1)
          ((mul_assoc g₁ g₁⁻¹ g₂).symm.trans
            ((congrArg (· * g₂) (mul_inv_cancel g₁)).trans (one_mul g₂))).symm).trans
        ((hmul g₁ (g₁⁻¹ * g₂) P.1).trans
          (congrArg (galAbVarMap K A g₁) (P.2 (g₁⁻¹ * g₂) hmem)))).symm))

/-- `ℤ`-linear endomorphism of `A(ℚ̄_p)^I` induced by `q ∈ Gal(ℚ̄_p / K) ⧸ I`. -/
noncomputable def unramifiedGalLinear {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (A : Over (Spec (CommRingCat.of K)))
    [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A]
    (I : Subgroup (AbsGal K)) [I.Normal]
    (q : AbsGal K ⧸ I) :
    inertiaInvariants K A I →ₗ[ℤ] inertiaInvariants K A I :=
  AddMonoidHom.toIntLinearMap
    { toFun := unramifiedGalAction K A I q
      map_zero' := Quotient.inductionOn' q fun g => Subtype.ext (map_zero (galAbVarMap K A g))
      map_add' := fun P Q => Quotient.inductionOn' q fun g =>
        Subtype.ext (map_add (galAbVarMap K A g) P.1 Q.1) }

/-- The `ZHat`-representation on `A(ℚ̄_p)^I` induced by a topological group isomorphism
`φ : ZHat ≃ₜ* Gal(ℚ̄_p / K) ⧸ I`. -/
noncomputable def inertiaFixedRep {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (A : Over (Spec (CommRingCat.of K)))
    [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A]
    (I : Subgroup (AbsGal K)) [I.Normal]
    (φ : Multiplicative ZHat ≃ₜ* (AbsGal K ⧸ I)) :
    Rep.{0} ℤ (Multiplicative ZHat) :=
  Rep.of
    { toFun := fun z => unramifiedGalLinear K A I (φ z)
      map_one' := LinearMap.ext fun P => Subtype.ext
        ((congrArg (fun q => (unramifiedGalAction K A I q P).1) (map_one φ)).trans
          ((congrArg (fun f => Additive.ofMul (f ≫ Additive.toMul P.1))
              (Over.OverMorphism.ext (Spec.map_id (CommRingCat.of (PadicAlgCl p))))).trans
            (Category.id_comp (Additive.toMul P.1))))
      map_mul' := fun z₁ z₂ => LinearMap.ext fun P => Subtype.ext
        ((congrArg (fun q => (unramifiedGalAction K A I q P).1) (map_mul φ z₁ z₂)).trans
          (Quotient.inductionOn₂' (φ z₁) (φ z₂) (fun g₁ g₂ =>
            (congrArg (fun f => Additive.ofMul (f ≫ Additive.toMul P.1))
              (Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom g₂.toRingHom)
                (CommRingCat.ofHom g₁.toRingHom)))).trans
              (Category.assoc (algClOverMap K g₁) (algClOverMap K g₂) (Additive.toMul P.1))))) }

theorem main :
    ∀ (hZ : isDiscreteZHatMod.ContainsZero)
      (hK : isDiscreteZHatMod.IsClosedUnderKernels)
      (hC : isDiscreteZHatMod.IsClosedUnderCokernels)
      (hP : isDiscreteZHatMod.IsClosedUnderFiniteProducts)
      (inv :
        letI : HasExt.{1} DiscreteZHatMod := HasExt.standard DiscreteZHatMod
        Abelian.Ext.{1} trivialZ trivialZ 2 ≃+ QModZ)
      (p : ℕ) [Fact p.Prime]
      (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
      (I : Subgroup (AbsGal K)),
      (I : Set (AbsGal K)) = inertiaSet K →
      ∀ (hN : I.Normal)
        (φ : Multiplicative ZHat ≃ₜ* (AbsGal K ⧸ I))
        (A : Over (Spec (CommRingCat.of K)))
        [IsProper A.hom] [GeometricallyIntegral A.hom] [GrpObj A]
        (hD : isDiscreteZHatMod (inertiaFixedRep K A I φ))
        (n : ℕ) (hn : n ≤ 2),
        IsNondegeneratePairing (yonedaPairing ⟨inertiaFixedRep K A I φ, hD⟩ inv n hn) := by
  sorry

end OMA.S_mo_199638
