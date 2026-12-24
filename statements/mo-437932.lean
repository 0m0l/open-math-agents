/-
Representability of the sheaf Hom(G, SL_2)

Source: https://mathoverflow.net/questions/437932

Let p be a prime number, T the site of Q_p-rigid analytic spaces, and G a topological group.
Consider the functor Hom(G, SL_2) associating to each Q_p-affinoid space Sp(A) the set of
continuous group homomorphisms G -> SL_2(A), where SL_2(A) carries the topology induced by the
affinoid topology on A. We ask whether there is an obstruction to the representability of
Hom(G, SL_2) by a Q_p-rigid analytic space when G is infinite and profinite, specifically for
the absolute Galois group Gal(Qbar / Q) of the rationals (with its Krull topology): for every
prime p, Hom(Gal(Qbar / Q), SL_2) is not representable by a Q_p-rigid analytic space.
-/
import Mathlib

namespace OMA.S_mo_437932

open Filter Matrix
open scoped Topology

/-- A formal power series over `ℚ_[p]` in `n` variables is strictly convergent (belongs to the
free Tate algebra `ℚ_[p]⟨X₁, ..., Xₙ⟩`) if its coefficients tend to `0` along the cofinite
filter. -/
def IsStrictlyConvergent (p n : ℕ) [Fact p.Prime]
    (f : MvPowerSeries (Fin n) ℚ_[p]) : Prop :=
  Tendsto (fun s : Fin n →₀ ℕ => ‖MvPowerSeries.coeff s f‖) cofinite (𝓝 0)

/-- A topological `ℚ_[p]`-algebra `A` is a `ℚ_[p]`-affinoid algebra if it is a Hausdorff
topological ring admitting a surjective `ℚ_[p]`-algebra homomorphism from a free Tate algebra
`T = ℚ_[p]⟨X₁, ..., Xₙ⟩` carrying the open Gauss-norm balls around `0` to an open neighborhood
basis of `0` in `A`. -/
def IsAffinoidAlgebra (p : ℕ) [Fact p.Prime] (A : Type)
    [CommRing A] [Algebra ℚ_[p] A] [TopologicalSpace A] : Prop :=
  IsTopologicalRing A ∧ T2Space A ∧
    ∃ (n : ℕ) (T : Subalgebra ℚ_[p] (MvPowerSeries (Fin n) ℚ_[p])) (π : T →ₐ[ℚ_[p]] A),
      (∀ f, f ∈ T ↔ IsStrictlyConvergent p n f) ∧
      Function.Surjective π ∧
      (∀ r : ℝ, 0 < r →
        IsOpen (π '' {f : T | ∀ s : Fin n →₀ ℕ, ‖MvPowerSeries.coeff s f.1‖ < r})) ∧
      (∀ U : Set A, IsOpen U → (0 : A) ∈ U →
        ∃ r : ℝ, 0 < r ∧
          π '' {f : T | ∀ s : Fin n →₀ ℕ, ‖MvPowerSeries.coeff s f.1‖ < r} ⊆ U)

/-- Bundled `ℚ_[p]`-affinoid algebra. -/
structure AffinoidAlg (p : ℕ) [Fact p.Prime] where
  carrier : Type
  [commRing : CommRing carrier]
  [algebra : Algebra ℚ_[p] carrier]
  [topSpace : TopologicalSpace carrier]
  isAffinoid : IsAffinoidAlgebra p carrier

instance {p : ℕ} [Fact p.Prime] (A : AffinoidAlg p) : CommRing A.carrier := A.commRing
instance {p : ℕ} [Fact p.Prime] (A : AffinoidAlg p) : Algebra ℚ_[p] A.carrier := A.algebra
instance {p : ℕ} [Fact p.Prime] (A : AffinoidAlg p) : TopologicalSpace A.carrier := A.topSpace

/-- Continuous `ℚ_[p]`-algebra homomorphism between `ℚ_[p]`-affinoid algebras. -/
structure AffinoidHom {p : ℕ} [Fact p.Prime] (A B : AffinoidAlg p) where
  toAlgHom : A.carrier →ₐ[ℚ_[p]] B.carrier
  continuous_toFun : Continuous toAlgHom

/-- Maximal ideal spectrum `Sp(A)` of a `ℚ_[p]`-affinoid algebra `A`. -/
def MaxSpec {p : ℕ} [Fact p.Prime] (A : AffinoidAlg p) : Type :=
  { m : Ideal A.carrier // m.IsMaximal }

/-- The induced map `Sp(B) → Sp(A)` of an affinoid morphism `φ : A → B` factors through `U`. -/
def MapsInto {p : ℕ} [Fact p.Prime] {A B : AffinoidAlg p}
    (φ : AffinoidHom A B) (U : Set (MaxSpec A)) : Prop :=
  ∀ m : MaxSpec B, ∃ x ∈ U, x.1 = Ideal.comap φ.toAlgHom.toRingHom m.1

/-- Universal property characterizing an affinoid subdomain `U ⊆ Sp(A)` represented by
`ι : A → B` (Bosch-Guntzer-Remmert, Section 7.2.2, Definition 1). -/
def IsAffinoidSubdomainMap {p : ℕ} [Fact p.Prime] {A B : AffinoidAlg p}
    (U : Set (MaxSpec A)) (ι : AffinoidHom A B) : Prop :=
  MapsInto ι U ∧
    ∀ (C : AffinoidAlg p) (φ : AffinoidHom A C), MapsInto φ U →
      ∃! ψ : AffinoidHom B C, ψ.toAlgHom.comp ι.toAlgHom = φ.toAlgHom

/-- A subset `U ⊆ Sp(A)` is an affinoid subdomain if it is represented by some `ι : A → B`. -/
def IsAffinoidSubdomain {p : ℕ} [Fact p.Prime] (A : AffinoidAlg p)
    (U : Set (MaxSpec A)) : Prop :=
  ∃ (B : AffinoidAlg p) (ι : AffinoidHom A B), IsAffinoidSubdomainMap U ι

/-- Test-affinoid finite-subdomain refinement condition for the strong Grothendieck topology on
`Sp(A)` (Bosch-Guntzer-Remmert, Section 9.1.4, Proposition 2). -/
def HasFiniteSubdomainRefinement {p : ℕ} [Fact p.Prime] (A : AffinoidAlg p)
    (U : Set (MaxSpec A)) (𝒰 : Set (Set (MaxSpec A))) : Prop :=
  ∀ (C : AffinoidAlg p) (φ : AffinoidHom A C), MapsInto φ U →
    ∃ ℱ : Finset (Set (MaxSpec C)),
      (⋃ V ∈ (ℱ : Set (Set (MaxSpec C))), V) = Set.univ ∧
      (∀ V ∈ ℱ, IsAffinoidSubdomain C V) ∧
      (∀ V ∈ ℱ, ∃ W ∈ 𝒰,
        ∀ m ∈ V, ∃ x ∈ W, x.1 = Ideal.comap φ.toAlgHom.toRingHom m.1)

/-- Admissible open subsets of `Sp(A)` in the strong Grothendieck topology. -/
def IsStrongAdmOpen {p : ℕ} [Fact p.Prime] (A : AffinoidAlg p)
    (U : Set (MaxSpec A)) : Prop :=
  ∃ 𝒲 : Set (Set (MaxSpec A)),
    Set.sUnion 𝒲 = U ∧
    (∀ W ∈ 𝒲, IsAffinoidSubdomain A W) ∧
    HasFiniteSubdomainRefinement A U 𝒲

/-- Admissible coverings in the strong Grothendieck topology on `Sp(A)`. -/
def IsStrongAdmCover {p : ℕ} [Fact p.Prime] (A : AffinoidAlg p)
    (U : Set (MaxSpec A)) (𝒰 : Set (Set (MaxSpec A))) : Prop :=
  IsStrongAdmOpen A U ∧
    (∀ V ∈ 𝒰, IsStrongAdmOpen A V) ∧
    Set.sUnion 𝒰 = U ∧
    HasFiniteSubdomainRefinement A U 𝒰

/-- Locally `G`-ringed `ℚ_[p]`-space (a set equipped with a Grothendieck topology and a sheaf of
`ℚ_[p]`-algebras with local stalks). -/
structure LocallyGRingedSpace (p : ℕ) [Fact p.Prime] where
  carrier : Type
  isAdmOpen : Set carrier → Prop
  isAdmCover : Set carrier → Set (Set carrier) → Prop
  isAdmOpen_empty : isAdmOpen ∅
  isAdmOpen_univ : isAdmOpen Set.univ
  isAdmOpen_inter : ∀ {U V}, isAdmOpen U → isAdmOpen V → isAdmOpen (U ∩ V)
  isAdmCover_empty : isAdmCover ∅ ∅
  isAdmCover_mem : ∀ {U 𝒰}, isAdmCover U 𝒰 → ∀ V ∈ 𝒰, isAdmOpen V
  isAdmCover_sUnion : ∀ {U 𝒰}, isAdmCover U 𝒰 → Set.sUnion 𝒰 = U
  isAdmCover_singleton : ∀ {U}, isAdmOpen U → isAdmCover U {U}
  isAdmCover_inter : ∀ {U V 𝒰}, isAdmOpen U → isAdmOpen V → isAdmCover U 𝒰 →
    isAdmCover (U ∩ V) ((fun W => W ∩ V) '' 𝒰)
  isAdmCover_refine : ∀ {U 𝒰 𝒱}, isAdmOpen U → isAdmCover U 𝒰 →
    (∀ V ∈ 𝒱, isAdmOpen V) → Set.sUnion 𝒱 = U → (∀ W ∈ 𝒰, ∃ V ∈ 𝒱, W ⊆ V) →
    isAdmCover U 𝒱
  isAdmCover_trans : ∀ {U 𝒰} (𝒱 : Set carrier → Set (Set carrier)),
    isAdmCover U 𝒰 → (∀ V ∈ 𝒰, isAdmCover V (𝒱 V)) →
    isAdmCover U (⋃ V ∈ 𝒰, 𝒱 V)
  obj : ∀ U, isAdmOpen U → Type
  [objCommRing : ∀ U hU, CommRing (obj U hU)]
  [objAlgebra : ∀ U hU, Algebra ℚ_[p] (obj U hU)]
  res : ∀ {U V} (hU : isAdmOpen U) (hV : isAdmOpen V), V ⊆ U →
    obj U hU →ₐ[ℚ_[p]] obj V hV
  res_id : ∀ U hU, res hU hU (Set.Subset.refl U) = AlgHom.id ℚ_[p] (obj U hU)
  res_comp : ∀ {U V W} (hU : isAdmOpen U) (hV : isAdmOpen V) (hW : isAdmOpen W)
    (hWV : W ⊆ V) (hVU : V ⊆ U),
    (res hV hW hWV).comp (res hU hV hVU) = res hU hW (hWV.trans hVU)
  isSheaf : ∀ {U 𝒰} (hU : isAdmOpen U) (h𝒰 : isAdmCover U 𝒰)
    (s : ∀ V (hV : V ∈ 𝒰), obj V (isAdmCover_mem h𝒰 V hV)),
    (∀ V₁ (hV₁ : V₁ ∈ 𝒰) V₂ (hV₂ : V₂ ∈ 𝒰),
      res (isAdmCover_mem h𝒰 V₁ hV₁)
        (isAdmOpen_inter (isAdmCover_mem h𝒰 V₁ hV₁) (isAdmCover_mem h𝒰 V₂ hV₂))
        Set.inter_subset_left (s V₁ hV₁) =
      res (isAdmCover_mem h𝒰 V₂ hV₂)
        (isAdmOpen_inter (isAdmCover_mem h𝒰 V₁ hV₁) (isAdmCover_mem h𝒰 V₂ hV₂))
        Set.inter_subset_right (s V₂ hV₂)) →
    ∃! t : obj U hU, ∀ V (hV : V ∈ 𝒰),
      res hU (isAdmCover_mem h𝒰 V hV)
        ((Set.subset_sUnion_of_mem hV).trans (Eq.subset (isAdmCover_sUnion h𝒰))) t = s V hV
  stalk_nontrivial : ∀ (x : carrier) {U} (hU : isAdmOpen U),
    x ∈ U → (1 : obj U hU) ≠ 0
  stalk_local : ∀ (x : carrier) {U} (hU : isAdmOpen U), x ∈ U → ∀ f : obj U hU,
    (∃ V, ∃ hV : isAdmOpen V, x ∈ V ∧ ∃ hVU : V ⊆ U, IsUnit (res hU hV hVU f)) ∨
    (∃ V, ∃ hV : isAdmOpen V, x ∈ V ∧ ∃ hVU : V ⊆ U, IsUnit (res hU hV hVU (1 - f)))

instance {p : ℕ} [Fact p.Prime] (X : LocallyGRingedSpace p) (U : Set X.carrier)
    (hU : X.isAdmOpen U) : CommRing (X.obj U hU) := X.objCommRing U hU

instance {p : ℕ} [Fact p.Prime] (X : LocallyGRingedSpace p) (U : Set X.carrier)
    (hU : X.isAdmOpen U) : Algebra ℚ_[p] (X.obj U hU) := X.objAlgebra U hU

/-- Morphism of locally `G`-ringed `ℚ_[p]`-spaces (continuous for the Grothendieck topology and
inducing local ring homomorphisms on all stalks). -/
structure LGRSHom {p : ℕ} [Fact p.Prime] (Y X : LocallyGRingedSpace p) where
  base : Y.carrier → X.carrier
  preimage_admOpen : ∀ {U}, X.isAdmOpen U → Y.isAdmOpen (base ⁻¹' U)
  preimage_admCover : ∀ {U 𝒰}, X.isAdmCover U 𝒰 →
    Y.isAdmCover (base ⁻¹' U) ((Set.preimage base) '' 𝒰)
  app : ∀ U (hU : X.isAdmOpen U),
    X.obj U hU →ₐ[ℚ_[p]] Y.obj (base ⁻¹' U) (preimage_admOpen hU)
  naturality : ∀ {U V} (hU : X.isAdmOpen U) (hV : X.isAdmOpen V) (hVU : V ⊆ U),
    (Y.res (preimage_admOpen hU) (preimage_admOpen hV) (Set.preimage_mono hVU)).comp
      (app U hU) =
    (app V hV).comp (X.res hU hV hVU)
  stalk_isLocalHom : ∀ (y : Y.carrier) {U} (hU : X.isAdmOpen U),
    base y ∈ U → ∀ f : X.obj U hU,
    (∃ W, ∃ hW : Y.isAdmOpen W, y ∈ W ∧ ∃ hWU : W ⊆ base ⁻¹' U,
      IsUnit (Y.res (preimage_admOpen hU) hW hWU (app U hU f))) →
    (∃ V, ∃ hV : X.isAdmOpen V, base y ∈ V ∧ ∃ hVU : V ⊆ U,
      IsUnit (X.res hU hV hVU f))

/-- The morphism `h : Z → X` is the composition `f ∘ g` of `g : Z → Y` and `f : Y → X`. -/
def IsLGRSComp {p : ℕ} [Fact p.Prime] {Z Y X : LocallyGRingedSpace p}
    (f : LGRSHom Y X) (g : LGRSHom Z Y) (h : LGRSHom Z X) : Prop :=
  ∃ hbase : h.base = f.base ∘ g.base,
    ∀ U (hU : X.isAdmOpen U),
      h.app U hU =
        (Z.res (g.preimage_admOpen (f.preimage_admOpen hU)) (h.preimage_admOpen hU)
          (Eq.subset (congrArg (fun k : Z.carrier → X.carrier => k ⁻¹' U) hbase))).comp
          ((g.app (f.base ⁻¹' U) (f.preimage_admOpen hU)).comp (f.app U hU))

/-- Identification of a locally `G`-ringed `ℚ_[p]`-space `S` with the affinoid rigid space
`Sp(A)` endowed with its strong Grothendieck topology and structure sheaf `𝒪_{Sp(A)}`. -/
structure AffinoidSpaceModel {p : ℕ} [Fact p.Prime] (A : AffinoidAlg p)
    (S : LocallyGRingedSpace p) where
  pointEquiv : S.carrier ≃ MaxSpec A
  admOpen_iff : ∀ U, S.isAdmOpen U ↔ IsStrongAdmOpen A (pointEquiv '' U)
  admCover_iff : ∀ U 𝒰, S.isAdmCover U 𝒰 ↔
    IsStrongAdmCover A (pointEquiv '' U) ((Set.image pointEquiv) '' 𝒰)
  globalIso : A.carrier ≃ₐ[ℚ_[p]] S.obj Set.univ S.isAdmOpen_univ
  subdomain_iso : ∀ (U : Set S.carrier) (hU : S.isAdmOpen U)
    (B : AffinoidAlg p) (ι : AffinoidHom A B),
    IsAffinoidSubdomainMap (pointEquiv '' U) ι →
    ∃ α : B.carrier ≃ₐ[ℚ_[p]] S.obj U hU,
      (S.res S.isAdmOpen_univ hU (Set.subset_univ U)).comp globalIso.toAlgHom =
        α.toAlgHom.comp ι.toAlgHom

/-- A morphism `j : S → X` is an admissible open immersion onto `U ⊆ X`. -/
def IsAdmOpenImmersionOnto {p : ℕ} [Fact p.Prime] {S X : LocallyGRingedSpace p}
    (j : LGRSHom S X) (U : Set X.carrier) : Prop :=
  Function.Injective j.base ∧
    Set.range j.base = U ∧
    (∀ V, S.isAdmOpen V ↔ X.isAdmOpen (j.base '' V)) ∧
    (∀ V 𝒱, S.isAdmCover V 𝒱 ↔
      X.isAdmCover (j.base '' V) ((Set.image j.base) '' 𝒱)) ∧
    (∀ V (hV : S.isAdmOpen V) (hJV : X.isAdmOpen (j.base '' V)),
      Function.Bijective
        ((S.res (j.preimage_admOpen hJV) hV (Set.subset_preimage_image j.base V)).comp
          (j.app (j.base '' V) hJV)))

/-- A locally `G`-ringed `ℚ_[p]`-space `X` is a `ℚ_[p]`-rigid analytic space if it admits an
admissible covering by admissible open affinoid subspaces
(Bosch-Guntzer-Remmert, Section 9.3.1, Definition 1). -/
def IsRigidAnalyticSpace (p : ℕ) [Fact p.Prime] (X : LocallyGRingedSpace p) : Prop :=
  ∃ 𝒰 : Set (Set X.carrier), X.isAdmCover Set.univ 𝒰 ∧
    ∀ U ∈ 𝒰, ∃ (A : AffinoidAlg p) (S : LocallyGRingedSpace p)
      (_ : AffinoidSpaceModel A S) (j : LGRSHom S X),
      IsAdmOpenImmersionOnto j U

/-- The set `Hom(G, SL₂(A))` of continuous group homomorphisms `G → SL₂(A)`, where `SL₂(A)` has
the entrywise topology induced from the `ℚ_[p]`-affinoid algebra `A`. -/
def SL2ContHom {p : ℕ} [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    (A : AffinoidAlg p) : Type :=
  { ρ : G →* SpecialLinearGroup (Fin 2) A.carrier //
    ∀ i j : Fin 2, Continuous (fun g : G => (ρ g : Matrix (Fin 2) (Fin 2) A.carrier) i j) }

/-- Functorial pushforward `Hom(G, SL₂(A)) → Hom(G, SL₂(B))` along `φ : A → B`. -/
def sl2ContHomMap {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
    {A B : AffinoidAlg p} (φ : AffinoidHom A B) (ρ : SL2ContHom G A) : SL2ContHom G B :=
  ⟨(SpecialLinearGroup.map φ.toAlgHom.toRingHom).comp ρ.1,
    fun i j => φ.continuous_toFun.comp (ρ.2 i j)⟩

/-- Representability of the sheaf `Sp(A) ↦ Hom(G, SL₂(A))` by a `ℚ_[p]`-rigid analytic space `X`,
via a bijection `Hom(Sp(A), X) ≃ Hom(G, SL₂(A))` natural in the `ℚ_[p]`-affinoid space `Sp(A)`. -/
def IsRepresentableByRigidSpace (p : ℕ) [Fact p.Prime]
    (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (X : LocallyGRingedSpace p), IsRigidAnalyticSpace p X ∧
    ∃ rep : ∀ (A : AffinoidAlg p) (S : LocallyGRingedSpace p),
        AffinoidSpaceModel A S → (LGRSHom S X ≃ SL2ContHom G A),
      ∀ {A B : AffinoidAlg p} {SA SB : LocallyGRingedSpace p}
        (mA : AffinoidSpaceModel A SA) (mB : AffinoidSpaceModel B SB)
        (φ : AffinoidHom A B) (Φ : LGRSHom SB SA),
        (Φ.app Set.univ SA.isAdmOpen_univ).comp mA.globalIso.toAlgHom =
          mB.globalIso.toAlgHom.comp φ.toAlgHom →
        ∀ (f : LGRSHom SA X) (fΦ : LGRSHom SB X), IsLGRSComp f Φ fΦ →
          rep B SB mB fΦ = sl2ContHomMap φ (rep A SA mA f)

/-- For every prime `p`, the sheaf `Hom(Gal(ℚ̄/ℚ), SL₂)` is not representable by a `ℚ_[p]`-rigid
analytic space. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      ¬ IsRepresentableByRigidSpace p (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := by
  sorry

end OMA.S_mo_437932
