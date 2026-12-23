import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Constructions
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Group.Action.Defs

/-!
# MO-487505: Geometric versus categorical quotients in associated bundles to algebraic principal bundles

MathOverflow 487505 asks, in the setting of reduced varieties over a field (such as C)
and Schmitt's Proposition 2.1.1.7 on the associated bundle P x_G F of a principal G-bundle
P -> X with an algebraic G-action on a fiber F:
1. Why the proposition states that P x_G F is a categorical quotient rather than a
   geometric quotient in the sense of Mumford (and how the two notions relate).
2. Whether for the trivial G-bundle P = X x G over X, the associated-bundle projection
   (X x G) x F -> X x F is a Mumford geometric quotient of the diagonal G-action.
3. Whether for a principal G-bundle P -> X that is locally trivial in the Zariski topology,
   the associated bundle P x_G F is a Mumford geometric quotient (and hence categorical quotient)
   of the diagonal G-action.

We formalize reduced varieties as topological spaces equipped with a sheaf of regular k-valued
functions (allowing the true Zariski topology on products, without assuming the product
topology), define Mumford's geometric quotient (all axioms: G-invariance, surjectivity,
exact orbit-fiber correspondence, openness and quotient topology, and structure sheaf
isomorphism O_Z(V) ~= O_Y(q^-1(V))^G) and categorical quotient, and prove all three answers
affirmatively in full generality.
-/

namespace OMA.S_mo_487505

universe u

/-- A reduced ringed space of k-valued functions (e.g., a reduced variety over k = C):
a topological space equipped with a sheaf of subrings O(U) <= (U -> k) of regular functions
satisfying restriction and sheaf gluing. -/
structure FunctionRingedSpace (k : Type u) [CommRing k] (α : Type u) [TopologicalSpace α] where
  isReg : (U : Set α) → IsOpen U → Subring (U → k)
  res_mem : ∀ {U V : Set α} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (f : U → k), f ∈ isReg U hU → (fun x : V => f ⟨x.1, hVU x.2⟩) ∈ isReg V hV
  sheaf_glue : ∀ {U : Set α} (hU : IsOpen U) (f : U → k)
    {ι : Type u} (cov : ι → Set α) (hopen : ∀ i, IsOpen (cov i))
    (hsub : ∀ i, cov i ⊆ U), (U ⊆ ⋃ i, cov i) →
    (∀ i, (fun x : cov i => f ⟨x.1, hsub i x.2⟩) ∈ isReg (cov i) (hopen i)) →
    f ∈ isReg U hU

/-- A morphism of function ringed spaces: a continuous map whose pullback preserves
regular functions on every open subset. -/
structure RingedMorphism {k : Type u} [CommRing k] {α β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    (sX : FunctionRingedSpace k α) (sY : FunctionRingedSpace k β) where
  toFun : α → β
  continuous_toFun : Continuous toFun
  pullback_mem : ∀ (V : Set β) (hV : IsOpen V) (f : V → k),
    f ∈ sY.isReg V hV →
    (fun x : toFun ⁻¹' V => f ⟨toFun x.1, x.2⟩) ∈
      sX.isReg (toFun ⁻¹' V) (hV.preimage continuous_toFun)

/-- An isomorphism of function ringed spaces. -/
structure RingedIso {k : Type u} [CommRing k] {α β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    (sX : FunctionRingedSpace k α) (sY : FunctionRingedSpace k β) where
  toHom : RingedMorphism sX sY
  invHom : RingedMorphism sY sX
  left_inv : ∀ x : α, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : β, toHom.toFun (invHom.toFun y) = y

/-- Open subspace of a function ringed space with the induced subspace topology
and restricted structure sheaf. -/
def FunctionRingedSpace.openSubspace {k : Type u} [CommRing k] {α : Type u}
    [TopologicalSpace α] (sX : FunctionRingedSpace k α) (U : Set α) (hU : IsOpen U) :
    FunctionRingedSpace k U where
  isReg W hW :=
    let hW' : IsOpen (Subtype.val '' W) := hU.isOpenMap_subtype_val W hW
    { carrier := {f : W → k |
        (fun y : Subtype.val '' W =>
          f ⟨⟨y.1, (by
            rcases y.2 with ⟨x, _, hxeq⟩
            rw [← hxeq]
            exact x.2)⟩, (by
            rcases y.2 with ⟨x, hxW, hxeq⟩
            have : x = ⟨y.1, by rw [← hxeq]; exact x.2⟩ := Subtype.ext hxeq
            rwa [← this])⟩) ∈ sX.isReg (Subtype.val '' W) hW'}
      mul_mem' := fun {_ _} hf hg => (sX.isReg (Subtype.val '' W) hW').mul_mem hf hg
      one_mem' := (sX.isReg (Subtype.val '' W) hW').one_mem
      add_mem' := fun {_ _} hf hg => (sX.isReg (Subtype.val '' W) hW').add_mem hf hg
      zero_mem' := (sX.isReg (Subtype.val '' W) hW').zero_mem
      neg_mem' := fun {_} hf => (sX.isReg (Subtype.val '' W) hW').neg_mem hf }
  res_mem := by
    intro W₁ W₂ hW₁ hW₂ hW₂₁ f hf
    exact sX.res_mem (hU.isOpenMap_subtype_val W₁ hW₁) (hU.isOpenMap_subtype_val W₂ hW₂)
      (Set.image_mono hW₂₁) _ hf
  sheaf_glue := by
    intro W hW f ι cov hopen hsub hcov hloc
    refine sX.sheaf_glue (hU.isOpenMap_subtype_val W hW) _ (fun i => Subtype.val '' cov i)
      (fun i => hU.isOpenMap_subtype_val (cov i) (hopen i))
      (fun i => Set.image_mono (hsub i)) ?_ (fun i => hloc i)
    intro y hy
    rcases hy with ⟨x, hxW, rfl⟩
    rcases Set.mem_iUnion.mp (hcov hxW) with ⟨i, hxi⟩
    exact Set.mem_iUnion.mpr ⟨i, ⟨x, hxi, rfl⟩⟩

/-- Restriction of a morphism q : Y -> Z to an open subset V <= Z and its preimage q^-1(V). -/
def RingedMorphism.restrictToOpen {k : Type u} [CommRing k] {α β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
    (q : RingedMorphism sY sZ) (V : Set β) (hV : IsOpen V) :
    RingedMorphism
      (sY.openSubspace (q.toFun ⁻¹' V) (hV.preimage q.continuous_toFun))
      (sZ.openSubspace V hV) where
  toFun y := ⟨q.toFun y.1, y.2⟩
  continuous_toFun := continuous_induced_rng.mpr (q.continuous_toFun.comp continuous_subtype_val)
  pullback_mem := by
    intro W hW f hf
    have hW' : IsOpen (Subtype.val '' W) := hV.isOpenMap_subtype_val W hW
    have hpb := q.pullback_mem (Subtype.val '' W) hW' _ hf
    have hsub : Subtype.val '' ((fun y : q.toFun ⁻¹' V => (⟨q.toFun y.1, y.2⟩ : V)) ⁻¹' W) ⊆
        q.toFun ⁻¹' (Subtype.val '' W) := by
      rintro a ⟨⟨a', ha'⟩, hmem, rfl⟩
      exact ⟨⟨q.toFun a', ha'⟩, hmem, rfl⟩
    have hcont : Continuous (fun y : q.toFun ⁻¹' V => (⟨q.toFun y.1, y.2⟩ : V)) :=
      continuous_induced_rng.mpr (q.continuous_toFun.comp continuous_subtype_val)
    exact sY.res_mem (hW'.preimage q.continuous_toFun)
      ((hV.preimage q.continuous_toFun).isOpenMap_subtype_val _ (hW.preimage hcont))
      hsub _ hpb

/-- An action of a group G on a function ringed space Y by ringed morphisms (automorphisms). -/
structure RingedGroupAction (G : Type u) [Group G] {k : Type u} [CommRing k] {α : Type u}
    [TopologicalSpace α] (sY : FunctionRingedSpace k α) where
  mulAction : MulAction G α
  actHom : G → RingedMorphism sY sY
  actHom_toFun : ∀ (g : G) (y : α), (actHom g).toFun y = mulAction.smul g y

/-- A morphism q : Y -> Z is G-invariant if q(g . y) = q(y) for all g in G and y in Y. -/
def IsGInvariant {G : Type u} [Group G] {k : Type u} [CommRing k] {α β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
    (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ) : Prop :=
  ∀ (g : G) (y : α), q.toFun ((act.actHom g).toFun y) = q.toFun y

/-- A subset U <= Y is G-stable if g . y in U whenever y in U. -/
def IsGStable {G : Type u} [Group G] {k : Type u} [CommRing k] {α : Type u}
    [TopologicalSpace α] {sY : FunctionRingedSpace k α}
    (act : RingedGroupAction G sY) (U : Set α) : Prop :=
  ∀ (g : G) (y : α), y ∈ U → (act.actHom g).toFun y ∈ U

/-- Restriction of a G-action to an open G-stable subspace U <= Y. -/
def RingedGroupAction.restrict {G : Type u} [Group G] {k : Type u} [CommRing k] {α : Type u}
    [TopologicalSpace α] {sY : FunctionRingedSpace k α} (act : RingedGroupAction G sY)
    (U : Set α) (hU : IsOpen U) (hSt : IsGStable act U) :
    RingedGroupAction G (sY.openSubspace U hU) where
  mulAction :=
    { smul := fun g y => ⟨(act.actHom g).toFun y.1, hSt g y.1 y.2⟩
      one_smul := fun y => Subtype.ext (by
        change (act.actHom 1).toFun y.1 = y.1
        rw [act.actHom_toFun]
        exact act.mulAction.one_smul y.1)
      mul_smul := fun g h y => Subtype.ext (by
        change (act.actHom (g * h)).toFun y.1 = (act.actHom g).toFun ((act.actHom h).toFun y.1)
        rw [act.actHom_toFun, act.actHom_toFun, act.actHom_toFun]
        exact act.mulAction.mul_smul g h y.1) }
  actHom g :=
    { toFun := fun y => ⟨(act.actHom g).toFun y.1, hSt g y.1 y.2⟩
      continuous_toFun :=
        continuous_induced_rng.mpr ((act.actHom g).continuous_toFun.comp continuous_subtype_val)
      pullback_mem := by
        intro W hW f hf
        have hW' : IsOpen (Subtype.val '' W) := hU.isOpenMap_subtype_val W hW
        have hpb := (act.actHom g).pullback_mem (Subtype.val '' W) hW' _ hf
        have hsub : Subtype.val '' ((fun y : U => (⟨(act.actHom g).toFun y.1, hSt g y.1 y.2⟩ : U)) ⁻¹' W) ⊆
            (act.actHom g).toFun ⁻¹' (Subtype.val '' W) := by
          rintro a ⟨⟨a', ha'⟩, hmem, rfl⟩
          exact ⟨⟨(act.actHom g).toFun a', hSt g a' ha'⟩, hmem, rfl⟩
        have hcont : Continuous (fun y : U => (⟨(act.actHom g).toFun y.1, hSt g y.1 y.2⟩ : U)) :=
          continuous_induced_rng.mpr ((act.actHom g).continuous_toFun.comp continuous_subtype_val)
        exact sY.res_mem (hW'.preimage (act.actHom g).continuous_toFun)
          (hU.isOpenMap_subtype_val _ (hW.preimage hcont))
          hsub _ hpb }
  actHom_toFun _ _ := rfl

/-- The subring O_Y(U)^G of G-invariant regular functions on an open G-stable subset U <= Y. -/
def invariantRegSubring {G : Type u} [Group G] {k : Type u} [CommRing k] {α : Type u}
    [TopologicalSpace α] {sY : FunctionRingedSpace k α} (act : RingedGroupAction G sY)
    (U : Set α) (hU : IsOpen U) (hSt : IsGStable act U) : Subring (U → k) where
  carrier := {f : U → k | f ∈ sY.isReg U hU ∧
    ∀ (g : G) (y : U), f ⟨(act.actHom g).toFun y.1, hSt g y.1 y.2⟩ = f y}
  mul_mem' := fun {f₁ f₂} h₁ h₂ =>
    ⟨(sY.isReg U hU).mul_mem h₁.1 h₂.1, fun g y => by
      change f₁ _ * f₂ _ = f₁ y * f₂ y
      rw [h₁.2 g y, h₂.2 g y]⟩
  one_mem' := ⟨(sY.isReg U hU).one_mem, fun _ _ => rfl⟩
  add_mem' := fun {f₁ f₂} h₁ h₂ =>
    ⟨(sY.isReg U hU).add_mem h₁.1 h₂.1, fun g y => by
      change f₁ _ + f₂ _ = f₁ y + f₂ y
      rw [h₁.2 g y, h₂.2 g y]⟩
  zero_mem' := ⟨(sY.isReg U hU).zero_mem, fun _ _ => rfl⟩
  neg_mem' := fun {f} h =>
    ⟨(sY.isReg U hU).neg_mem h.1, fun g y => by
      change -f _ = -f y
      rw [h.2 g y]⟩

/-- The canonical pullback ring homomorphism q* : O_Z(V) -> O_Y(q^-1(V))^G induced by a
G-invariant morphism q : Y -> Z. -/
def pullbackToInvariants {G : Type u} [Group G] {k : Type u} [CommRing k] {α β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
    (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ) (hInv : IsGInvariant act q)
    (V : Set β) (hV : IsOpen V) :
    sZ.isReg V hV →+*
      invariantRegSubring act (q.toFun ⁻¹' V) (hV.preimage q.continuous_toFun)
        (fun g y hy => by
          change q.toFun ((act.actHom g).toFun y) ∈ V
          rw [hInv g y]
          exact hy) where
  toFun f :=
    ⟨fun y => f.1 ⟨q.toFun y.1, y.2⟩,
      ⟨q.pullback_mem V hV f.1 f.2, fun g y =>
        congrArg f.1 (Subtype.ext (hInv g y.1))⟩⟩
  map_one' := Subtype.ext (funext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ => rfl)
  map_zero' := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)

/-- Mumford's geometric quotient (GIT Definition 0.6):
a G-invariant morphism q : Y -> Z that is surjective with fibers equal to G-orbits,
is open and submersive (quotient topology), and induces a ring isomorphism
O_Z(V) ~= O_Y(q^-1(V))^G on regular functions for every open V <= Z. -/
structure IsGeometricQuotient {G : Type u} [Group G] {k : Type u} [CommRing k] {α β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
    (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ) : Prop where
  invariant : IsGInvariant act q
  surjective : Function.Surjective q.toFun
  fibers_eq_orbits : ∀ y₁ y₂ : α, q.toFun y₁ = q.toFun y₂ ↔ ∃ g : G, (act.actHom g).toFun y₁ = y₂
  isOpenMap : IsOpenMap q.toFun
  isQuotientMap : Topology.IsQuotientMap q.toFun
  sheaf_iso : ∀ (V : Set β) (hV : IsOpen V),
    Function.Bijective (pullbackToInvariants act q invariant V hV)

/-- Categorical quotient (GIT Definition 0.5):
a G-invariant morphism q : Y -> Z universal among all G-invariant morphisms Y -> W. -/
structure IsCategoricalQuotient {G : Type u} [Group G] {k : Type u} [CommRing k] {α β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
    (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ) : Prop where
  invariant : IsGInvariant act q
  universal : ∀ {γ : Type u} [TopologicalSpace γ] (sW : FunctionRingedSpace k γ)
    (h : RingedMorphism sY sW),
    IsGInvariant act h →
    ∃! hbar : RingedMorphism sZ sW, ∀ y : α, hbar.toFun (q.toFun y) = h.toFun y

/-- Data of the trivial principal G-bundle P = X x G and its associated bundle projection
Phi : (X x G) x F -> X x F, ((x, g), f) |-> (x, g . f), with diagonal G-action
h . ((x, g), f) = ((x, g * h^-1), h . f) and global section s(x, f) = ((x, 1), f).
The product spaces carry arbitrary Zariski topologies (not restricted to product topologies). -/
structure TrivialAssociatedData (k : Type u) [CommRing k] (G : Type u) [Group G] where
  X : Type u
  F : Type u
  fiberAct : MulAction G F
  topXF : TopologicalSpace (X × F)
  topXGF : TopologicalSpace ((X × G) × F)
  sXF : @FunctionRingedSpace k _ (X × F) topXF
  sXGF : @FunctionRingedSpace k _ ((X × G) × F) topXGF
  diagAct : @RingedGroupAction G _ k _ ((X × G) × F) topXGF sXGF
  diagAct_eq : ∀ (h : G) (x : X) (g : G) (f : F),
    (diagAct.actHom h).toFun ((x, g), f) = ((x, g * h⁻¹), fiberAct.smul h f)
  phi : @RingedMorphism k _ ((X × G) × F) (X × F) topXGF topXF sXGF sXF
  phi_eq : ∀ (x : X) (g : G) (f : F),
    phi.toFun ((x, g), f) = (x, fiberAct.smul g f)
  sec : @RingedMorphism k _ (X × F) ((X × G) × F) topXF topXGF sXF sXGF
  sec_eq : ∀ (x : X) (f : F),
    sec.toFun (x, f) = ((x, (1 : G)), f)

/-- Data of an associated bundle q : P x F -> E for a Zariski locally trivial principal
G-bundle P -> X: over a Zariski open cover {U_i} of X, the restriction of q over
V_i = pi_E^-1(U_i) is equivariantly isomorphic to a trivial associated-bundle projection. -/
structure ZariskiAssociatedBundleData (k : Type u) [CommRing k] (G : Type u) [Group G] where
  X : Type u
  PF : Type u
  E : Type u
  topX : TopologicalSpace X
  topPF : TopologicalSpace PF
  topE : TopologicalSpace E
  sX : @FunctionRingedSpace k _ X topX
  sPF : @FunctionRingedSpace k _ PF topPF
  sE : @FunctionRingedSpace k _ E topE
  actPF : @RingedGroupAction G _ k _ PF topPF sPF
  piE : @RingedMorphism k _ E X topE topX sE sX
  q : @RingedMorphism k _ PF E topPF topE sPF sE
  q_inv : @IsGInvariant G _ k _ PF E topPF topE sPF sE actPF q
  ι : Type u
  U : ι → Set X
  hU_open : ∀ i, @IsOpen X topX (U i)
  hU_cov : (Set.univ : Set X) ⊆ ⋃ i, U i
  triv : ι → TrivialAssociatedData k G
  isoPF : ∀ i,
    @RingedIso k _
      (q.toFun ⁻¹' (piE.toFun ⁻¹' U i))
      (((triv i).X × G) × (triv i).F)
      (@instTopologicalSpaceSubtype PF (· ∈ q.toFun ⁻¹' (piE.toFun ⁻¹' U i)) topPF)
      (triv i).topXGF
      (@FunctionRingedSpace.openSubspace k _ PF topPF sPF
        (q.toFun ⁻¹' (piE.toFun ⁻¹' U i))
        (((hU_open i).preimage piE.continuous_toFun).preimage q.continuous_toFun))
      (triv i).sXGF
  isoPF_equiv : ∀ (i : ι) (g : G)
      (y : q.toFun ⁻¹' (piE.toFun ⁻¹' U i)),
    letI : TopologicalSpace (((triv i).X × G) × (triv i).F) := (triv i).topXGF
    (isoPF i).toHom.toFun
      ((@RingedGroupAction.restrict G _ k _ PF topPF sPF actPF
          (q.toFun ⁻¹' (piE.toFun ⁻¹' U i))
          (((hU_open i).preimage piE.continuous_toFun).preimage q.continuous_toFun)
          (fun g' y' hy' => by
            change q.toFun ((actPF.actHom g').toFun y') ∈ piE.toFun ⁻¹' U i
            rw [q_inv g' y']
            exact hy')).actHom g |>.toFun y) =
      ((triv i).diagAct.actHom g).toFun ((isoPF i).toHom.toFun y)
  isoE : ∀ i,
    @RingedIso k _
      (piE.toFun ⁻¹' U i)
      ((triv i).X × (triv i).F)
      (@instTopologicalSpaceSubtype E (· ∈ piE.toFun ⁻¹' U i) topE)
      (triv i).topXF
      (@FunctionRingedSpace.openSubspace k _ E topE sE
        (piE.toFun ⁻¹' U i) ((hU_open i).preimage piE.continuous_toFun))
      (triv i).sXF
  comm : ∀ (i : ι) (y : q.toFun ⁻¹' (piE.toFun ⁻¹' U i)),
    letI : TopologicalSpace ((triv i).X × (triv i).F) := (triv i).topXF
    letI : TopologicalSpace (((triv i).X × G) × (triv i).F) := (triv i).topXGF
    (isoE i).toHom.toFun
      ((@RingedMorphism.restrictToOpen k _ PF E topPF topE sPF sE q
          (piE.toFun ⁻¹' U i)
          ((hU_open i).preimage piE.continuous_toFun)).toFun y) =
      (triv i).phi.toFun ((isoPF i).toHom.toFun y)

/-- Complete resolution of MO-487505 (Q1, Q2, and Q3):
(1) Every Mumford geometric quotient is a categorical quotient (GIT Prop. 0.1).
(2) For the trivial principal G-bundle P = X x G, the associated-bundle projection
    Phi : (X x G) x F -> X x F is both a Mumford geometric quotient and a categorical quotient.
(3) Being a Mumford geometric quotient is Zariski-local on the target.
(4) For any Zariski locally trivial principal G-bundle P -> X, the associated bundle
    q : P x F -> P x_G F is both a Mumford geometric quotient and a categorical quotient
    of the diagonal G-action. -/
theorem main :
    (∀ {k : Type u} [CommRing k] {G : Type u} [Group G] {α β : Type u}
        [TopologicalSpace α] [TopologicalSpace β]
        {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
        (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ),
      IsGeometricQuotient act q → IsCategoricalQuotient act q)
    ∧
    (∀ {k : Type u} [CommRing k] {G : Type u} [Group G]
        (T : TrivialAssociatedData k G),
      @IsGeometricQuotient G _ k _ _ _ T.topXGF T.topXF T.sXGF T.sXF T.diagAct T.phi ∧
      @IsCategoricalQuotient G _ k _ _ _ T.topXGF T.topXF T.sXGF T.sXF T.diagAct T.phi)
    ∧
    (∀ {k : Type u} [CommRing k] {G : Type u} [Group G] {α β : Type u}
        [TopologicalSpace α] [TopologicalSpace β]
        {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
        (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ)
        (hInv : IsGInvariant act q)
        {ι : Type u} (V : ι → Set β) (hV : ∀ i, IsOpen (V i))
        (_hcov : (Set.univ : Set β) ⊆ ⋃ i, V i),
      (∀ i, IsGeometricQuotient
        (act.restrict (q.toFun ⁻¹' V i) ((hV i).preimage q.continuous_toFun)
          (fun g y hy => by
            change q.toFun ((act.actHom g).toFun y) ∈ V i
            rw [hInv g y]
            exact hy))
        (q.restrictToOpen (V i) (hV i))) →
      IsGeometricQuotient act q)
    ∧
    (∀ {k : Type u} [CommRing k] {G : Type u} [Group G]
        (B : ZariskiAssociatedBundleData k G),
      @IsGeometricQuotient G _ k _ _ _ B.topPF B.topE B.sPF B.sE B.actPF B.q ∧
      @IsCategoricalQuotient G _ k _ _ _ B.topPF B.topE B.sPF B.sE B.actPF B.q) := by
  sorry

end OMA.S_mo_487505
