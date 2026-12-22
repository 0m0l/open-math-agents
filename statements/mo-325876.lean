import Mathlib

/-!
# Internal truth-value descriptions of ordinal-valued sheaves

Source: https://mathoverflow.net/questions/325876
Credit: @kent234535

This answers the first explicit question for all three sheaves. Internally,
take a family of truth values indexed by the constant ordinal object, when
available. Require monotonicity and internal existence of an index where the
truth value holds. For continuous functions require decidability of every
truth value, and for normal upper semicontinuous functions require stability
of every truth value under double negation. The unrestricted families give
the upper semicontinuous functions.

In sheaves on a topological space a truth value on an open set is an open
subset of that set. The families are the sublevels f ≤ a. Their union is
the whole open set. The theorem specifies the actual function sheaf in each
case, the cutoff isomorphism and its behavior under restriction, and both
pointwise order relations.
-/

namespace OMA.S_mo_325876

open Set TopologicalSpace

noncomputable section

universe u v
variable {X : Type u} [TopologicalSpace X]

abbrev Values (θ : Ordinal.{v}) := Set.Iio θ

/-- Monotone and internally inhabited families of truth values. -/
structure Cuts (X : Type u) [TopologicalSpace X] (θ : Ordinal.{v}) where
  truth : Values θ → Opens X
  monotone : Monotone truth
  cover : (⨆ a, truth a) = ⊤

def cutoff {θ : Ordinal.{v}} (f : X → Values θ) (a : Values θ) : Set X :=
  {x | f x ≤ a}

def openCutoffs {θ : Ordinal.{v}} (f : X → Values θ) : Prop :=
  ∀ a, IsOpen (cutoff f a)

/-- Pullback of truth values along a continuous map, including all open restrictions. -/
def pullback {Y : Type*} [TopologicalSpace Y] (g : C(Y, X)) {θ : Ordinal.{v}}
    (C : Cuts X θ) : Cuts Y θ where
  truth a := ⟨g ⁻¹' C.truth a, (C.truth a).isOpen.preimage g.continuous⟩
  monotone _ _ h _ hy := C.monotone h hy
  cover := by
    apply Opens.ext
    ext y
    change y ∈ (⨆ a : Values θ, (⟨g ⁻¹' C.truth a, (C.truth a).isOpen.preimage g.continuous⟩ : Opens Y)) ↔
      y ∈ (⊤ : Opens Y)
    rw [Opens.mem_iSup]
    constructor
    · intro _; trivial
    · intro _
      have h : g y ∈ (⨆ a, C.truth a : Opens X) := by rw [C.cover]; trivial
      obtain ⟨a, ha⟩ := Opens.mem_iSup.mp h
      exact ⟨a, ha⟩

/-- An actual open neighborhood, used as the index of the order limits. -/
abbrev OpenAround (x : X) := {U : Opens X // x ∈ U}

instance (x : X) : Nonempty (OpenAround x) := ⟨⟨⊤, trivial⟩⟩

instance (x : X) (U : OpenAround x) : Nonempty (U.1 : Set X) := ⟨⟨x, U.2⟩⟩

section Envelopes

variable {A : Type*} [CompleteLinearOrder A] [WellFoundedLT A]

def upperEnvelope (f : X → A) (x : X) : A :=
  ⨅ U : OpenAround x, ⨆ y : (U.1 : Set X), f y

def lowerEnvelope (f : X → A) (x : X) : A :=
  ⨆ U : OpenAround x, ⨅ y : (U.1 : Set X), f y

end Envelopes

def asOrdinal {θ : Ordinal.{v}} (f : X → Values θ) (x : X) : Ordinal.{v} := f x

def asTop {θ : Ordinal.{v}} (f : X → Values θ) (x : X) : WithTop Ordinal.{v} := ↑(asOrdinal f x)

def isUpper {θ : Ordinal.{v}} (f : X → Values θ) : Prop :=
  upperEnvelope (asTop f) = asTop f

def isNormal {θ : Ordinal.{v}} (f : X → Values θ) : Prop :=
  upperEnvelope (lowerEnvelope (asTop f)) = asTop f

inductive Kind
  | upper
  | normal
  | continuous

def sourceCondition (k : Kind) {θ : Ordinal.{v}} (f : X → Values θ) : Prop :=
  match k with
  | .upper => isUpper f
  | .normal => isNormal f
  | .continuous => Continuous f

def internalCondition (k : Kind) {θ : Ordinal.{v}} (C : Cuts X θ) : Prop :=
  match k with
  | .upper => True
  | .normal => ∀ a, (C.truth a)ᶜᶜ = C.truth a
  | .continuous => ∀ a, C.truth a ⊔ (C.truth a)ᶜ = ⊤

def cutsLe {θ : Ordinal.{v}} (C D : Cuts X θ) : Prop := ∀ a, D.truth a ≤ C.truth a

def cutsLt {θ : Ordinal.{v}} (C D : Cuts X θ) : Prop :=
  ∀ a, D.truth a ≤ ⨆ b : {b : Values θ // b < a}, C.truth b.1

def sourceSections (X : Type u) [TopologicalSpace X] (θ : Ordinal.{v}) (k : Kind) :=
  {f : X → Values θ // sourceCondition k f}

def truthSections (X : Type u) [TopologicalSpace X] (θ : Ordinal.{v}) (k : Kind) :=
  {C : Cuts X θ // internalCondition k C}

open CategoryTheory Opposite

def openInclusion {T : TopCat} {U V : Opens T} (i : U ⟶ V) : C(U, V) :=
  ⟨fun x => i x, (Opens.isOpenEmbedding_of_le i.le).continuous⟩

/-- Classification as actual presheaves of sections, with the original restriction maps and
canonical sublevel maps. The local predicate records the original three analytic definitions. -/
def classifiedSections (T : TopCat.{u}) (θ : Ordinal.{v}) (k : Kind) : Prop :=
  ∃ (P : TopCat.Presheaf (Type (max u (v + 1))) T)
    (L : TopCat.LocalPredicate (fun _ : T => Values θ)),
    (∀ (U : Opens T) (f : U → Values θ), L.pred f ↔ sourceCondition k f) ∧
      ∃ (e : P ≅ (TopCat.subsheafToTypes L).presheaf)
        (view : ∀ U : Opens T, P.obj (op U) ≃ truthSections (↑U : Type u) θ k),
        (∀ {U V : Opens T} (i : U ⟶ V) (c : P.obj (op V)),
          (view U (ConcreteCategory.hom (P.map i.op) c)).1 =
            pullback (openInclusion i) (view V c).1) ∧
        (∀ (U : Opens T) (c : P.obj (op U)) (a : Values θ),
          ((view U c).1.truth a : Set U) =
            cutoff (ConcreteCategory.hom (e.hom.app (op U)) c).1 a) ∧
        ∀ (U : Opens T) (c d : P.obj (op U)),
          let f := (ConcreteCategory.hom (e.hom.app (op U)) c).1
          let g := (ConcreteCategory.hom (e.hom.app (op U)) d).1
          ((∀ x, f x ≤ g x) ↔ cutsLe (view U c).1 (view U d).1) ∧
          ((∀ x, f x < g x) ↔ cutsLt (view U c).1 (view U d).1)

end

end OMA.S_mo_325876

namespace OMA.S_mo_325876

universe u v

theorem main : ∀ (T : TopCat.{u}) (θ : Ordinal.{v}) (k : Kind), classifiedSections T θ k := by
  sorry

end OMA.S_mo_325876
