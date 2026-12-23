import Mathlib

/-!
# The target multiplication in the Boardman–Vogt M-construction

Source: https://mathoverflow.net/questions/265779

The question asks how the M-construction for maps from a unit-free
`A∞`-space to a topological monoid enforces the target multiplication
in Definition 1.13, case `l = r`. We state the implication under examination:
if a continuous map admits a stump-free structure with the conditions
(c*) and (d*) printed in Definition 1.24, it admits one that also sends
the graft of two ground vertices to the product of their values.
The graft is the multiplication described in the proof of Theorem 1.27.
On the `l = r` face the two factors are the trees on the two consecutive
blocks of inputs. We allow the second evaluation to differ from the first.

We work before the quotient in Definition 1.23, requiring invariance under
the generating identifications. A branch is a twig labelled in X or a vertex
with a nonempty ordered list of branches and an outgoing internal edge.
A planted tree has a separate ground vertex, with output in Y.
Continuous evaluation means continuity on each product of edge intervals
and twig labels. This is expressed by testing continuously parametrized
branches of fixed shape, which include each product chart itself.
-/

namespace OMA.S_mo_265779

abbrev I := Set.Icc (0 : ℝ) 1

inductive Branch (X : Type) where
  | twig (x : X)
  | vertex (t : I) (first : Branch X) (rest : List (Branch X))

abbrev Planted (X : Type) := Branch X × List (Branch X)

abbrev Cherry (X : Type) := X ⊕ Planted X

def children {X : Type} (p : Planted X) : List (Branch X) :=
  p.1 :: p.2

def forgetLength {X : Type} : Branch X → Cherry X
  | .twig x => .inl x
  | .vertex _ a as => .inr (a, as)

def unary {X : Type} (x : X) : Planted X := (.twig x, [])

def graft {X : Type} (p q : Planted X) : Planted X :=
  (p.1, p.2 ++ children q)

def joinLength (s t : I) : I := by
  have hs : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
  refine ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ), ?_, ?_⟩
  · exact add_nonneg s.property.1 (mul_nonneg hs t.property.1)
  · have h := mul_le_mul_of_nonneg_left t.property.2 hs
    rw [mul_one] at h
    linarith

def removeUnary {X : Type} (t : I) : Branch X → Branch X
  | .twig x => .twig x
  | .vertex s a as => .vertex (joinLength t s) a as

inductive Identify {X : Type} : List (Branch X) → List (Branch X) → Prop
  | zero (a : Branch X) (as : List (Branch X)) :
      Identify [.vertex 0 a as] (a :: as)
  | unary (t : I) (a : Branch X) :
      Identify [.vertex t a []] [removeUnary t a]

inductive Cut {X : Type} (F : Cherry X → X) :
    List (Branch X) → List (Branch X) → Prop
  | one (a : Branch X) (as : List (Branch X)) :
      Cut F [.vertex 1 a as] [.twig (F (.inr (a, as)))]

/-- A local change can occur at any position, including below the ground vertex. -/
inductive InContext {X : Type} (R : List (Branch X) → List (Branch X) → Prop) :
    List (Branch X) → List (Branch X) → Prop
  | here {xs ys} (h : R xs ys) : InContext R xs ys
  | siblings {xs ys} (before after : List (Branch X)) (h : InContext R xs ys) :
      InContext R (before ++ xs ++ after) (before ++ ys ++ after)
  | vertex (t : I) {a b : Branch X} {as bs : List (Branch X)}
      (h : InContext R (a :: as) (b :: bs)) :
      InContext R [.vertex t a as] [.vertex t b bs]

def Respects {X Y : Type} (R : List (Branch X) → List (Branch X) → Prop)
    (G : Planted X → Y) : Prop :=
  ∀ p q, InContext R (children p) (children q) → G p = G q

mutual
  inductive BranchChart {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] :
      (Z → Branch X) → Prop
    | twig {x : Z → X} (hx : Continuous x) :
        BranchChart (fun z => .twig (x z))
    | vertex {t : Z → I} {a : Z → Branch X} {as : Z → List (Branch X)}
        (ht : Continuous t) (ha : BranchChart a) (has : ForestChart as) :
        BranchChart (fun z => .vertex (t z) (a z) (as z))

  inductive ForestChart {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] :
      (Z → List (Branch X)) → Prop
    | nil : ForestChart (fun _ => [])
    | cons {a : Z → Branch X} {as : Z → List (Branch X)}
        (ha : BranchChart a) (has : ForestChart as) :
        ForestChart (fun z => a z :: as z)
end

def ContinuousOnCharts {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Planted X → Y) : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] (a : Z → Branch X) (as : Z → List (Branch X)),
    BranchChart a → ForestChart as → Continuous (fun z => G (a z, as z))

structure SWStructure {X : Type} [TopologicalSpace X] (F : Cherry X → X) : Prop where
  trivial (x : X) : F (.inl x) = x
  rootUnary (a : Branch X) : F (.inr (a, [])) = F (forgetLength a)
  identify : Respects Identify (F ∘ Sum.inr)
  cut : Respects (Cut F) (F ∘ Sum.inr)
  continuous : ContinuousOnCharts (F ∘ Sum.inr)

structure PrintedStructure {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (F : Cherry X → X) (f : X → Y) (G : Planted X → Y) : Prop where
  continuous : ContinuousOnCharts G
  identify : Respects Identify G
  cut : Respects (Cut F) G
  extendsMap (x : X) : G (unary x) = f x

theorem main : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Monoid Y] [ContinuousMul Y] (F : Cherry X → X), SWStructure F →
    ∀ f : X → Y, Continuous f →
    (∃ G, PrintedStructure F f G) →
      ∃ G, PrintedStructure F f G ∧ ∀ p q, G (graft p q) = G p * G q := by
  sorry

end OMA.S_mo_265779
