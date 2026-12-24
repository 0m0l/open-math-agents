import Mathlib

namespace OMA.S_mo_252219

open Set
open scoped Manifold ContDiff

universe u v

abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Cech

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {D L : Type} [TopologicalSpace D] [TopologicalSpace L]
    {M N : Type u} {G : Type v} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace G] [Group G]
    [ChartedSpace D M] [ChartedSpace L N] [ChartedSpace H G]

structure LocalMap (I : ModelWithCorners ℝ E D) (J : ModelWithCorners ℝ H H)
    (s : Set M) where
  val : M → G
  smooth : ContMDiffOn I J ∞ val s
  off_domain : ∀ x ∉ s, val x = 1

structure BundleCocycle (I : ModelWithCorners ℝ E D) (J : ModelWithCorners ℝ H H) where
  Index : Type u
  U : Index → Set M
  isOpen_U : ∀ i, IsOpen (U i)
  covers : ∀ x, ∃ i, x ∈ U i
  transition : ∀ i j, LocalMap (G := G) I J (U i ∩ U j)
  identity : ∀ i x, x ∈ U i → (transition i i).val x = 1
  cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    (transition i j).val x * (transition j k).val x = (transition i k).val x

variable {I : ModelWithCorners ℝ E D} {K : ModelWithCorners ℝ F L}
    {J : ModelWithCorners ℝ H H}

structure BundleIso (P Q : BundleCocycle (M := M) (G := G) I J) where
  change : ∀ (i : Q.Index) (j : P.Index), LocalMap (G := G) I J (Q.U i ∩ P.U j)
  compatible : ∀ i i' j j' x, x ∈ Q.U i → x ∈ Q.U i' → x ∈ P.U j → x ∈ P.U j' →
    (change i j).val x =
      (Q.transition i i').val x * (change i' j').val x * (P.transition j' j).val x

def LocalMap.pullback {s : Set M} (g : LocalMap (G := G) I J s)
    {f : N → M} (hf : ContMDiff K I ∞ f) : LocalMap (G := G) K J (f ⁻¹' s) where
  val := g.val ∘ f
  smooth := g.smooth.comp hf.contMDiffOn (fun _ hx => hx)
  off_domain := fun x hx => g.off_domain (f x) hx

def BundleCocycle.pullback (P : BundleCocycle (M := M) (G := G) I J)
    {f : N → M} (hf : ContMDiff K I ∞ f) : BundleCocycle (M := N) (G := G) K J where
  Index := P.Index
  U := fun i => f ⁻¹' P.U i
  isOpen_U := fun i => (P.isOpen_U i).preimage hf.continuous
  covers := fun x => P.covers (f x)
  transition := fun i j => (P.transition i j).pullback hf
  identity := fun i x hx => P.identity i (f x) hx
  cocycle := fun i j k x hi hj hk => P.cocycle i j k (f x) hi hj hk

def BundleIso.pullback {P Q : BundleCocycle (M := M) (G := G) I J}
    (a : BundleIso P Q) {f : N → M} (hf : ContMDiff K I ∞ f) :
    BundleIso (P.pullback hf) (Q.pullback hf) where
  change := fun i j => (a.change i j).pullback hf
  compatible := fun i i' j j' x hi hi' hj hj' =>
    a.compatible i i' j j' (f x) hi hi' hj hj'

def BundlePullbackIsEquivalence {f : N → M} (hf : ContMDiff K I ∞ f) : Prop :=
  (∀ P Q : BundleCocycle (M := M) (G := G) I J,
    Function.Bijective (fun a : BundleIso P Q => a.pullback hf)) ∧
  (∀ R : BundleCocycle (M := N) (G := G) K J,
    ∃ P : BundleCocycle (M := M) (G := G) I J, Nonempty (BundleIso (P.pullback hf) R))

end Cech

/--
Daniel Grady, https://mathoverflow.net/questions/252219

For every Lie group G and smooth manifold M, does pullback along the projection
from M × ℝ to M induce an equivalence of the groupoids of smooth principal G-bundles?
The paragraph beginning I was under the impression tests homotopy invariance using
this projection. The paragraph beginning This smooth stack classifies
describes the mapping space via smooth bundles and suggests resolving M by a Čech nerve.
Here the mapping space is the nerve of the groupoid of bundles and smooth isomorphisms,
as in Marc Hoyois's comment that the stack is 1-truncated.
https://mathoverflow.net/questions/252219#comment620501_252219

BundleCocycle uses open covers and smooth transition maps. An index universe as large
as the base suffices by choosing a
trivializing open set at each point. A transition from chart j to chart i acts by left
multiplication in the coordinates for a principal right action. BundleIso gives the same
isomorphism in every pair of source and target charts. Local maps are set to the identity
off their domains so that their total representatives agree exactly when the local maps
agree. The bijection on isomorphism sets and existence of isomorphisms to pullbacks
express full faithfulness and essential surjectivity of the projection pullback.

The phrases Lie group and smooth manifold use the finite-dimensional real, Hausdorff,
second-countable conventions, with smoothness of all orders and without boundary.
The real line in the projection
uses its standard chart and the domain uses the product charts.

Control checked in Lean on the one-chart trivial bundle with M = ℝ² and G the additive
group ℝ². At the base origin, the first coordinate of the smooth gauge (x, t) ↦ (t, 0)
takes the values 0 and 1 at t = 0 and t = 1. Every pulled-back gauge takes equal values
at those two points.

Not stated here: the smooth-to-topological comparison and the identification involving
the discrete group are proposed steps in the question, and the description of the fiber
of the shape unit is a follow-up. The statement asks only about homotopy invariance.
-/
theorem main :
    ∀ (m g : ℕ) (M : Type u) (G : Type v)
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (Coord m) M] [IsManifold 𝓘(ℝ, Coord m) ∞ M]
      [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace (Coord g) G] [LieGroup 𝓘(ℝ, Coord g) ∞ G],
      BundlePullbackIsEquivalence (G := G) (J := 𝓘(ℝ, Coord g))
        (contMDiff_fst : ContMDiff (𝓘(ℝ, Coord m).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coord m) ∞
          (Prod.fst : M × ℝ → M)) := by
  sorry

end OMA.S_mo_252219
