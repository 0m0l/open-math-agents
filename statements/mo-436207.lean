import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Abel

/-!
# Connected mod-two boundaries of codimension two in dimension four
Source: https://mathoverflow.net/questions/436207/do-homologically-trivial-embedded-surfaces-in-4-manifolds-bound-embedded-3-manif
Credit: @Cameron-Lyons

Yes. As in the question [F] is the ordinary mod-two fundamental
class, so F is a closed connected surface. No orientability is
required. This is the integral collar obstruction form of the
problem. The proof header explains the smooth realization and
why connectedness matters.

Trivialize the normal disk bundle. Mod-two null-homology supplies
a degree-one class on the exterior taking value one on meridians,
by the exact sequence and Thom isomorphism. On F × S¹ its class
is λ + u with u the circle generator. The exact issue at the
boundary is to realize λ by the mod-two reduction of a circle
map on F. Its graph then has dual λ + u. A relative transverse
section of the exterior real line bundle gives the required
hypersurface with that graph as boundary, and radial segments
attach it to F. Conversely any bounding hypersurface produces
such a graph for a sufficiently small tube.

We use ordered surface triangles with edges a,b,c = 01,12,02.
The two signed incidences of every edge and connectedness of the
dual graph are stated explicitly. The exterior enters via its
mod-two fundamental chain. Record a simplex by the values of the
exterior cocycle on successive edges. The boundary of a 4-simplex
is the five terms of faces. The staircase product of a triangle
with the meridian loop gives the three terms of prism. Thus bounds
is a finite chain identity, with no smoothness or orientability
data omitted from the obstruction calculation. The identity
holds for every test function vanishing on the zero triple, so
an additional exterior boundary on which the class vanishes is
harmless. The conclusion gives an integral lift and the actual
circle maps on all triangles, agreeing along each identified edge.
-/

namespace OMA.S_mo_436207

open Set Function
open scoped Classical Topology BigOperators

noncomputable section

abbrev Bit := ZMod 2
abbrev Label := Bit × Bit × Bit × Bit

def faces (φ : Bit → Bit → Bit → Bit) (v : Label) :=
  let (a,b,c,d) := v
  φ b c d + φ (a+b) c d + φ a (b+c) d + φ a b (c+d) + φ a b c

def prism (φ : Bit → Bit → Bit → Bit) (a b : Bit) :=
  φ 1 a b + φ a 1 b + φ a b 1

def unitAt {I : Type*} (i : I) : I → ℤ := fun j => if j = i then 1 else 0

variable {T E : Type*} (a b c : T → E)

def cob (x : E → ℤ) (t : T) := x (a t) + x (b t) - x (c t)

def incident (e : E) (t u : T) : Prop :=
  t ≠ u ∧ ∃ r s : ℤ, r^2 = 1 ∧ s^2 = 1 ∧
    cob a b c (unitAt e) = r • unitAt t + s • unitAt u

def closedConnected : Prop :=
  (∀ e, ∃ t u, incident a b c e t u) ∧
  (∃ root, ∀ t, Relation.ReflTransGen (fun v w => ∃ e, incident a b c e v w) root t)

def bounds [Fintype T] (l : E → Bit) : Prop :=
  ∃ chain : List Label, ∀ φ : Bit → Bit → Bit → Bit, φ 0 0 0 = 0 →
    (∑ t, prism φ (l (a t)) (l (b t))) = (chain.map (faces φ)).sum

abbrev CircleCoord := AddCircle (1 : ℝ)

def loop (n : ℤ) (v : ℝ) : CircleCoord := ↑((n : ℝ) * v)

def triangle (p q : ℤ) (z : ℝ × ℝ) : CircleCoord :=
  ↑((p : ℝ)*z.1 + (q : ℝ)*z.2)

def collar (x : E → ℤ) : Prop :=
  (∀ e, Continuous (loop (x e)) ∧ loop (x e) 0 = 0 ∧ loop (x e) 1 = 0) ∧
  ∀ t, Continuous (triangle (x (a t)) (x (c t))) ∧
    ∀ v, triangle (x (a t)) (x (c t)) (v,0) = loop (x (a t)) v ∧
      triangle (x (a t)) (x (c t)) (0,v) = loop (x (c t)) v ∧
      triangle (x (a t)) (x (c t)) (1-v,v) = loop (x (b t)) v

theorem main :
    ∀ [Fintype T] [Fintype E], closedConnected a b c →
      ∀ l : E → Bit, (∀ t, l (a t) + l (b t) = l (c t)) → bounds a b l →
      (∑ t, l (a t) * l (b t)) = 0 ∧
      ∃ x : E → ℤ, cob a b c x = 0 ∧ (∀ e, (x e : Bit) = l e) ∧ collar a b c x := by
  sorry

end

end OMA.S_mo_436207

