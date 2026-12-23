import Mathlib

/-!
# Simple essential loops and removal of finite point sets

Source: https://mathoverflow.net/questions/338070 (Ivan Meir, CC BY-SA 4.0).
The finite-separator proposal is in the author's answer https://mathoverflow.net/a/338071.
Credit: @sturdy4days

The question asks, in particular, to classify counterexamples and gives special
attention to Euclidean subspaces. The theorem below gives a construction preserving
exactly the counterexample status, even after imposing the proposed condition that
deleting any finite set leaves a connected space. In finite dimensions it costs
two extra Euclidean coordinates. It preserves path connectedness as well.

For a pointed set X with basepoint o, take X at height and last coordinate zero.
Add the graph z = dist(x,o) sin(1/t) over the entire half-space t > 0. The height t
and z are the two new coordinates. The set map collapse sends this graph to o.
Only its composition with paths and squares needs to be continuous.

A loop has matching endpoints. Simple means injective on [0,1). Contraction is
through loops with moving basepoint to a constant loop. A counterexample has an
essential loop but no simple essential loop. Connected after deletion refers to
ordinary connectedness, as distinct from path connectedness after deletion.

For instance the classical three-dimensional counterexample described by YCor
at https://mathoverflow.net/a/337947 gives a five-dimensional one with no finite
separator. This application uses the classical example as external input.
The formal theorem establishes the general preservation result.
-/

namespace OMA.S_mo_338070

open unitInterval Set

def IsLoop {V : Type} [TopologicalSpace V] (X : Set V) (f : I → V) : Prop :=
  Continuous f ∧ f 0 = f 1 ∧ ∀ t, f t ∈ X

def Simple {V : Type} (f : I → V) : Prop :=
  Set.InjOn f (Set.Ico 0 1)

def Contracts {V : Type} [TopologicalSpace V] (X : Set V) (f : I → V) : Prop :=
  ∃ H : I × I → V, Continuous H ∧ (∀ s t, H (s,t) ∈ X) ∧
    (∀ t, H (0,t) = f t) ∧ (∀ s, H (s,0) = H (s,1)) ∧ (∀ t, H (1,t) = H (1,0))

def Essential {V : Type} [TopologicalSpace V] (X : Set V) : Prop :=
  ∃ f : I → V, IsLoop X f ∧ ¬ Contracts X f

def SimpleEssential {V : Type} [TopologicalSpace V] (X : Set V) : Prop :=
  ∃ f : I → V, IsLoop X f ∧ Simple f ∧ ¬ Contracts X f

def Counterexample {V : Type} [TopologicalSpace V] (X : Set V) : Prop :=
  Essential X ∧ ¬ SimpleEssential X

abbrev Thick (E : Type) := E × ℝ × ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def foot (x : E) : Thick E := (x,0,0)

def Top (o : E) : Set (Thick E) :=
  {p | 0 < p.2.1 ∧ p.2.2 = dist p.1 o * Real.sin p.2.1⁻¹}

def Pad (X : Set E) (o : E) : Set (Thick E) := foot '' X ∪ Top o

def Wall (o : E) : Set (Thick E) := insert (foot o) (Top o)

noncomputable def collapse (o : E) (p : Thick E) : E :=
  if p.2.1 = 0 then p.1 else o

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
      (X : Set E) (o : E), o ∈ X →
    (∀ A : Set (Thick E), A.Finite → IsConnected (Pad X o \ A)) ∧
    (IsPathConnected (Pad X o) ↔ IsPathConnected X) ∧
    (∀ f, IsLoop (Pad X o) f →
      IsLoop X (collapse o ∘ f) ∧ (Contracts (Pad X o) f ↔ Contracts X (collapse o ∘ f))) ∧
    (Essential (Pad X o) ↔ Essential X) ∧
    (SimpleEssential (Pad X o) ↔ SimpleEssential X) ∧
    (Counterexample (Pad X o) ↔ Counterexample X) := by
  sorry

end OMA.S_mo_338070
