import Mathlib

/-!
# On the openness of the idempotent barycenter map related to a t-norm

Source: https://arxiv.org/html/2403.12708v1

We formalize the two openness claims in the original abstract (Theorem 4.4,
items (2) and (3), and Corollary 4.5). For every continuous t-norm, the
idempotent barycenter map of a max-t-norm convex compact subset of a power
of the unit interval is open if and only if the binary max-t-norm convex
combination map is open. For every compact Hausdorff space, the idempotent
barycenter map of its space of idempotent measures is open.

Idempotent measures carry the topology of pointwise convergence on continuous
unit-interval-valued functions. The barycenter map is specified by its
coordinate evaluations in the ambient power.
-/

namespace OMA.S_arxiv_2403_12708

open scoped unitInterval

structure TNorm where
  op : I → I → I
  cont : Continuous (fun p : I × I => op p.1 p.2)
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  comm : ∀ a b, op a b = op b a
  mono : ∀ b, Monotone (fun a => op a b)
  unit : ∀ a, op a 1 = a

def scale {X : Type} [TopologicalSpace X] (t : TNorm) (a : I) (f : C(X, I)) :
    C(X, I) :=
  ⟨fun x => t.op a (f x), t.cont.comp (continuous_const.prodMk f.continuous)⟩

def joinMap {X : Type} [TopologicalSpace X] (f g : C(X, I)) : C(X, I) :=
  ⟨fun x => max (f x) (g x), f.continuous.max g.continuous⟩

def measureSet (t : TNorm) (X : Type) [TopologicalSpace X] :
    Set (C(X, I) → I) :=
  {m | m (ContinuousMap.const X 1) = 1 ∧
    (∀ a f, m (scale t a f) = t.op a (m f)) ∧
    (∀ f g, m (joinMap f g) = max (m f) (m g))}

abbrev Measures (t : TNorm) (X : Type) [TopologicalSpace X] :=
  ↥(measureSet t X)

abbrev Weights := {p : I × I // max p.1 p.2 = 1}

def combine {ι : Type} (t : TNorm) (x y : ι → I) (w : Weights) : ι → I :=
  fun i => max (t.op w.val.1 (x i)) (t.op w.val.2 (y i))

def MaxConvex {ι : Type} (t : TNorm) (K : Set (ι → I)) : Prop :=
  ∀ (x y : K) (w : Weights), combine t x.val y.val w ∈ K

def convexCombination {ι : Type} {t : TNorm} {K : Set (ι → I)}
    (h : MaxConvex t K) (p : K × K × Weights) : K :=
  ⟨combine t p.1.val p.2.1.val p.2.2, h p.1 p.2.1 p.2.2⟩

def coordinate {ι : Type} (K : Set (ι → I)) (i : ι) : C(K, I) :=
  ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩

def OpenBarycenter {ι : Type} (t : TNorm) (K : Set (ι → I)) : Prop :=
  ∃ b : Measures t K → K,
    (∀ m i, (b m).val i = m.val (coordinate K i)) ∧ IsOpenMap b

theorem main :
    (∀ (t : TNorm) (ι : Type) (K : Set (ι → I)), IsCompact K →
      ∀ h : MaxConvex t K, OpenBarycenter t K ↔ IsOpenMap (convexCombination h)) ∧
    (∀ (t : TNorm) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      OpenBarycenter t (measureSet t X)) := by
  sorry

end OMA.S_arxiv_2403_12708
