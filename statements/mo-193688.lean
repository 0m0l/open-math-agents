import Mathlib

namespace OMA.S_mo_193688

universe u

variable (k : Type u) [Field k] (p : ℕ) [NeZero p]

-- Strict diagrams on finite free spaces with two commuting cyclic actions.
-- The first is used for Tate theory and the second is the action in question.
structure Diagram where
  obj : ℕ → ModuleCat.{u} k
  map : ∀ {m n : ℕ}, Matrix (Fin n) (Fin m) k → ZMod p → ZMod p → obj m →ₗ[k] obj n

variable {k p}

def IsDiagram (X : Diagram k p) : Prop :=
  (∀ n, X.map (1 : Matrix (Fin n) (Fin n) k) 0 0 = LinearMap.id) ∧
  ∀ {l m n : ℕ} (A : Matrix (Fin m) (Fin l) k) (B : Matrix (Fin n) (Fin m) k)
    (a b c d : ZMod p),
    X.map (B * A) (c + a) (d + b) = (X.map B c d).comp (X.map A a b)

def act (X : Diagram k p) (n : ℕ) (a : ZMod p) : Module.End k (X.obj n) :=
  X.map 1 a 0

-- Trace maps are precisely the equivariant maps factoring through projectives.
def StableId (X : Diagram k p) (n : ℕ) (f : Module.End k (X.obj n)) : Prop :=
  ∃ h : Module.End k (X.obj n), ∀ x : X.obj n,
    f x = x + ∑ a : ZMod p, act X n a (h (act X n (-a) x))

-- A natural transformation which is a stable equivalence at every object.
-- Only the internal action is required to commute with the local inverses.
def WeakEquiv (X Y : Diagram k p) : Prop :=
  IsDiagram X ∧ IsDiagram Y ∧
  ∃ f : ∀ n, X.obj n →ₗ[k] Y.obj n,
    (∀ {m n : ℕ} (A : Matrix (Fin n) (Fin m) k) (a b : ZMod p),
      (f n).comp (X.map A a b) = (Y.map A a b).comp (f m)) ∧
    ∀ n, ∃ g : Y.obj n →ₗ[k] X.obj n,
      (∀ a, g.comp (act Y n a) = (act X n a).comp g) ∧
      StableId X n (g.comp (f n)) ∧ StableId Y n ((f n).comp g)

variable (k p)

-- Tensor powers in the word basis. Setting t to zero forgets the second rotation.
noncomputable def power (t : ZMod p) : Diagram k p where
  obj n := ModuleCat.of k ((ZMod p → Fin n) → k)
  map {m n} A a b :=
    Matrix.mulVecLin (fun (i : ZMod p → Fin n) (j : ZMod p → Fin m) =>
      ∏ r : ZMod p, A (i r) (j (r + a + t * b)))

-- Perf(k) is the stable envelope of finite free spaces, so restriction of
-- exact functors to them is fully faithful. In stable k[Cₚ]-modules the
-- trivial module k is a compact generator with endomorphism ring T(k),
-- and mapping out of k computes Tate invariants.
-- Zigzags in the diagram category retain homotopy coherent naturality.
theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p],
    Relation.EqvGen WeakEquiv (power k p 1) (power k p 0) := by sorry

end OMA.S_mo_193688
