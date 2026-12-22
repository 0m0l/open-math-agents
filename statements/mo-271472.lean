import Mathlib

namespace OMA.S_mo_271472

def triDistinct {V : Type*} (t : V × V × V) : Prop :=
  t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1

def edgeCount {V : Type*} [DecidableEq V] (T : Finset (V × V × V)) (u v : V) : ℕ :=
  (T.filter (fun t =>
    (t.1 = u ∧ t.2.1 = v) ∨ (t.2.1 = u ∧ t.2.2 = v) ∨ (t.2.2 = u ∧ t.1 = v))).card

def mapTri {N V : Type*} (φ : N → V) (t : N × N × N) : V × V × V :=
  (φ t.1, φ t.2.1, φ t.2.2)

def triVerts {V : Type*} [DecidableEq V] (t : V × V × V) : Finset V :=
  {t.1, t.2.1, t.2.2}

def sharesEdge {N : Type*} [DecidableEq N] (F : Finset (N × N × N))
    (f₁ f₂ : N × N × N) : Prop :=
  f₁ ∈ F ∧ f₂ ∈ F ∧ 2 ≤ (triVerts f₁ ∩ triVerts f₂).card

theorem main :
    ∃ T : Finset (Fin 7 × Fin 7 × Fin 7),
      T.Nonempty ∧
      (∀ t ∈ T, triDistinct t) ∧
      (∀ u v : Fin 7, edgeCount T u v = edgeCount T v u) ∧
      (∀ (N : Type) [DecidableEq N] (F : Finset (N × N × N)) (φ : N → Fin 7),
        (∀ f₁ ∈ F, ∀ f₂ ∈ F, Relation.ReflTransGen (sharesEdge F) f₁ f₂) →
        F.image (mapTri φ) ≠ T) := by
  sorry

end OMA.S_mo_271472
