import Mathlib

/-!
# Uniqueness of the fundamental Kempe-locking configuration

Source: https://mathoverflow.net/questions/334039
Reference: https://www.mdpi.com/2227-7390/6/12/309 (Definitions 1–2 and Figure 3)
Credit: @shingokmg

A spherical triangulation is represented by the cyclic orders of the darts
at its vertices. Its face cycles have length three and its Euler
characteristic is two. A subconfiguration must preserve the two endpoints.
-/

namespace OMA.S_mo_334039

def faceNext {V : Type} {T : SimpleGraph V} (rotate : Equiv.Perm T.Dart)
    (d : T.Dart) : T.Dart :=
  rotate d.symm

structure SphereTriangulation {n : ℕ} (T : SimpleGraph (Fin n)) where
  rotate : Equiv.Perm T.Dart
  vertex_orbits : ∀ d e : T.Dart, d.fst = e.fst ↔
    ∃ j : ℕ, (rotate : T.Dart → T.Dart)^[j] d = e
  triangular : ∀ d : T.Dart, (faceNext rotate)^[3] d = d ∧ faceNext rotate d ≠ d
  euler : Nat.card T.Dart + 12 = 6 * n
  four_connected : ∀ removed : Finset (Fin n), removed.card < 4 →
    (T.induce {v | v ∉ removed}).Connected

def KempeLocked {V : Type} {T : SimpleGraph V} (d : T.Dart) : Prop :=
  let G := T.deleteEdges {d.edge}
  ∀ color : V → Fin 4, (∀ v w, G.Adj v w → color v ≠ color w) →
    color d.fst = color d.snd → ∀ other : Fin 4, other ≠ color d.fst →
    let S : Set V := {v | color v = color d.fst ∨ color v = other}
    ∃ x y : S, x.val = d.fst ∧ y.val = d.snd ∧ (G.induce S).Reachable x y

def configurationVertices {n : ℕ} {T : SimpleGraph (Fin n)}
    (r : SphereTriangulation T) (d : T.Dart) : Set (Fin n) :=
  {v | v ≠ (faceNext r.rotate d).snd ∧ v ≠ (faceNext r.rotate d.symm).snd}

def IsConfiguration {V : Type} (H : SimpleGraph V) (x y : V) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (r : SphereTriangulation T) (d : T.Dart),
    5 ≤ n ∧ KempeLocked d ∧
    ∃ e : H ≃g (T.deleteEdges {d.edge}).induce (configurationVertices r d),
      (e x).val = d.fst ∧ (e y).val = d.snd

def IsFundamental {V : Type} (H : SimpleGraph V) (x y : V) : Prop :=
  IsConfiguration H x y ∧
  ¬ ∃ (W : Type) (K : SimpleGraph W) (u v : W) (f : W ↪ V),
    IsConfiguration K u v ∧ f u = x ∧ f v = y ∧
    (∀ a b, K.Adj a b → H.Adj (f a) (f b)) ∧
    (¬ Function.Surjective f ∨ ∃ a b, H.Adj (f a) (f b) ∧ ¬ K.Adj a b)

/-- Vertices 0 and 1 are x and y. Vertices 2–5 are a, b, c, d.
Vertices 6–9 are the left, upper, lower and right inner vertices. -/
def birkhoffDiamond : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet
    {s(0, 2), s(0, 4), s(0, 6), s(1, 3), s(1, 5), s(1, 9),
      s(2, 3), s(4, 5), s(2, 6), s(2, 7), s(3, 7), s(3, 9),
      s(4, 6), s(4, 8), s(5, 8), s(5, 9), s(6, 7), s(6, 8),
      s(9, 7), s(9, 8), s(7, 8)}

theorem main : ∀ (V : Type) (H : SimpleGraph V) (x y : V), IsFundamental H x y →
    ∃ e : birkhoffDiamond ≃g H, e 0 = x ∧ e 1 = y := by
  sorry

end OMA.S_mo_334039
