import Mathlib

/-!
Source: https://oeis.org/A385156

An exact component-counting formula for the sequence at every positive index.
The graph conditions use modular primeness, splitness, degree one in each of
the graph and its complement, and induced five-vertex paths on either side.
The formula uses only permutations, subsets of an explicit family of
equations, and connectivity of finite equality graphs.
-/

namespace OMA.S_oeis_a385156

open scoped Classical

abbrev V (n : ℕ) := Fin n
abbrev Key (n : ℕ) := (V n × V n) ⊕ Bool
abbrev edge {n : ℕ} (u v : V n) : Key n := .inl (u,v)
abbrev pin {n : ℕ} (b : Bool) : Key n := .inr b

def Module {n : ℕ} (G : SimpleGraph (V n)) (s : Finset (V n)) : Prop :=
  ∀ w ∉ s, ∀ u ∈ s, ∀ v ∈ s, G.Adj w u ↔ G.Adj w v

def Side {n : ℕ} (G : SimpleGraph (V n)) (b : Bool) : SimpleGraph (V n) :=
  if b then G else Gᶜ

def Good {n : ℕ} (G : SimpleGraph (V n)) : Prop :=
  (∀ s : Finset (V n), 2 ≤ s.card → s.card < n → ¬ Module G s) ∧
  (¬ ∃ s : Finset (V n), G.IsClique (s : Set (V n)) ∧
    G.IsIndepSet ((s : Set (V n))ᶜ)) ∧
  (∀ (b : Bool) (v : V n), ¬ ∃! w, (Side G b).Adj v w) ∧
  (∀ b : Bool, ¬ Nonempty (SimpleGraph.pathGraph 5 ↪g Side G b))

abbrev Admissible (n : ℕ) := {G : SimpleGraph (V n) // Good G}

def isoSetoid (n : ℕ) : Setoid (Admissible n) where
  r G H := Nonempty (G.val ≃g H.val)
  iseqv := ⟨fun _ => ⟨⟨Equiv.refl _, Iff.rfl⟩⟩,
    fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

noncomputable def a (n : ℕ) : ℕ := Nat.card (Quotient (isoSetoid n))

abbrev Modules (n : ℕ) := {s : Finset (V n) // 2 ≤ s.card ∧ s.card < n}
abbrev NamedNeighbor (n : ℕ) := {p : V n × V n // p.1 ≠ p.2}
abbrev Events (n : ℕ) := Modules n ⊕
  (Finset (V n) ⊕ ((NamedNeighbor n × Bool) ⊕ ((Fin 5 ↪ V n) × Bool)))

/-- Every possible obstruction is represented by simultaneous equalities
between edge bits and the two distinguished bits. -/
noncomputable def event {n : ℕ} : Events n → Key n → Key n → Prop
  | .inl s, i, j =>
      ∃ w ∉ s.val, ∃ u ∈ s.val, ∃ v ∈ s.val, i = edge w u ∧ j = edge w v
  | .inr (.inl s), i, j =>
      ∃ u v : V n, u ≠ v ∧ i = edge u v ∧
        ((u ∈ s ∧ v ∈ s ∧ j = pin true) ∨ (u ∉ s ∧ v ∉ s ∧ j = pin false))
  | .inr (.inr (.inl (p,b))), i, j =>
      ∃ w : V n, w ≠ p.val.1 ∧ i = edge p.val.1 w ∧
        j = pin (if w = p.val.2 then b else !b)
  | .inr (.inr (.inr (e,b))), i, j =>
      ∃ u v : Fin 5, u ≠ v ∧ i = edge (e u) (e v) ∧
        j = pin (if (SimpleGraph.pathGraph 5).Adj u v then b else !b)

def shape {n : ℕ} (i j : Key n) : Prop :=
  (∃ u : V n, i = edge u u ∧ j = pin false) ∨
  (∃ u v : V n, i = edge u v ∧ j = edge v u)

def permutation {n : ℕ} (p : Equiv.Perm (V n)) (i j : Key n) : Prop :=
  ∃ u v : V n, i = edge u v ∧ j = edge (p u) (p v)

def equations {n : ℕ} (p : Equiv.Perm (V n)) (s : Finset (Events n))
    (i j : Key n) : Prop :=
  shape i j ∨ permutation p i j ∨ ∃ b ∈ s, event b i j

abbrev Components {n : ℕ} (p : Equiv.Perm (V n)) (s : Finset (Events n)) :=
  Quotient (Relation.EqvGen.setoid (equations p s))

def freeComponents {n : ℕ} (p : Equiv.Perm (V n)) (s : Finset (Events n)) :=
  {c : Components p s //
    c ≠ Quotient.mk _ (pin false : Key n) ∧ c ≠ Quotient.mk _ (pin true : Key n)}

noncomputable def fittingCount {n : ℕ} (p : Equiv.Perm (V n)) (s : Finset (Events n)) : ℕ :=
  if (Quotient.mk _ (pin false : Key n) : Components p s) = Quotient.mk _ (pin true : Key n)
  then 0 else 2 ^ Nat.card (freeComponents p s)

noncomputable def formula (n : ℕ) : ℤ := by
  classical
  exact ∑ p : Equiv.Perm (V n), ∑ s ∈ (Finset.univ : Finset (Events n)).powerset,
    (-1 : ℤ) ^ s.card * (fittingCount p s : ℤ)

theorem main : ∀ n : ℕ, ((n.factorial * a n : ℕ) : ℤ) = formula n := by
  sorry

end OMA.S_oeis_a385156
