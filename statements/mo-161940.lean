import Mathlib

/-!
# Induced graphs of Cayley graph

Source: https://mathoverflow.net/questions/161940

The distance in an induced Cayley subgraph is the minimum length of a
generator word from the starting vertex to the ending vertex whose
successive partial products all stay inside the vertex set. For
disconnected endpoints the minimum is infinity.
-/

namespace OMA.S_mo_161940

def Letter {G : Type*} [Group G] (S : Set G) (s : G) : Prop :=
  s ≠ 1 ∧ (s ∈ S ∨ s⁻¹ ∈ S)

def cayley {G : Type*} [Group G] (S : Set G) : SimpleGraph G where
  Adj u v := Letter S (u⁻¹ * v)
  symm := by
    constructor
    intro u v h
    have e : v⁻¹ * u = (u⁻¹ * v)⁻¹ := by simp
    change Letter S (v⁻¹ * u)
    rw [e]
    rcases h with ⟨hn, hs⟩
    refine ⟨?_, by simpa only [inv_inv, or_comm] using hs⟩
    intro hi
    exact hn (by simpa only [inv_inv, inv_one] using congrArg Inv.inv hi)
  loopless := by
    constructor
    intro u
    simp [Letter]

def stays {G : Type*} [Group G] (S A : Set G) (u : G) : List G → Prop
  | [] => u ∈ A
  | s :: w => u ∈ A ∧ Letter S s ∧ stays S A (u * s) w

theorem main : ∀ {G : Type*} [Group G] (S A : Set G) (u v : A),
    ((cayley S).induce A).edist u v =
      sInf {n : ℕ∞ | ∃ w : List G, stays S A u w ∧
        (u : G) * w.prod = v ∧ (w.length : ℕ∞) = n} := by
  sorry

end OMA.S_mo_161940
