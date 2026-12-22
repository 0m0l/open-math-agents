import Mathlib

/-!
# Counting the number of ordered pairs in a permutohedron

Source: https://mathoverflow.net/questions/176061

Count strict comparable pairs by testing inclusion of inversion sets on
values. This replaces path searches in the permutohedron by finite subset
tests.
-/

namespace OMA.S_mo_176061

open Finset Relation

def inversions {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun ab => ab.1 < ab.2 ∧ p.symm ab.2 < p.symm ab.1

def descends {n : ℕ} (p q : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j : Fin n, j.val = i.val + 1 ∧ p i < p j ∧ q = (Equiv.swap i j).trans p

def comparableCount (n : ℕ) : ℕ :=
  ((univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).filter
    fun pq => inversions pq.1 ⊂ inversions pq.2).card

theorem main : ∀ n : ℕ,
    (∀ p q : Equiv.Perm (Fin n), TransGen descends p q ↔
      inversions p ⊂ inversions q) ∧
    Nat.card {pq : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
      TransGen descends pq.1 pq.2} = comparableCount n := by
  sorry

end OMA.S_mo_176061
