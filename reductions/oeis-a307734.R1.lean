import OMAStatements.S_oeis_a307734
import Mathlib

/-!
# A307734 via repeated multiplicities

Starting with the multiset of nonzero prime exponents, replace each distinct
value by its multiplicity. H1 gives a triangular bound on the width after
two rounds and identifies the exact cutoff for width greater than one.
H2 asks whether factorials can sustain this width for arbitrarily many
rounds. This distribution question remains open.

Sources: https://oeis.org/A307734 and https://oeis.org/A181819.
The multiset reformulation and growth heuristic are due to @zhoubobby
on the A307734 desk (2026-12-05).
-/

namespace OMA.R_oeis_a307734_R1
open OMA.S_oeis_a307734

/-- Two-round contraction and the exact stopping law for every input above one. -/
def H1 : Prop := ∀ m : ℕ, 1 < m →
  let μ : Multiset ℕ → Multiset ℕ := fun s => s.toFinset.val.map (fun x => s.count x)
  let w : ℕ → ℕ := fun j => (μ^[j] (m.primeFactors.val.map fun p => m.factorization p)).card
  (∀ j, w (j+2) * (w (j+2)+1) ≤ 2 * w j) ∧
  ∃ n : ℕ, hasDepth m n ∧ ∀ j : ℕ, (1 < w j ↔ j + 2 < n)

/-- At each round some factorial still has at least two entries. -/
def H2 : Prop := ∀ j : ℕ, ∃ k : ℕ, 2 ≤ k ∧
  let μ : Multiset ℕ → Multiset ℕ := fun s => s.toFinset.val.map (fun x => s.count x)
  1 < (μ^[j] (k.factorial.primeFactors.val.map fun p => k.factorial.factorization p)).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307734.main := by
  intro law escape
  apply Set.infinite_of_forall_exists_gt
  intro j
  obtain ⟨k,hk,h⟩ := escape j
  obtain ⟨n,hd,hw⟩ := (law k.factorial (Nat.one_lt_factorial.mpr hk)).2
  have hn := (hw j).mp h
  refine ⟨n, ?_, by omega⟩
  have hs : {i : ℕ | 0 < i ∧ hasDepth i.factorial n}.Nonempty := ⟨k,by omega,hd⟩
  exact (Nat.sInf_mem hs).1.ne'

end OMA.R_oeis_a307734_R1
