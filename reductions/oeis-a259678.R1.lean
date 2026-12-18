import OMAStatements.S_oeis_a259678
import Mathlib

/-!
# A259678, reduction R1: Sun's A259531 conjecture gives the infinitude

A259678 lists the primes of the form `p(k)^2 + p(m)^2` with `k, m > 0`, where `p` is the
partition function A000041.  Zhi-Wei Sun records in A259678 that his conjecture in A259531 —
every positive rational `r` is a ratio `m/n` of positive integers with `p(m)^2 + p(n)^2` prime —
implies that A259678 has infinitely many terms.  This file formalises exactly that transfer.

* `H1` is the A259531 conjecture, restated verbatim (`partitionCount` in the statement files is,
  by definition, `Fintype.card (Nat.Partition ·)`).
* `H2` is the only finiteness input used: the level sets of the map
  `(m, n) ↦ p(m)^2 + p(n)^2` are finite.  This is elementary — `p` grows at least like the
  identity, so `p(x)^2 ≤ v` forces `x ≤ v` — and strictly weaker than the conclusion.
* `main` proves `H1 → H2 → S.Infinite`.  If `S` were finite then, by `H2`, only finitely many
  good pairs `(m, n)` exist, hence only finitely many ratios `m/n`; but `H1` produces a good
  pair for *every* positive rational.

Credit: @MBimrose
-/

namespace OMA.R_oeis_a259678_R1

open OMA.S_oeis_a259678

/-- The positive rationals are infinite: `n ↦ n + 1` is injective and stays positive. -/
private lemma infinite_rat_pos : {r : ℚ | 0 < r}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ) + 1) ?_ ?_
  · intro a b hab
    exact Nat.cast_injective (add_right_cancel hab)
  · intro n
    have h : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    show (0 : ℚ) < (n : ℚ) + 1
    linarith

/-- H1: Sun's conjecture in A259531. -/
def H1 : Prop :=
  ∀ r : ℚ, 0 < r → ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r = (m : ℚ) / n ∧
    (partitionCount m ^ 2 + partitionCount n ^ 2).Prime

/-- H2: the level sets of `(m, n) ↦ p(m)^2 + p(n)^2` are finite. -/
def H2 : Prop :=
  ∀ v : ℕ, {p : ℕ × ℕ | partitionCount p.1 ^ 2 + partitionCount p.2 ^ 2 = v}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259678.main := by
  intro h1 h2 hS
  -- a positive pair whose value is prime gives a term of `S`
  have hvalS : ∀ p : ℕ × ℕ, 0 < p.1 → 0 < p.2 →
      (partitionCount p.1 ^ 2 + partitionCount p.2 ^ 2).Prime →
      partitionCount p.1 ^ 2 + partitionCount p.2 ^ 2 ∈ S := by
    rintro ⟨m, n⟩ hm hn hp
    exact ⟨hp, m, n, hm, hn, rfl⟩
  -- hence only finitely many positive pairs have a prime value, by `H2` and `hS`
  have hKfin : {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      (partitionCount p.1 ^ 2 + partitionCount p.2 ^ 2).Prime}.Finite := by
    have hcover : {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
        (partitionCount p.1 ^ 2 + partitionCount p.2 ^ 2).Prime} ⊆
        ⋃ v ∈ S, {p : ℕ × ℕ | partitionCount p.1 ^ 2 + partitionCount p.2 ^ 2 = v} := by
      intro p hp
      exact Set.mem_iUnion.mpr
        ⟨_, Set.mem_iUnion.mpr ⟨hvalS p hp.1 hp.2.1 hp.2.2, rfl⟩⟩
    exact (Set.Finite.biUnion hS fun v _ => h2 v).subset hcover
  -- so only finitely many ratios occur among good pairs
  have himg : ((fun p : ℕ × ℕ => (p.1 : ℚ) / p.2) ''
      {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
        (partitionCount p.1 ^ 2 + partitionCount p.2 ^ 2).Prime}).Finite :=
    Set.Finite.image (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2) hKfin
  -- but `H1` makes every positive rational occur
  have hsub : {r : ℚ | 0 < r} ⊆ (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2) ''
      {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
        (partitionCount p.1 ^ 2 + partitionCount p.2 ^ 2).Prime} := by
    rintro r hr
    obtain ⟨m, n, hm, hn, hratio, hp⟩ := h1 r hr
    exact ⟨(m, n), ⟨hm, hn, hp⟩, hratio.symm⟩
  exact (Set.Infinite.mono hsub infinite_rat_pos) himg

end OMA.R_oeis_a259678_R1
