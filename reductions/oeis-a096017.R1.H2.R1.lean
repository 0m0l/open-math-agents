-- Credit: @MBimrose
import OMAReductions.R_oeis_a096017_R1
import Mathlib

/-!
# Reduction of `oeis-a096017.R1.H2`

The target `H2` of the parent reduction states that a unique partition of `n`
into three distinct positive squares, with `n ≡ 1` or `2 (mod 4)`, forces
`n ≤ 2062`.

This file isolates three independent inputs:

* `H1` — the Gauss class-number dictionary for even discriminants `-4n` in the
  two residue classes: the order class number equals
  `4 P* + 2 R* + 2 Z1*` (primitive distinct triples, primitive mixed
  equal-coordinate representations, and primitive distinct binary square
  pairs);
* `H2` — the uniqueness/genus consequence: one distinct positive partition
  bounds the same finite primitive-form count by `12`;
* `H3` — the effective class-number cutoff: in the two residue classes,
  `h(-4n) ≤ 12` implies `n ≤ 2062`.

Combining `H1` and `H2` gives `h(-4n) ≤ 12`; `H3` then gives the desired
numerical cutoff.  The elementary part below proves the small lower bound
`n ≥ 14` for any `n` with `partitions3 n = 1`, and records parity and
uniqueness consequences of a partition.
-/

namespace OMA.R_oeis_a096017_R1_H2_R1

open Finset
open OMA.S_oeis_a096017
open OMA.R_oeis_a096017_R1

/-! ## Elementary combinatorics of distinct three-square partitions -/

/-- The finite set of ordered distinct positive triples representing `m`. -/
private def partitionBox (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun t : ℕ × ℕ × ℕ =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m)

lemma partitions3_eq_partitionBox_card (m : ℕ) :
    partitions3 m = (partitionBox m).card := rfl

/-- A unique partition supplies a triple of positive integers satisfying
`1 ≤ a < b < c` and `a² + b² + c² = m`. -/
lemma exists_triple_of_partitions3_eq_one {m : ℕ} (h : partitions3 m = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧ a ^ 2 + b ^ 2 + c ^ 2 = m := by
  rw [partitions3_eq_partitionBox_card] at h
  rcases Finset.card_eq_one.mp h with ⟨t, ht⟩
  have hmem : t ∈ partitionBox m := by
    rw [ht]
    simp
  rcases t with ⟨a, b, c⟩
  simp only [partitionBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
  rcases hmem with ⟨⟨⟨ha, _⟩, ⟨_, _⟩, _, _⟩, hab, hbc, hsum⟩
  exact ⟨a, b, c, ha, hab, hbc, hsum⟩

/-- Any unique partition is at least the smallest sum of three distinct positive
squares, namely `1² + 2² + 3² = 14`. -/
lemma ge_fourteen_of_partitions3_eq_one {n : ℕ} (h : partitions3 n = 1) :
    14 ≤ n := by
  obtain ⟨a, b, c, ha, hab, hbc, hsum⟩ := exists_triple_of_partitions3_eq_one h
  have hb : 2 ≤ b := by omega
  have hc : 3 ≤ c := by omega
  have ha_sq : 1 ≤ a ^ 2 := by
    rw [pow_two]
    nlinarith
  have hb_sq : 4 ≤ b ^ 2 := by
    rw [pow_two]
    nlinarith
  have hc_sq : 9 ≤ c ^ 2 := by
    rw [pow_two]
    nlinarith
  nlinarith [hsum]

/-- Two admissible triples for the same unique partition are equal. -/
lemma eq_triple_of_partitions3_eq_one {m : ℕ} (h : partitions3 m = 1)
    {a b c a' b' c' : ℕ}
    (h₁ : a < b ∧ b < c ∧ a ^ 2 + b ^ 2 + c ^ 2 = m)
    (h₂ : a' < b' ∧ b' < c' ∧ a' ^ 2 + b' ^ 2 + c' ^ 2 = m)
    (ha : 1 ≤ a) (ha' : 1 ≤ a') : a = a' ∧ b = b' ∧ c = c' := by
  rw [partitions3_eq_partitionBox_card] at h
  rcases Finset.card_eq_one.mp h with ⟨t, ht⟩
  have hmem₁ : (a, b, c) ∈ partitionBox m := by
    simp only [partitionBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨ha, ?_⟩, ⟨by omega, ?_⟩, by omega, ?_⟩, h₁.1, h₁.2.1, h₁.2.2⟩ <;>
      nlinarith [h₁.2.2]
  have hmem₂ : (a', b', c') ∈ partitionBox m := by
    simp only [partitionBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨ha', ?_⟩, ⟨by omega, ?_⟩, by omega, ?_⟩, h₂.1, h₂.2.1, h₂.2.2⟩ <;>
      nlinarith [h₂.2.2]
  rw [ht] at hmem₁ hmem₂
  have e₁ : (a, b, c) = t := by simpa using hmem₁
  have e₂ : (a', b', c') = t := by simpa using hmem₂
  have e : (a, b, c) = (a', b', c') := e₁.trans e₂.symm
  simp only [Prod.mk.injEq] at e
  exact ⟨e.1, e.2.1, e.2.2⟩

/-- Squares modulo `4` are `0` or `1`. -/
private lemma square_mod_four_cases (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hx with h | h | h | h
  · left
    have h4 : 4 ∣ x := Nat.dvd_of_mod_eq_zero h
    rcases h4 with ⟨k, rfl⟩
    have : (4 * k) ^ 2 = 4 * (4 * k ^ 2) := by ring
    rw [this]; omega
  · right
    have hx' : x = 4 * (x / 4) + 1 := by omega
    rw [hx']
    have : (4 * (x / 4) + 1) ^ 2 = 4 * (4 * (x / 4) ^ 2 + 2 * (x / 4)) + 1 := by ring
    rw [this]; omega
  · left
    have hx' : x = 4 * (x / 4) + 2 := by omega
    rw [hx']
    have : (4 * (x / 4) + 2) ^ 2 = 4 * (4 * (x / 4) ^ 2 + 4 * (x / 4) + 1) := by ring
    rw [this]; omega
  · right
    have hx' : x = 4 * (x / 4) + 3 := by omega
    rw [hx']
    have : (4 * (x / 4) + 3) ^ 2 = 4 * (4 * (x / 4) ^ 2 + 6 * (x / 4) + 2) + 1 := by ring
    rw [this]; omega

/-- In the H2 residue classes a representing triple is never all equal:
`3 x²` is `0` or `3` modulo `4`, not `1` or `2`. -/
lemma not_all_equal_of_mod_four_one_or_two {n x : ℕ}
    (hn : n % 4 = 1 ∨ n % 4 = 2) (h : 3 * x ^ 2 = n) : False := by
  have hx := square_mod_four_cases x
  rcases hn with hn | hn <;> rcases hx with hx | hx <;> omega

/-! ## The primitive form counts and class number -/

/-- Primitive unordered distinct positive triples representing `n`. -/
private noncomputable def primTripleCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun t : ℕ × ℕ × ℕ =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧
        Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)).card

/-- Primitive representations `2 x² + z² = n` with `x ≠ z`. -/
private noncomputable def binaryMixedCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p : ℕ × ℕ =>
      p.1 ≠ p.2 ∧ 2 * p.1 ^ 2 + p.2 ^ 2 = n ∧
        Nat.gcd p.1 p.2 = 1)).card

/-- Primitive unordered distinct positive pairs `a < b` with `a² + b² = n`. -/
private noncomputable def binaryPairCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = n ∧
        Nat.gcd p.1 p.2 = 1)).card

/-- Number of primitive reduced positive-definite binary quadratic forms of
discriminant `D < 0`. -/
private noncomputable def reducedFormCount (D : ℤ) : ℕ :=
  if D < 0 then
    let N : ℕ := D.natAbs
    let A : ℤ := ((Nat.sqrt (N / 3) + 1 : ℕ) : ℤ)
    ((Finset.Icc (1 : ℤ) A ×ˢ Finset.Icc (-A) A).filter
      (fun p : ℤ × ℤ =>
        let a := p.1
        let b := p.2
        let c := (b ^ 2 - D) / (4 * a)
        0 < a ∧ 0 < c ∧ 4 * a * c = b ^ 2 - D ∧
          -a ≤ b ∧ b ≤ a ∧ a ≤ c ∧
          ((b.natAbs = a.natAbs ∨ a = c) → 0 ≤ b) ∧
          Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1)).card
  else 0

/-- The order class number of discriminant `-4n`. -/
private noncomputable def classNumberNeg4 (n : ℕ) : ℕ :=
  reducedFormCount (-4 * (n : ℤ))

/-! ## The three inputs -/

/-- `H1`: Gauss class-number dictionary in the two H2 residue classes. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → (n % 4 = 1 ∨ n % 4 = 2) →
    classNumberNeg4 n =
      4 * primTripleCount n + 2 * binaryMixedCount n + 2 * binaryPairCount n

/-- The primitive-triple fibre is a subfamily of all distinct positive
three-square partitions. -/
lemma primTripleCount_le_partitions3 (n : ℕ) :
    primTripleCount n ≤ partitions3 n := by
  rw [partitions3_eq_partitionBox_card]
  unfold primTripleCount partitionBox
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩

/-- `H2`: under uniqueness, each of the two equal-coordinate/binary form
families has at most two primitive members.  This is the genus/uniqueness core,
phrased without reference to class numbers. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n → (n % 4 = 1 ∨ n % 4 = 2) →
    partitions3 n = 1 →
      binaryMixedCount n ≤ 2 ∧ binaryPairCount n ≤ 2

/-- `H3`: effective Watkins/Arno plus conductor cutoff for order class numbers
of discriminants `-4n` in the H2 residue classes. -/
def H3 : Prop :=
  ∀ n : ℕ, (n % 4 = 1 ∨ n % 4 = 2) →
    classNumberNeg4 n ≤ 12 → n ≤ 2062

/-! ## Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_oeis_a096017_R1.H2 := by
  intro hdict hcount hcut n hn hp
  have hn14 : 14 ≤ n := ge_fourteen_of_partitions3_eq_one hp
  obtain ⟨hmixed, hpair⟩ := hcount n hn14 hn hp
  have htriple : primTripleCount n ≤ 1 := by
    calc
      primTripleCount n ≤ partitions3 n := primTripleCount_le_partitions3 n
      _ = 1 := hp
  have hforms : 4 * primTripleCount n + 2 * binaryMixedCount n +
      2 * binaryPairCount n ≤ 12 := by
    nlinarith
  have hclass : classNumberNeg4 n ≤ 12 := by
    rw [hdict n hn14 hn]
    exact hforms
  exact hcut n hn hclass

end OMA.R_oeis_a096017_R1_H2_R1
