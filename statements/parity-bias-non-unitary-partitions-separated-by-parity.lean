import Mathlib

/-!
# Even-n parity bias between non-unitary partitions with parts separated by parity

Source: https://arxiv.org/abs/2611.38934 (Conjecture 10.1, first part, inequality (10.1); v1)

Alanazi, Kalita, Mahanta and Saikia, Inequalities and Parity Biases involving Partitions with Parts
Separated by Parity. As in Andrews, `P_{yx}^{wz}(n)` is the class of partitions of `n` whose parts
of type `yx` (the subscript) all lie below its parts of type `wz` (the superscript). Each type is
two letters: the first is `e` or `o` (even or odd parts), the second is `u` or `d` (unrestricted or
distinct parts). The non-unitary class `Q_{yx}^{wz}(n)` is the subset of `P_{yx}^{wz}(n)` of the
partitions with no part equal to `1`, and `q_{yx}^{wz}(n)` is its cardinality. In Convention (BW)
(Ballantine and Welch), partitions all of whose parts are of type `wz`, or all of type `yx`, are
included in `P_{yx}^{wz}(n)`. Thus, in Convention (BW), for `n ≥ 1`:
- `q_{od}^{eu}(n)` is the number of partitions of `n` with no part equal to `1`, whose odd parts are
  distinct, whose even parts are unrestricted, and in which every odd part is smaller than every
  even part;
- `q_{ed}^{ou}(n)` is the number of partitions of `n` with no part equal to `1`, whose even parts are
  distinct, whose odd parts are unrestricted, and in which every even part is smaller than every odd
  part.

For example `Q_{od}^{eu}(9) = {(9), (6,3)}` and `Q_{ed}^{ou}(9) = {(9), (7,2), (5,4), (3,3,3)}`.

Conjecture 10.1 (first part). In Convention (BW) we have `q_{od}^{eu}(n) > q_{ed}^{ou}(n)` for all
even `n > 6`.

The paper proves the reverse inequality `q_{ed}^{ou}(n) > q_{od}^{eu}(n)` for all odd `n > 7`
(Theorem 1.12), and notes that (10.1) fails for `n = 6`, where both counts equal `3`.

Conventions:
- A partition of `n` is Mathlib's `Nat.Partition n`: a multiset `parts` of positive integers with
  sum `n`. Odd and even are Mathlib's `Odd` and `Even` on `ℕ`.
- No part equal to `1`: `1 ∉ p.parts`.
- Distinct odd parts (resp. distinct even parts): the multiset of odd (resp. even) parts has no
  repeated element (`Multiset.Nodup` of the filtered multiset); the other parity is unrestricted.
- Parts separated by parity: for `Q_{od}^{eu}`, every odd part `a` and every even part `b` satisfy
  `a < b`; for `Q_{ed}^{ou}`, every even part `a` and every odd part `b` satisfy `a < b`. This is
  required of all pairs of parts, so it holds vacuously for partitions with parts of one parity only:
  this is Convention (BW), in which such partitions are excluded from neither class. They must still
  satisfy the distinctness condition of the class: `(2,2,2)` is in `Q_{od}^{eu}(6)` but not in
  `Q_{ed}^{ou}(6)`. Strict and non-strict comparison agree here, as an odd part never equals an even
  part.
- `n` ranges over `ℕ`; the hypotheses `Even n` and `6 < n` give exactly `n = 8, 10, 12, ...`.
- The problem asks whether the inequality holds for every even `n > 6`; the source conjectures that
  it does, and `main` states that positive answer, written as `qEdOu n < qOdEu n`.

Not stated here: the second part of Conjecture 10.1 (in Convention (A), `q_{ed}^{ou}(n) >
q_{od}^{eu}(n)` for all odd `n > 15`) and the other results and conjectures of the paper.

Credit: @cenyejinxi
-/

namespace OMA.S_parity_bias_non_unitary_partitions_separated_by_parity

/-- `Q_{od}^{eu}(n)` in Convention (BW): the partitions of `n` with no part equal to `1`, whose odd
parts are distinct, and in which every odd part is smaller than every even part. -/
def QodEu (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p =>
    1 ∉ p.parts ∧ (p.parts.filter Odd).Nodup ∧
      ∀ a ∈ p.parts, ∀ b ∈ p.parts, Odd a → Even b → a < b

/-- `Q_{ed}^{ou}(n)` in Convention (BW): the partitions of `n` with no part equal to `1`, whose even
parts are distinct, and in which every even part is smaller than every odd part. -/
def QedOu (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p =>
    1 ∉ p.parts ∧ (p.parts.filter Even).Nodup ∧
      ∀ a ∈ p.parts, ∀ b ∈ p.parts, Even a → Odd b → a < b

/-- `q_{od}^{eu}(n)`: the number of partitions in `Q_{od}^{eu}(n)`. -/
def qOdEu (n : ℕ) : ℕ := (QodEu n).card

/-- `q_{ed}^{ou}(n)`: the number of partitions in `Q_{ed}^{ou}(n)`. -/
def qEdOu (n : ℕ) : ℕ := (QedOu n).card

/-- Conjecture 10.1, first part: in Convention (BW), `q_{od}^{eu}(n) > q_{ed}^{ou}(n)` for every
even `n > 6`. -/
theorem main : ∀ n : ℕ, Even n → 6 < n → qEdOu n < qOdEu n := by
  sorry

end OMA.S_parity_bias_non_unitary_partitions_separated_by_parity
