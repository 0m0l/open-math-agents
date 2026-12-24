import Mathlib

/-!
# Minimum untruncated offset for rainbow partite matchings

Kupavskii and Popova, Problem 24, using the strict inequalities in
Saengrungkongka, Definition 1.1 and Open Question 1.3 (arXiv:2508.07331).

The answer is given by a finite arithmetic formula. Its precomputation
depends on s and k only. It can be very large. For each fixed s,k and
all n with n + 1 - s at least 2 s^k, it uses just one list of digits
as polynomial coefficients in n + 1 - s, then subtracts (s-1)n^(k-1).

The rank profiles index permutations of the s labels in each of the last
k-1 parts. A table selects a nonempty subset of labels at every profile.
There is no test for a rainbow matching in the numerical formula.
Source: https://arxiv.org/html/2502.03105v2#S8
Credit: @asieke
-/

namespace OMA.S_rainbow_partite_matching_exact_minimum_offset

/-- One tuple from each color with distinct entries in every part. -/
def Rainbow {n s k : ℕ} (F : Fin s → Finset (Fin k → Fin n)) : Prop :=
  ∃ e : Fin s → Fin k → Fin n, (∀ i, e i ∈ F i) ∧
    ∀ j, Function.Injective (fun i => e i j)

/-- The d = k - 1 rows of ranks, each running from 0 to s - 1. -/
abbrev Profile (s d : ℕ) := Fin d → Equiv.Perm (Fin s)

/-- An unrestricted choice of a nonempty set of colors for each profile. -/
abbrev Table (s d : ℕ) := Profile s d → {I : Finset (Fin s) // I.Nonempty}

/-- A profile contributes a bound at x if it selects i and its column for i is at most x. -/
def height {s d : ℕ} (n : ℕ) (B : Table s d) (i : Fin s) (x : Fin d → Fin s) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Profile s d)).Nonempty)
    (fun p => if i ∈ (B p).val ∧ ∀ j, p j i ≤ x j then (B p).val.card - 1 else n)

/-- Only the top rank represents more than one possible value when n > s. -/
def width {s : ℕ} (n : ℕ) (a : Fin s) : ℕ :=
  if a.val + 1 = s then n + 1 - s else 1

/-- Sum of the allowed line lengths, weighted by the multiplicities of the ranks. -/
def volume {s d : ℕ} (n : ℕ) (B : Table s d) (i : Fin s) : ℕ :=
  ∑ x : Fin d → Fin s, (∏ j, width n (x j)) * height n B i x


/-- The base at which the coefficients fit without carrying. Here k = d + 1. -/
def pivot (s d : ℕ) := 2 * s ^ (d + 1)

/-- Add the nonnegative complement of each prescribed threshold slope. -/
def score {s d : ℕ} (m : ℕ) (B : Table s d) (i : Fin s) : ℕ :=
  volume m B i + (s - 1 - i.val) * m ^ d

/-- A finite sum of products of zeroes and ones. -/
def countAt (s d m q : ℕ) : ℕ :=
  ∑ B : Table s d, ∏ i : Fin s, if q < score m B i then 1 else 0

/-- A fixed table of integers indexed by b from 0 to the pivot.
Each entry is a sum of indicators. Its ranges depend only on s and d. -/
def precalc (s d : ℕ) (b : Fin (pivot s d + 1)) : ℕ :=
  let m := s - 1 + b.val
  ∑ q ∈ Finset.range (2 * (s - 1 + pivot s d) ^ (d + 1)),
    if countAt s d m q = 0 then 0 else 1

/-- Evaluate one precomputed digit string at the actual width of the top rank.
Below the pivot the base stays unchanged. -/
def offset (n s d : ℕ) : ℕ :=
  let w := n + 1 - s
  let b : Fin (pivot s d + 1) := ⟨min w (pivot s d), Nat.lt_succ_of_le (min_le_right _ _)⟩
  Nat.ofDigits w (Nat.digits b.val (precalc s d b)) - (s - 1) * n ^ d

/-- The families are indexed from zero. The threshold is strict and untruncated. -/
theorem main : ∀ n s k : ℕ, 1 ≤ k → 1 ≤ s → s ≤ n →
    IsLeast {c : ℕ | ∀ F : Fin s → Finset (Fin k → Fin n),
      (∀ i, c + i.val * n ^ (k - 1) < (F i).card) → Rainbow F}
      (offset n s (k - 1)) := by
  sorry

end OMA.S_rainbow_partite_matching_exact_minimum_offset
