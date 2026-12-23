import Mathlib

/-!
# OEIS A249507: full iterated words of the Kolakoski sequence

Source: https://oeis.org/A249507
Credit: @rantech-za

The source states two conjectures, stated here as one conjunction:
(i) there is no bound to the length of the iterated words associated with a single 1
    (a 1 flanked by 2s, the pattern 212) of the Kolakoski sequence A000002;
(ii) the partial sums of A249507 are o(n).

Definitions.
- `kol` is A000002, 1-indexed (built as in `statements/oeis-a249093.lean`).
- `ld n` is A249093(n) = max k with A000002(n+i-1) = A000002(i) for 0 < i ≤ k (direct branch).
- `lr n` is A249094(n) = max k with A000002(n-i+1) = A000002(i) for 0 < i ≤ k (reverse branch);
  the bound k ≤ n keeps every index n + 1 - i at least 1.
- `a n` is A249507(n) = (ld + lr - min(1, ld)) * sign(ld - lr), the %F formula of the entry.
  The %N name prints the same expression for ld and lr (a typo); this file follows %F, which uses
  A249093 for ld and A249094 for lr, and that reading reproduces the whole b-file.
- The length of the full iterated word at a 1 is ld + lr - 1 (the central 1 is shared). Part (i)
  is stated with this length, not with |a n|, so it does not rely on the two branches being unequal.
- `ld` uses sSup; on an unbounded set sSup is 0 in ℕ, which could only happen if A000002 were a
  shift of itself from position n on, so it does not affect the values.
- A249507 has offset 2, so a single 1 means 2 ≤ n with kol (n-1) = 2, kol n = 1, kol (n+1) = 2,
  and partial sums run over 2 ≤ n ≤ N.

Evidence: a Python port of these definitions matches all 99989 terms of b249507.txt
(n = 2..99990). Partial sums are 281, 595 and 1230 at N = 1000, 10000 and 99990; the largest
length at a single 1 up to 99990 is 489. A computable Lean twin of `ld`, `lr` and `a` reproduces
the DATA terms for n = 2..88.

`statements/oeis-a249093.lean` states a different conjecture (every A054352 value occurs as a
direct-branch length), so this file is not a duplicate of it.
-/

namespace OMA.S_oeis_a249507

/-- One generation step: state is (list, run index i); append run i of value 1 if i is even, else 2. -/
def kStep (s : List ℕ × ℕ) : List ℕ × ℕ :=
  (s.1 ++ List.replicate (s.1.getD s.2 0) (if s.2 % 2 = 0 then 1 else 2), s.2 + 1)

/-- Kolakoski sequence A000002, 1-indexed. -/
def kol (n : ℕ) : ℕ :=
  ((kStep^[n] ([1, 2, 2], 2)).1).getD (n - 1) 0

/-- A249093: length of the direct branch starting at position n. -/
noncomputable def ld (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ i, 0 < i → i ≤ k → kol (n + i - 1) = kol i}

/-- A249094: length of the reverse branch starting at position n. -/
noncomputable def lr (n : ℕ) : ℕ :=
  sSup {k : ℕ | k ≤ n ∧ ∀ i, 0 < i → i ≤ k → kol (n + 1 - i) = kol i}

/-- A249507: signed length of the full iterated word at position n. -/
noncomputable def a (n : ℕ) : ℤ :=
  ((ld n + lr n - min 1 (ld n) : ℕ) : ℤ) * Int.sign ((ld n : ℤ) - (lr n : ℤ))

theorem main :
    (∀ B : ℕ, ∃ n : ℕ, 2 ≤ n ∧ kol (n - 1) = 2 ∧ kol n = 1 ∧ kol (n + 1) = 2 ∧
      B < ld n + lr n - 1) ∧
    (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N, (a n : ℝ)) =o[Filter.atTop] (fun N : ℕ => (N : ℝ)) := by
  sorry

end OMA.S_oeis_a249507
