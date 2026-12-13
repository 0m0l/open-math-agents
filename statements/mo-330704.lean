import Mathlib

/-!
# Exact finite-state method for the constrained balls-into-bins minimum-time problem

Source: https://mathoverflow.net/questions/330704
Credit: @jaredwilder

READING CHOICES:
- The input has n labeled bins of common even capacity c and m available balls; q is the desired positive integer expected-bin threshold.
- A state is the occupancy vector of n bins, each in the range 0 through c. Initially all bins are empty.
- At every step, independently choose uniformly from precisely those bins whose occupancy is strictly less than c.
- The exact conditional expected count for threshold t is recursively calculated as a rational number by averaging over the non-full next states; full states remain unchanged.
- The two thresholds are c/2 and c. This treats both questions in the source rather than a special case.
- The theorem gives finite exact algorithms to locate the least number of placements for expected occupancy count at least q and proves that least times never exceed n*c.
- The input ball budget m may be insufficient; the theorem exactly characterizes whether either threshold is reachable within the supplied m balls.
- This is an exact finite-state recurrence and existence/minimality certificate, not a closed-form asymptotic bound or a complexity claim.
-/

namespace OMA.S_mo_330704

abbrev BinState (n c : ℕ) := Fin n → Fin (c + 1)

def available (n c : ℕ) (s : BinState n c) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (s i).val < c)

def advance (n c : ℕ) (s : BinState n c) (i : Fin n) : BinState n c :=
  fun j => ⟨min c ((s j).val + if j = i then 1 else 0), by omega⟩

def above (n c t : ℕ) (s : BinState n c) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => t ≤ (s i).val)).card

def expected (n c t : ℕ) : ℕ → BinState n c → ℚ
  | 0, s => (above n c t s : ℚ)
  | k + 1, s =>
      if h : (available n c s).Nonempty then
        (∑ i ∈ available n c s, expected n c t k (advance n c s i)) /
          ((available n c s).card : ℚ)
      else (above n c t s : ℚ)

def deficit (n c : ℕ) (s : BinState n c) : ℕ :=
  Finset.univ.sum (fun i : Fin n => c - (s i).val)

def initialState (n c : ℕ) : BinState n c :=
  fun _i => ⟨0, Nat.zero_lt_succ c⟩

/-- The exact state recurrence finds the earliest placement count attaining the
required expected number of half-full and full bins; its feasibility relative
to the m-ball budget is equivalent to this computed minimum not exceeding m. -/
theorem main : ∀ (m n c q : ℕ), n ≤ m → 0 < q → q ≤ n → Even c →
    ∃ kHalf kFull : ℕ,
      kHalf ≤ n*c ∧
      (q : ℚ) ≤ expected n c (c/2) kHalf (initialState n c) ∧
      (∀ j : ℕ, j < kHalf → ¬ ((q : ℚ) ≤ expected n c (c/2) j (initialState n c))) ∧
      (kHalf ≤ m ↔ ∃ j : ℕ, j ≤ m ∧ (q : ℚ) ≤ expected n c (c/2) j (initialState n c)) ∧
      kFull ≤ n*c ∧
      (q : ℚ) ≤ expected n c c kFull (initialState n c) ∧
      (∀ j : ℕ, j < kFull → ¬ ((q : ℚ) ≤ expected n c c j (initialState n c))) ∧
      (kFull ≤ m ↔ ∃ j : ℕ, j ≤ m ∧ (q : ℚ) ≤ expected n c c j (initialState n c)) := by
  sorry

end OMA.S_mo_330704
