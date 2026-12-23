import OMAStatements.S_mo_350784

/-!
# Sun's conjecture on `k^(k+1) + (k+1)^k` modulo `p`: the two sides of the estimate

For a prime `p`, `w p` is the number of residue classes modulo `p` hit by
`k^(k+1) + (k+1)^k` for `k < p`. The conjecture is `w p = (1 - e^-1) p + O(sqrt p)`. The two
sides of this two-sided estimate are independent problems about the value set of the map:

* `H1` (upper bound): the value set is never much larger than the expected size,
  `w p <= (1 - e^-1) p + C sqrt p` for every prime `p`, with one constant `C`.
* `H2` (lower bound): the value set is never much smaller,
  `(1 - e^-1) p - C sqrt p <= w p` for every prime `p`, with one constant `C`.

`main` combines the two constants into one and proves the absolute-value estimate.
-/

namespace OMA.R_mo_350784_R1

open OMA.S_mo_350784

/-- The upper bound: one constant bounds the excess of `w p` over `(1 - e^-1) p` by `C sqrt p`
for every prime `p`. -/
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime →
  (w p : ℝ) ≤ (1 - Real.exp (-1)) * p + C * Real.sqrt p

/-- The lower bound: one constant bounds the deficit of `w p` below `(1 - e^-1) p` by `C sqrt p`
for every prime `p`. -/
def H2 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime →
  (1 - Real.exp (-1)) * p - C * Real.sqrt p ≤ (w p : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_350784.main := by
  intro ⟨C1, hC1, h1⟩ ⟨C2, hC2, h2⟩
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, fun p hp => ?_⟩
  rw [abs_le]
  have hs : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hc2 : C2 * Real.sqrt (p : ℝ) ≤ max C1 C2 * Real.sqrt (p : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hs
  have hc1 : C1 * Real.sqrt (p : ℝ) ≤ max C1 C2 * Real.sqrt (p : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hs
  have hlower := h2 p hp
  have hupper := h1 p hp
  constructor <;> linarith

end OMA.R_mo_350784_R1
