import OMAReductions.R_mo_509986_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_509986_R1_H2_R1

/-!
# Sub-reduction of `mo-509986.R1.H2` (Wieferich prime sparsity)

`H1` (open core): the Wieferich prime counting function grows at most like `log log Y`,
`W(Y) ≤ C * (log₂ log₂ Y + 1)` (heuristically `W(Y) ~ log log Y`).

`H2` (elementary growth): `2 * C * (log₂ k + 1)^2 ≤ k` for all large `k`.

Together they give the parent statement at every large `k` (take `Y = 2^k`).
-/

/-- Open core: the number of Wieferich primes up to `Y` is `O(log log Y)`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ Y : ℕ,
    {q : ℕ | q ≤ Y ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}.ncard ≤
      C * (Nat.log 2 (Nat.log 2 Y) + 1)

/-- Elementary growth bound: `2 C (log₂ k + 1)^2 ≤ k` eventually. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ M : ℕ, ∀ k : ℕ, M ≤ k → 2 * C * (Nat.log 2 k + 1) ^ 2 ≤ k

theorem main : H1 → H2 → OMA.R_mo_509986_R1.H2 := by
  rintro ⟨C, hC⟩ hg M
  obtain ⟨M₀, hM₀⟩ := hg C
  refine ⟨max M M₀, le_max_left _ _, ?_⟩
  have hw := hC (2 ^ max M M₀)
  rw [Nat.log_pow (by norm_num : 1 < 2)] at hw
  calc
    2 * (Nat.log 2 (max M M₀) + 1) *
        {q : ℕ | q ≤ 2 ^ max M M₀ ∧ q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1}.ncard
        ≤ 2 * (Nat.log 2 (max M M₀) + 1) * (C * (Nat.log 2 (max M M₀) + 1)) :=
          Nat.mul_le_mul_left _ hw
    _ = 2 * C * (Nat.log 2 (max M M₀) + 1) ^ 2 := by ring
    _ ≤ max M M₀ := hM₀ _ (le_max_right _ _)

end OMA.R_mo_509986_R1_H2_R1
