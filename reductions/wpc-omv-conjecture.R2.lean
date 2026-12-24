import OMAStatements.S_wpc_omv_conjecture

-- Reduction wpc-omv-conjecture.R2 of wpc-omv-conjecture
-- Credit: @bigdegenenergy

/-!
# Quadratic Information-Theoretic Barrier vs. Sub-Cubic Regime for the OMv Conjecture

Decomposes the Online Boolean Matrix–Vector (OMv) conjecture at the quadratic threshold `n ^ 2`:

1. `H1` states the unconditional finite-sample quadratic lower bound `n ^ 2 ≤ T n` for every
   `n > 0` and every randomized `OnlineWordRAM` algorithm solving OMv with success probability at
   least `2 / 3`. Because each `readMat` step inspects at most one entry of the `n × n` matrix `M`,
   any sub-quadratic step budget leaves an unread entry whose bit flip preserves the execution trace
   while negating the required output on standard-basis queries.
2. `H2` isolates the complementary open super-quadratic, sub-cubic regime `0 < ε ≤ 1` (total time
   `O(n ^ (3 - ε))` with exponent `2 ≤ 3 - ε < 3`).

In `main`, `H1` rules out all exponents `ε > 1` via real power-growth asymptotics (`C * n ^ (3 - ε)`
falls strictly below `n ^ 2` once `n > C ^ (1 / (ε - 1))`), and combining with `H2` yields the full
OMv conjecture for all `ε > 0`.
-/

open OMA.S_wpc_omv_conjecture

namespace OMA.R_wpc_omv_conjecture_R2

/-- Unconditional quadratic lower bound: every randomized online Word RAM algorithm solving OMv
with probability at least `2 / 3` uses at least `n ^ 2` total steps on `n × n` inputs. -/
def H1 : Prop :=
  ∀ (alg : OnlineWordRAM) (T : ℕ → ℕ),
    SolvesOMvInTime alg T → ∀ n : ℕ, 0 < n → n ^ 2 ≤ T n

/-- Open sub-cubic regime above the quadratic barrier: no `O(n ^ (3 - ε))`-time randomized online
Word RAM algorithm solves OMv for any `0 < ε ≤ 1`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (C : ℝ),
      0 < C ∧
      (∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε)) ∧
      SolvesOMvInTime alg T

lemma subquadratic_contradiction
    (h1 : ∀ (alg : OnlineWordRAM) (T : ℕ → ℕ),
      SolvesOMvInTime alg T → ∀ n : ℕ, 0 < n → n ^ 2 ≤ T n)
    {ε : ℝ} (hε : 1 < ε) :
    ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (C : ℝ),
      0 < C ∧
      (∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε)) ∧
      SolvesOMvInTime alg T := by
  rintro ⟨alg, T, C, hC, hBound, hSolves⟩
  have hδ : 0 < ε - 1 := sub_pos.mpr hε
  let B : ℝ := C ^ (1 / (ε - 1))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hC _
  obtain ⟨n, hnB⟩ := exists_nat_gt B
  have hn_real : 0 < (n : ℝ) := lt_trans hB_pos hnB
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_real
  have hC_lt : C < (n : ℝ) ^ (ε - 1) := by
    have hpow : B ^ (ε - 1) < (n : ℝ) ^ (ε - 1) :=
      Real.rpow_lt_rpow (le_of_lt hB_pos) hnB hδ
    have hB_eq : B ^ (ε - 1) = C := by
      rw [← Real.rpow_mul (le_of_lt hC), one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one]
    rwa [hB_eq] at hpow
  have h_rpow_pos : 0 < (n : ℝ) ^ (3 - ε) := Real.rpow_pos_of_pos hn_real _
  have h_strict : C * (n : ℝ) ^ (3 - ε) < (n : ℝ) ^ 2 := by
    have hmul : C * (n : ℝ) ^ (3 - ε) < (n : ℝ) ^ (ε - 1) * (n : ℝ) ^ (3 - ε) :=
      mul_lt_mul_of_pos_right hC_lt h_rpow_pos
    have hadd : (n : ℝ) ^ (ε - 1) * (n : ℝ) ^ (3 - ε) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hn_real]
      have hexp : ε - 1 + (3 - ε) = ((2 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    rwa [hadd] at hmul
  have h_quad : ((n : ℝ) ^ 2) ≤ (T n : ℝ) := by
    exact_mod_cast h1 alg T hSolves n hn_pos
  have h_upper : (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε) := hBound n hn_pos
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_wpc_omv_conjecture.main := by
  intro h1 h2 ε hε
  by_cases hle : ε ≤ 1
  · exact h2 ε hε hle
  · exact subquadratic_contradiction h1 (lt_of_not_ge hle)

end OMA.R_wpc_omv_conjecture_R2
