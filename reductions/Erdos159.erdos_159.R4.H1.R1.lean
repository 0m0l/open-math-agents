import OMAReductions.R_Erdos159_erdos_159_R4

/-!
# Dyadic Subsequence Reduction for Erdős Problem 159 (`R4.H1`)

Reduces the asymptotic polynomial-saving bound `R(C₄, K_n) ≤ C * n^(2 - c)` (`n ≥ 4`, `0 < c < 1`)
in `Erdos159.erdos_159.R4.H1` to:
- `H1`: monotonicity of `R(C₄, K_n)` in `n`
  (`∀ m n, m ≤ n → graphRamsey (cycleGraph 4) (completeGraph (Fin m)) ≤ graphRamsey (cycleGraph 4) (completeGraph (Fin n))`);
- `H2`: the polynomial-saving bound along powers of two `n = 2 ^ k` (`k ≥ 2`).

For any `n ≥ 4`, choosing `k := Nat.log 2 n + 1` satisfies `2 ≤ k`, `n ≤ 2 ^ k`, and `2 ^ k ≤ 2 * n`,
so monotonicity lifts the dyadic bound with constant `C * 2^(2 - c)`.
-/

namespace OMA.R_Erdos159_erdos_159_R4_H1_R1

/-- Monotonicity of `R(C₄, K_n)` in the clique size `n`. -/
def H1 : Prop :=
  ∀ m n : ℕ, m ≤ n →
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (SimpleGraph.completeGraph (Fin m)) ≤
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (SimpleGraph.completeGraph (Fin n))

/-- Polynomial saving below `n^2` along powers of two `n = 2 ^ k` (`k ≥ 2`). -/
def H2 : Prop :=
  ∃ (c : ℝ), 0 < c ∧ c < 1 ∧ ∃ (C : ℝ), 0 < C ∧
    ∀ (k : ℕ), 2 ≤ k →
      (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (SimpleGraph.completeGraph (Fin (2 ^ k))) : ℝ) ≤ C * ((2 ^ k : ℕ) : ℝ) ^ (2 - c)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R4.H1 := by
  intro hmono hdyadic
  obtain ⟨c, hc0, hc1, C, hC0, hbound⟩ := hdyadic
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 - c) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨c, hc0, hc1, C * (2 : ℝ) ^ (2 - c), mul_pos hC0 h2pow_pos, ?_⟩
  intro n hn
  let k : ℕ := Nat.log 2 n + 1
  have hk2 : 2 ≤ k := by
    have hlog : 1 ≤ Nat.log 2 n := by
      have h2le : 2 ^ 1 ≤ n := by omega
      exact Nat.le_log_of_pow_le (by norm_num) h2le
    omega
  have hn_le : n ≤ 2 ^ k := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
  have h2k_le : 2 ^ k ≤ 2 * n := by
    have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hmul : 2 ^ k = 2 * 2 ^ Nat.log 2 n := by
      dsimp [k]
      rw [pow_succ, mul_comm]
    omega
  have hrm : (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤
      (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (SimpleGraph.completeGraph (Fin (2 ^ k))) : ℝ) := by
    exact_mod_cast hmono n (2 ^ k) hn_le
  have h2k_real : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h2k_le
  have hrpow_le : ((2 ^ k : ℕ) : ℝ) ^ (2 - c) ≤ (2 * (n : ℝ)) ^ (2 - c) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) h2k_real (by linarith)
  have hmul_rpow : (2 * (n : ℝ)) ^ (2 - c) = (2 : ℝ) ^ (2 - c) * (n : ℝ) ^ (2 - c) :=
    Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  calc
    (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (SimpleGraph.completeGraph (Fin n)) : ℝ)
        ≤ (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
            (SimpleGraph.completeGraph (Fin (2 ^ k))) : ℝ) := hrm
    _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ (2 - c) := hbound k hk2
    _ ≤ C * (2 * (n : ℝ)) ^ (2 - c) := mul_le_mul_of_nonneg_left hrpow_le hC0.le
    _ = C * (2 : ℝ) ^ (2 - c) * (n : ℝ) ^ (2 - c) := by rw [hmul_rpow]; ring

end OMA.R_Erdos159_erdos_159_R4_H1_R1
