import OMAStatements.S_oeis_a278613

open Finset (Ico Ico_self mul_sum sum_Ico_succ_top sum_add_distrib sum_congr sum_empty)
open PowerSeries (C X coeff coeff_C coeff_C_mul coeff_mk coeff_mul_X_pow' mk)

-- Problem: A278613: Sum of terms in level n of TRIP -  Stern sequence associated with permutation triple (e,e,132).
-- Upstream: formal-conjectures statements/oeis-a278613.lean:0 (declaration OMA.S_oeis_a278613.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: level n+1 consists of F0(T(m)) and F1(T(m)) for T(m) in level n, and F0, F1 are linear.
-- So the column sums X, Y, Z of level n obey X' = 2Y, Y' = X + 2Z, Z' = 2X + Z, a matrix with
-- characteristic polynomial t^3 - t^2 - 2t - 6. Hence a(n+3) = a(n+2) + 2a(n+1) + 6a(n), with
-- a(0), a(1), a(2) = 3, 8, 21, and the g.f. follows by comparing coefficients.

-- Restructured: one generic level-sum lemma `S_succ` (same argument as the merged proof).

namespace N10A278613

open OMA.S_oeis_a278613

theorem TS (m : ℕ) (hm : 1 ≤ m) : T (2 * m) = F0 (T m) ∧ T (2 * m + 1) = F1 (T m) := by
  constructor <;> rw [T] <;> split_ifs <;> first | omega | (congr 2; omega)

/-- Sum of `g (T l)` over level `n`. -/
def S (n : ℕ) (g : ℕ × ℕ × ℕ → ℕ) : ℕ := ∑ l ∈ Ico (2 ^ n) (2 ^ (n + 1)), g (T l)

theorem S_succ (n : ℕ) (g : ℕ × ℕ × ℕ → ℕ) : S (n + 1) g = S n fun v => g (F0 v) + g (F1 v) := by
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  have key : ∀ b, 2 ^ n ≤ b → ∑ l ∈ Ico (2 ^ (n + 1)) (2 * b), g (T l) =
      ∑ m ∈ Ico (2 ^ n) b, (g (F0 (T m)) + g (F1 (T m))) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => simp [h2]
    | succ k hk ih =>
      have := TS k (Nat.one_le_two_pow.trans hk)
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_Ico_succ_top (by omega),
        sum_Ico_succ_top (by omega), sum_Ico_succ_top hk, ih, this.1, this.2]
      ring
  unfold S
  rw [pow_succ' 2 (n + 1)]
  exact key _ (by omega)

theorem a_S (n : ℕ) : a n = S n fun v => v.1 + v.2.1 + v.2.2 := rfl

theorem S0 (g : ℕ × ℕ × ℕ → ℕ) : S 0 g = g (1, 1, 1) := by
  show ∑ l ∈ Ico 1 (1 + 1), g (T l) = _
  rw [sum_Ico_succ_top le_rfl, Ico_self, sum_empty, zero_add, T, dif_pos le_rfl]

theorem a_rec (k : ℕ) : a (k + 3) = a (k + 2) + 2 * a (k + 1) + 6 * a k := by
  simp only [a_S, S_succ]
  unfold S
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [F0, F1]
  ring

theorem a012 : a 0 = 3 ∧ a 1 = 8 ∧ a 2 = 21 := by
  simp only [a_S, S_succ, S0]
  decide

end N10A278613

open OMA.S_oeis_a278613 N10A278613 in
theorem OMA.solution : type_of% @OMA.S_oeis_a278613.main := by
  have hrec (k : ℕ) : (a (k + 3) : ℚ) = a (k + 2) + 2 * a (k + 1) + 6 * a k := by
    exact_mod_cast a_rec k
  have e : mk (fun n => (a n : ℚ)) * (-1 + X + 2 * X ^ 2 + 6 * X ^ 3) =
      -mk (fun n => (a n : ℚ)) + mk (fun n => (a n : ℚ)) * X ^ 1 +
        C (2 : ℚ) * (mk (fun n => (a n : ℚ)) * X ^ 2) + C (6 : ℚ) * (mk (fun n => (a n : ℚ)) * X ^ 3) := by
    rw [map_ofNat C 2, map_ofNat C 6]
    ring
  have e2 : (-3 - 5 * X - 7 * X ^ 2 : PowerSeries ℚ) = -C (3 : ℚ) - C (5 : ℚ) * X ^ 1 - C (7 : ℚ) * X ^ 2 := by
    rw [map_ofNat C 3, map_ofNat C 5, map_ofNat C 7]
    ring
  rw [e, e2]
  ext m
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge m 3 with hm | hm
  · obtain ⟨h0, h1, h2⟩ := a012
    interval_cases m <;> norm_num [h0, h1, h2]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    simp [hrec]
    ring
