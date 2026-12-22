import OMAStatements.S_oeis_a014321
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a014321.R1 of A014321: weak Polignac conjecture (every positive even integer
-- 2*d occurs as the difference between two consecutive primes).
-- Credit: @vmancier
-- Proves via Nat.count_succ and Nat.nth_count that any prime pair (p, p + 2*d) with no primes
-- strictly between realizes gap 2*d, verifies all d = 1..50 explicitly using odd-composite
-- factor witness lists, and splits the remaining range into H1 (51 <= d <= 100) and H2 (100 < d).

namespace OMA.R_oeis_a014321_R1

/-- Consecutive prime gap criterion for 51 <= d <= 100. -/
def H1 : Prop :=
  ∀ d : ℕ, 51 ≤ d → d ≤ 100 →
    ∃ p : ℕ, p.Prime ∧ (p + 2 * d).Prime ∧ ∀ k : ℕ, 0 < k → k < 2 * d → ¬ (p + k).Prime

/-- Consecutive prime gap criterion for d > 100. -/
def H2 : Prop :=
  ∀ d : ℕ, 100 < d →
    ∃ p : ℕ, p.Prime ∧ (p + 2 * d).Prime ∧ ∀ k : ℕ, 0 < k → k < 2 * d → ¬ (p + k).Prime

section Helpers

private theorem count_prime_add_gap {p g : ℕ} (hp : p.Prime) (hg : 0 < g)
    (hno : ∀ k : ℕ, 0 < k → k < g → ¬ (p + k).Prime) :
    Nat.count Nat.Prime (p + g) = Nat.count Nat.Prime p + 1 := by
  induction g with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      rw [show p + 1 = p.succ by rfl, Nat.count_succ, if_pos hp]
    · have hno_m : ∀ k : ℕ, 0 < k → k < m → ¬ (p + k).Prime :=
        fun k hk hkm => hno k hk (by omega)
      have ihm := ih (by omega) hno_m
      have hnp : ¬ (p + m).Prime := hno m (by omega) (by omega)
      rw [show p + (m + 1) = (p + m).succ by omega, Nat.count_succ, if_neg hnp, add_zero, ihm]

private theorem exists_gap_of_prime_pair {d p : ℕ} (hd : 1 ≤ d)
    (hp : p.Prime) (hq : (p + 2 * d).Prime)
    (hno : ∀ k : ℕ, 0 < k → k < 2 * d → ¬ (p + k).Prime) :
    ∃ n : ℕ, Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n = 2 * d := by
  refine ⟨Nat.count Nat.Prime p, ?_⟩
  have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hcnt : Nat.count Nat.Prime (p + 2 * d) = Nat.count Nat.Prime p + 1 :=
    count_prime_add_gap hp (by omega) hno
  have h2 : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = p + 2 * d := by
    rw [← hcnt]
    exact Nat.nth_count hq
  rw [h1, h2]
  omega

private def checkOddWitnesses : ℕ → List ℕ → Bool
  | _, [] => true
  | m, w :: ws =>
      decide (1 < w ∧ w < m ∧ m % w = 0) && checkOddWitnesses (m + 2) ws

private theorem not_prime_of_checkOddWitnesses {m : ℕ} {ws : List ℕ}
    (hchk : checkOddWitnesses m ws = true) (i : ℕ) (hi : i < ws.length) :
    ¬ (m + 2 * i).Prime := by
  induction ws generalizing m i with
  | nil => simp at hi
  | cons w ws ih =>
    simp only [checkOddWitnesses, Bool.and_eq_true, decide_eq_true_eq] at hchk
    cases i with
    | zero =>
      simp only [mul_zero, add_zero]
      intro hp
      have hdvd : w ∣ m := Nat.dvd_of_mod_eq_zero hchk.1.2.2
      rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl <;> omega
    | succ j =>
      have hij : j < ws.length := by simpa using hi
      have := ih hchk.2 j hij
      simpa [show m + 2 * (j + 1) = m + 2 + 2 * j by omega] using this

private theorem gap_of_odd_witnesses {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) (hp2 : 2 < p)
    (hq : (p + 2 * d).Prime) (ws : List ℕ) (hlen : ws.length = d - 1)
    (hchk : checkOddWitnesses (p + 2) ws = true) :
    ∃ n : ℕ, Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n = 2 * d := by
  refine exists_gap_of_prime_pair hd hp hq ?_
  intro k hk hlt
  by_cases hodd : k % 2 = 1
  · intro hpk
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have h2dvd : 2 ∣ p + k := by omega
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpk).mp h2dvd
    omega
  · have hpos_i : k / 2 - 1 < ws.length := by omega
    have hnp := not_prime_of_checkOddWitnesses hchk (k / 2 - 1) hpos_i
    have heq : p + 2 + 2 * (k / 2 - 1) = p + k := by omega
    rwa [heq] at hnp

private theorem small_gaps (d : ℕ) (h1 : 1 ≤ d) (h50 : d ≤ 50) :
    ∃ n : ℕ, Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n = 2 * d := by
  interval_cases d
  · exact gap_of_odd_witnesses (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [5, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 89) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [7, 3, 5] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 139) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 11, 5, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 7, 5, 3, 11] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 113) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [5, 3, 7, 11, 3, 5] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 1831) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 5, 11, 3, 7, 19, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 523) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 17, 23, 3, 13, 5, 3, 7] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 887) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [7, 3, 19, 5, 3, 29, 17, 3, 5] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 1129) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 11, 5, 3, 17, 7, 3, 5, 31, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 1669) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 7, 5, 3, 23, 41, 3, 5, 7, 3, 19] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 2477) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [37, 3, 13, 5, 3, 19, 47, 3, 5, 11, 3, 41] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 2971) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 5, 13, 3, 11, 19, 3, 29, 7, 3, 41, 5, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 4297) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 11, 13, 3, 59, 31, 3, 19, 5, 3, 7, 29, 3, 5] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 5591) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [7, 3, 29, 11, 3, 13, 5, 3, 71, 31, 3, 5, 41, 3, 7] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 1327) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 11, 31, 3, 7, 13, 3, 17, 5, 3, 19, 7, 3, 5, 23, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 9551) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [41, 3, 19, 11, 3, 73, 5, 3, 7, 17, 3, 5, 61, 3, 11, 7, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 30593) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [5, 3, 37, 71, 3, 5, 127, 3, 7, 11, 3, 17, 67, 3, 113, 5, 3, 109] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 19333) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 61, 83, 3, 23, 5, 3, 11, 37, 3, 5, 13, 3, 19, 17, 3, 107, 7, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 16141) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 5, 67, 3, 31, 29, 3, 107, 11, 3, 7, 5, 3, 19, 103, 3, 5, 7, 3, 11] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 15683) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [5, 3, 29, 13, 3, 5, 11, 3, 7, 41, 3, 113, 23, 3, 19, 5, 3, 11, 79, 3, 5] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 81463) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 41, 257, 3, 7, 5, 3, 59, 17, 3, 5, 7, 3, 19, 227, 3, 13, 11, 3, 149, 5, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 28229) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [7, 3, 5, 11, 3, 31, 61, 3, 47, 13, 3, 19, 5, 3, 7, 59, 3, 5, 23, 3, 17, 7, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 31907) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [17, 3, 7, 5, 3, 59, 137, 3, 5, 7, 3, 37, 11, 3, 109, 19, 3, 17, 5, 3, 43, 89, 3, 5] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 19609) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 11, 5, 3, 23, 7, 3, 5, 19, 3, 67, 29, 3, 73, 41, 3, 13, 5, 3, 7, 43, 3, 5, 11, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 35617) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 179, 7, 3, 23, 11, 3, 13, 5, 3, 157, 29, 3, 5, 43, 3, 7, 101, 3, 181, 13, 3, 19, 5, 3, 53] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 82073) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [5, 3, 211, 79, 3, 5, 23, 3, 103, 11, 3, 53, 19, 3, 7, 5, 3, 47, 157, 3, 5, 7, 3, 13, 41, 3, 17] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 44293) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 11, 31, 3, 7, 5, 3, 59, 73, 3, 5, 7, 3, 23, 127, 3, 19, 97, 3, 43, 5, 3, 101, 11, 3, 5, 61, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 43331) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [17, 3, 7, 19, 3, 89, 5, 3, 67, 7, 3, 5, 191, 3, 131, 103, 3, 17, 31, 3, 11, 5, 3, 7, 13, 3, 5, 43, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 34061) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [23, 3, 11, 7, 3, 13, 5, 3, 53, 173, 3, 5, 89, 3, 73, 103, 3, 7, 13, 3, 67, 5, 3, 23, 7, 3, 5, 109, 3, 149] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 89689) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 257, 5, 3, 19, 271, 3, 5, 109, 3, 283, 13, 3, 73, 7, 3, 23, 5, 3, 53, 61, 3, 5, 19, 3, 43, 17, 3, 7, 11, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 162143) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [5, 3, 13, 11, 3, 5, 167, 3, 31, 17, 3, 257, 7, 3, 11, 5, 3, 127, 157, 3, 5, 79, 3, 59, 241, 3, 7, 61, 3, 19, 5, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 134513) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [5, 3, 7, 17, 3, 5, 23, 3, 29, 7, 3, 13, 19, 3, 83, 5, 3, 157, 197, 3, 5, 239, 3, 7, 11, 3, 53, 37, 3, 23, 5, 3, 59] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 173359) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 53, 5, 3, 7, 11, 3, 5, 281, 3, 13, 7, 3, 83, 41, 3, 11, 5, 3, 317, 59, 3, 5, 13, 3, 7, 19, 3, 17, 37, 3, 61, 5, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 31397) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [17, 3, 31, 5, 3, 7, 101, 3, 5, 89, 3, 13, 7, 3, 11, 53, 3, 17, 5, 3, 149, 23, 3, 5, 13, 3, 7, 71, 3, 83, 163, 3, 73, 5, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 404597) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [13, 3, 271, 5, 3, 401, 311, 3, 5, 17, 3, 7, 47, 3, 239, 41, 3, 293, 5, 3, 23, 167, 3, 5, 173, 3, 13, 113, 3, 11, 131, 3, 7, 5, 3, 37] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 212701) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 5, 11, 3, 347, 37, 3, 281, 13, 3, 7, 5, 3, 11, 199, 3, 5, 7, 3, 229, 19, 3, 79, 41, 3, 31, 5, 3, 151, 137, 3, 5, 263, 3, 13, 11, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 188029) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 59, 5, 3, 43, 7, 3, 5, 47, 3, 173, 383, 3, 89, 181, 3, 61, 5, 3, 7, 13, 3, 5, 31, 3, 19, 7, 3, 127, 11, 3, 239, 5, 3, 79, 137, 3, 5] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 542603) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [5, 3, 73, 281, 3, 5, 43, 3, 19, 17, 3, 163, 431, 3, 7, 5, 3, 23, 11, 3, 5, 7, 3, 79, 71, 3, 17, 13, 3, 11, 5, 3, 421, 127, 3, 5, 29, 3, 661] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 265621) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 5, 23, 3, 491, 109, 3, 103, 11, 3, 7, 5, 3, 211, 421, 3, 5, 7, 3, 11, 113, 3, 149, 29, 3, 23, 5, 3, 379, 13, 3, 5, 389, 3, 47, 17, 3, 37, 7, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 461717) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [19, 3, 37, 5, 3, 83, 181, 3, 5, 17, 3, 7, 389, 3, 11, 103, 3, 557, 5, 3, 277, 409, 3, 5, 29, 3, 17, 13, 3, 43, 163, 3, 7, 5, 3, 53, 11, 3, 5, 7, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 155921) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [41, 3, 241, 211, 3, 19, 5, 3, 7, 17, 3, 5, 11, 3, 277, 7, 3, 83, 263, 3, 23, 5, 3, 11, 19, 3, 5, 61, 3, 7, 151, 3, 13, 389, 3, 47, 5, 3, 257, 73, 3, 5] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 544279) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 719, 5, 3, 17, 11, 3, 5, 13, 3, 29, 61, 3, 37, 107, 3, 7, 5, 3, 157, 113, 3, 5, 7, 3, 19, 229, 3, 43, 179, 3, 223, 5, 3, 13, 683, 3, 5, 11, 3, 73, 53, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 404851) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 5, 61, 3, 89, 251, 3, 53, 23, 3, 7, 5, 3, 113, 67, 3, 5, 7, 3, 31, 103, 3, 181, 11, 3, 157, 5, 3, 19, 13, 3, 5, 59, 3, 11, 17, 3, 29, 7, 3, 307, 5, 3, 557] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 927869) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [7, 3, 5, 17, 3, 619, 11, 3, 101, 23, 3, 59, 5, 3, 7, 13, 3, 5, 509, 3, 17, 7, 3, 109, 433, 3, 31, 5, 3, 467, 293, 3, 5, 199, 3, 7, 431, 3, 251, 11, 3, 13, 5, 3, 163] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 1100977) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 7, 13, 3, 23, 61, 3, 19, 5, 3, 59, 11, 3, 5, 353, 3, 67, 787, 3, 269, 89, 3, 7, 5, 3, 179, 19, 3, 5, 7, 3, 157, 29, 3, 97, 809, 3, 359, 5, 3, 73, 13, 3, 5, 11, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 360653) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [5, 3, 13, 7, 3, 5, 59, 3, 101, 29, 3, 19, 11, 3, 293, 5, 3, 7, 373, 3, 5, 107, 3, 11, 7, 3, 197, 23, 3, 37, 5, 3, 163, 137, 3, 5, 43, 3, 7, 181, 3, 13, 151, 3, 97, 5, 3] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 604073) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [5, 3, 7, 101, 3, 5, 11, 3, 47, 7, 3, 13, 29, 3, 503, 5, 3, 11, 263, 3, 5, 389, 3, 7, 13, 3, 347, 17, 3, 191, 5, 3, 67, 23, 3, 5, 53, 3, 151, 11, 3, 29, 31, 3, 7, 5, 3, 233] (by decide) (by decide)
  · exact gap_of_odd_witnesses (p := 396733) (by norm_num) (by norm_num) (by norm_num) (by norm_num) [3, 11, 7, 3, 113, 5, 3, 29, 37, 3, 5, 41, 3, 43, 17, 3, 7, 31, 3, 13, 5, 3, 619, 7, 3, 5, 149, 3, 463, 419, 3, 17, 13, 3, 11, 5, 3, 7, 53, 3, 5, 79, 3, 47, 7, 3, 97, 101, 3] (by decide) (by decide)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a014321.main := by
  intro h1 h2 d hd
  by_cases h50 : d ≤ 50
  · exact small_gaps d hd h50
  by_cases h100 : d ≤ 100
  · obtain ⟨p, hp, hq, hno⟩ := h1 d (by omega) h100
    exact exists_gap_of_prime_pair hd hp hq hno
  · obtain ⟨p, hp, hq, hno⟩ := h2 d (by omega)
    exact exists_gap_of_prime_pair hd hp hq hno

end OMA.R_oeis_a014321_R1
