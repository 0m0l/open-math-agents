import OMAStatements.S_oeis_a260951
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a260951.R1 of A260951: Goldbach implies a(n) > 0 for all n > 2, where a(n)
-- is the least primorial index k with 2 * primorial k - prime(n) prime.
-- Credit: @vmancier
-- Proves Good n 0 is impossible for n > 2, computes primorial 0..6 explicitly, eliminates all
-- n = 3..38 with verified witnesses k in {2, 3, 4, 5, 6}, and splits the remaining range into
-- H1 (39 <= n <= 100) and H2 (100 < n).

namespace OMA.R_oeis_a260951_R1

open OMA.S_oeis_a260951

/-- Remaining cases 39 <= n <= 100 under Goldbach. -/
def H1 : Prop :=
  (∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) →
  ∀ n : ℕ, 39 ≤ n → n ≤ 100 → ∃ k : ℕ, 1 ≤ k ∧ Good n k

/-- Remaining cases n > 100 under Goldbach. -/
def H2 : Prop :=
  (∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) →
  ∀ n : ℕ, 100 < n → ∃ k : ℕ, 1 ≤ k ∧ Good n k

section Helpers

private theorem nthPrime_eq_of_count {i p : ℕ} (hp : p.Prime)
    (hcnt : Nat.count Nat.Prime p = i) : Nat.nth Nat.Prime i = p := by
  rw [← hcnt]
  exact Nat.nth_count hp

private theorem count_add_gap {p g : ℕ} (hp : p.Prime) (hg : 0 < g)
    (hno : ∀ m : ℕ, p < m → m < p + g → ¬ m.Prime) :
    Nat.count Nat.Prime (p + g) = Nat.count Nat.Prime p + 1 := by
  induction g with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; rw [show p + 1 = p.succ by rfl, Nat.count_succ, if_pos hp]
    · have ihm := ih (by omega) (fun x h1 h2 => hno x h1 (by omega))
      have hnp : ¬ (p + m).Prime := hno (p + m) (by omega) (by omega)
      rw [show p + (m + 1) = (p + m).succ by omega, Nat.count_succ, if_neg hnp, add_zero, ihm]

private theorem nth_step {i p q : ℕ} (hp : Nat.nth Nat.Prime i = p) (hq : q.Prime)
    (hlt : p < q) (hno : ∀ m : ℕ, p < m → m < q → ¬ m.Prime) :
    Nat.nth Nat.Prime (i + 1) = q := by
  have hpp : p.Prime := hp ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hc : Nat.count Nat.Prime p = i := by rw [← hp]; exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  have hcg := count_add_gap hpp (by omega : 0 < q - p) (fun m h1 h2 => hno m h1 (by omega))
  rw [show p + (q - p) = q by omega, hc] at hcg
  rw [← hcg]
  exact Nat.nth_count hq

private theorem nth0 : Nat.nth Nat.Prime 0 = 2 := nthPrime_eq_of_count (by norm_num) (by decide)
private theorem nth1 : Nat.nth Nat.Prime 1 = 3 := nth_step nth0 (by norm_num) (by decide) (fun m h1 h2 => by omega)
private theorem nth2 : Nat.nth Nat.Prime 2 = 5 := nth_step nth1 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth3 : Nat.nth Nat.Prime 3 = 7 := nth_step nth2 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth4 : Nat.nth Nat.Prime 4 = 11 := nth_step nth3 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth5 : Nat.nth Nat.Prime 5 = 13 := nth_step nth4 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth6 : Nat.nth Nat.Prime 6 = 17 := nth_step nth5 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth7 : Nat.nth Nat.Prime 7 = 19 := nth_step nth6 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth8 : Nat.nth Nat.Prime 8 = 23 := nth_step nth7 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth9 : Nat.nth Nat.Prime 9 = 29 := nth_step nth8 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth10 : Nat.nth Nat.Prime 10 = 31 := nth_step nth9 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth11 : Nat.nth Nat.Prime 11 = 37 := nth_step nth10 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth12 : Nat.nth Nat.Prime 12 = 41 := nth_step nth11 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth13 : Nat.nth Nat.Prime 13 = 43 := nth_step nth12 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth14 : Nat.nth Nat.Prime 14 = 47 := nth_step nth13 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth15 : Nat.nth Nat.Prime 15 = 53 := nth_step nth14 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth16 : Nat.nth Nat.Prime 16 = 59 := nth_step nth15 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth17 : Nat.nth Nat.Prime 17 = 61 := nth_step nth16 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth18 : Nat.nth Nat.Prime 18 = 67 := nth_step nth17 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth19 : Nat.nth Nat.Prime 19 = 71 := nth_step nth18 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth20 : Nat.nth Nat.Prime 20 = 73 := nth_step nth19 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth21 : Nat.nth Nat.Prime 21 = 79 := nth_step nth20 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth22 : Nat.nth Nat.Prime 22 = 83 := nth_step nth21 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth23 : Nat.nth Nat.Prime 23 = 89 := nth_step nth22 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth24 : Nat.nth Nat.Prime 24 = 97 := nth_step nth23 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth25 : Nat.nth Nat.Prime 25 = 101 := nth_step nth24 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth26 : Nat.nth Nat.Prime 26 = 103 := nth_step nth25 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth27 : Nat.nth Nat.Prime 27 = 107 := nth_step nth26 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth28 : Nat.nth Nat.Prime 28 = 109 := nth_step nth27 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth29 : Nat.nth Nat.Prime 29 = 113 := nth_step nth28 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth30 : Nat.nth Nat.Prime 30 = 127 := nth_step nth29 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth31 : Nat.nth Nat.Prime 31 = 131 := nth_step nth30 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth32 : Nat.nth Nat.Prime 32 = 137 := nth_step nth31 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth33 : Nat.nth Nat.Prime 33 = 139 := nth_step nth32 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth34 : Nat.nth Nat.Prime 34 = 149 := nth_step nth33 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth35 : Nat.nth Nat.Prime 35 = 151 := nth_step nth34 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth36 : Nat.nth Nat.Prime 36 = 157 := nth_step nth35 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)
private theorem nth37 : Nat.nth Nat.Prime 37 = 163 := nth_step nth36 (by norm_num) (by decide) (fun m h1 h2 => by interval_cases m <;> norm_num)

private theorem prim0 : OMA.S_oeis_a260951.primorial 0 = 1 := by simp [OMA.S_oeis_a260951.primorial]
private theorem prim1 : OMA.S_oeis_a260951.primorial 1 = 2 := by unfold OMA.S_oeis_a260951.primorial; rw [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, nth0]
private theorem prim2 : OMA.S_oeis_a260951.primorial 2 = 6 := by unfold OMA.S_oeis_a260951.primorial; rw [Finset.prod_range_succ]; change OMA.S_oeis_a260951.primorial 1 * Nat.nth Nat.Prime 1 = 6; rw [prim1, nth1]
private theorem prim3 : OMA.S_oeis_a260951.primorial 3 = 30 := by unfold OMA.S_oeis_a260951.primorial; rw [Finset.prod_range_succ]; change OMA.S_oeis_a260951.primorial 2 * Nat.nth Nat.Prime 2 = 30; rw [prim2, nth2]
private theorem prim4 : OMA.S_oeis_a260951.primorial 4 = 210 := by unfold OMA.S_oeis_a260951.primorial; rw [Finset.prod_range_succ]; change OMA.S_oeis_a260951.primorial 3 * Nat.nth Nat.Prime 3 = 210; rw [prim3, nth3]
private theorem prim5 : OMA.S_oeis_a260951.primorial 5 = 2310 := by unfold OMA.S_oeis_a260951.primorial; rw [Finset.prod_range_succ]; change OMA.S_oeis_a260951.primorial 4 * Nat.nth Nat.Prime 4 = 2310; rw [prim4, nth4]
private theorem prim6 : OMA.S_oeis_a260951.primorial 6 = 30030 := by unfold OMA.S_oeis_a260951.primorial; rw [Finset.prod_range_succ]; change OMA.S_oeis_a260951.primorial 5 * Nat.nth Nat.Prime 5 = 30030; rw [prim5, nth5]

private theorem not_good_zero {n : ℕ} (hn : 2 < n) : ¬ Good n 0 := by
  unfold Good
  rw [prim0]
  have hmono : Nat.nth Nat.Prime 2 ≤ Nat.nth Nat.Prime (n - 1) :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  rw [nth2] at hmono
  omega

private theorem a_pos_of_exists_good {n : ℕ} (hn : 2 < n)
    (hex : ∃ k : ℕ, 1 ≤ k ∧ Good n k) : 0 < a n := by
  classical
  obtain ⟨k, _, hkg⟩ := hex
  have hne : ∃ j, Good n j := ⟨k, hkg⟩
  unfold a
  rw [if_neg (by omega : n ≠ 1), dif_pos hne]
  have hspec := Nat.find_spec hne
  have hne0 : Nat.find hne ≠ 0 := by
    intro h0
    rw [h0] at hspec
    exact not_good_zero hn hspec
  omega

private theorem small_cases (n : ℕ) (h2 : 2 < n) (h38 : n ≤ 38) :
    ∃ k : ℕ, 1 ≤ k ∧ Good n k := by
  interval_cases n
  · refine ⟨2, by decide, ?_⟩; unfold Good; norm_num only; rw [nth2, prim2]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨2, by decide, ?_⟩; unfold Good; norm_num only; rw [nth3, prim2]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth4, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨3, by decide, ?_⟩; unfold Good; norm_num only; rw [nth5, prim3]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨3, by decide, ?_⟩; unfold Good; norm_num only; rw [nth6, prim3]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨3, by decide, ?_⟩; unfold Good; norm_num only; rw [nth7, prim3]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨3, by decide, ?_⟩; unfold Good; norm_num only; rw [nth8, prim3]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨3, by decide, ?_⟩; unfold Good; norm_num only; rw [nth9, prim3]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨3, by decide, ?_⟩; unfold Good; norm_num only; rw [nth10, prim3]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨3, by decide, ?_⟩; unfold Good; norm_num only; rw [nth11, prim3]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨3, by decide, ?_⟩; unfold Good; norm_num only; rw [nth12, prim3]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨3, by decide, ?_⟩; unfold Good; norm_num only; rw [nth13, prim3]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨3, by decide, ?_⟩; unfold Good; norm_num only; rw [nth14, prim3]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨3, by decide, ?_⟩; unfold Good; norm_num only; rw [nth15, prim3]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by decide, ?_⟩; unfold Good; norm_num only; rw [nth16, prim5]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth17, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth18, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth19, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth20, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨6, by decide, ?_⟩; unfold Good; norm_num only; rw [nth21, prim6]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth22, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth23, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by decide, ?_⟩; unfold Good; norm_num only; rw [nth24, prim5]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨5, by decide, ?_⟩; unfold Good; norm_num only; rw [nth25, prim5]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth26, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth27, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth28, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth29, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth30, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨6, by decide, ?_⟩; unfold Good; norm_num only; rw [nth31, prim6]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth32, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth33, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth34, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth35, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth36, prim4]; exact ⟨by norm_num, by norm_num⟩
  · refine ⟨4, by decide, ?_⟩; unfold Good; norm_num only; rw [nth37, prim4]; exact ⟨by norm_num, by norm_num⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260951.main := by
  intro h1 h2 hG n hn
  by_cases h38 : n ≤ 38
  · exact a_pos_of_exists_good hn (small_cases n hn h38)
  by_cases h100 : n ≤ 100
  · exact a_pos_of_exists_good hn (h1 hG n (by omega) h100)
  · exact a_pos_of_exists_good hn (h2 hG n (by omega))

end OMA.R_oeis_a260951_R1
