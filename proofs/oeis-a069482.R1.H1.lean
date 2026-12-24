import OMAReductions.R_oeis_a069482_R1
import Mathlib.Tactic

open OMA.S_oeis_a069482

private lemma count_between_zero (a b : ℕ) (hab : a < b)
    (hnone : ∀ m, a < m → m < b → ¬ m.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime (a + 1) := by
  have haux : ∀ k, a + 1 + k ≤ b → Nat.count Nat.Prime (a + 1 + k) = Nat.count Nat.Prime (a + 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, Nat.count_succ, ih (by omega)]
      have hnp : ¬ (a + 1 + k).Prime := hnone (a + 1 + k) (by omega) (by omega)
      simp [hnp]
  have := haux (b - (a + 1)) (by omega)
  rwa [show a + 1 + (b - (a + 1)) = b by omega] at this

private lemma sopfr_of_list (x : ℕ) (l : List ℕ) (hlp : ∀ p ∈ l, p.Prime) (hprod : l.prod = x) :
    sopfr x = l.sum := by
  unfold sopfr
  have hperm : (Nat.primeFactorsList x).Perm l := by
    have hne : x ≠ 0 := by
      rw [← hprod]; exact List.prod_ne_zero (fun h0 => (hlp 0 h0).ne_zero rfl)
    exact (Nat.primeFactorsList_unique hprod (fun p hp => hlp p hp)).symm
  exact hperm.sum_eq

private lemma witness_ok (m p q : ℕ) (l : List ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hnone : ∀ k, p < k → k < q → ¬ k.Prime)
    (hlp : ∀ r ∈ l, r.Prime) (hprod : l.prod = q ^ 2 - p ^ 2) (hsum : l.sum = m) :
    ∃ n : ℕ, 1 ≤ n ∧ sopfr (a n) = m := by
  let n := Nat.count Nat.Prime p + 1
  have hpn : prime n = p := by dsimp [prime, n]; exact Nat.nth_count hp
  have hcq : Nat.count Nat.Prime q = n := by
    rw [count_between_zero p q hpq hnone, Nat.count_succ]; simp [n, hp]
  have hqn : prime (n + 1) = q := by dsimp [prime]; rw [← hcq]; exact Nat.nth_count hq
  refine ⟨n, by omega, ?_⟩
  dsimp [a]; rw [hqn, hpn, sopfr_of_list (q ^ 2 - p ^ 2) l hlp hprod, hsum]

theorem OMA.solution : OMA.R_oeis_a069482_R1.H1 := by
  intro m h2 h45 hne
  interval_cases m
  · exact absurd (by decide) hne
  · exact absurd (by decide) hne
  · exact absurd (by decide) hne
  · exact witness_ok 5 2 3 [5] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by omega) (by decide) rfl rfl
  · exact absurd (by decide) hne
  · exact absurd (by decide) hne
  · exact witness_ok 8 3 5 [2, 2, 2, 2] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 9 5 7 [2, 2, 2, 3] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact absurd (by decide) hne
  · exact witness_ok 11 11 13 [2, 2, 2, 2, 3] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 12 7 11 [2, 2, 2, 3, 3] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact absurd (by decide) hne
  · exact witness_ok 14 13 17 [2, 2, 2, 3, 5] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact absurd (by decide) hne
  · exact witness_ok 16 19 23 [2, 2, 2, 3, 7] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 17 43 47 [2, 2, 2, 3, 3, 5] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 18 79 83 [2, 2, 2, 3, 3, 3, 3] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 19 47 53 [2, 2, 2, 3, 5, 5] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 20 53 59 [2, 2, 2, 2, 2, 3, 7] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 21 103 107 [2, 2, 2, 3, 5, 7] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 22 23 29 [2, 2, 2, 3, 13] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 23 97 101 [2, 2, 2, 3, 3, 11] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 24 313 317 [2, 2, 2, 3, 3, 5, 7] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 25 113 127 [2, 2, 2, 2, 2, 3, 5, 7] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 26 31 37 [2, 2, 2, 3, 17] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 27 151 157 [2, 2, 2, 3, 7, 11] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 28 293 307 [2, 2, 2, 2, 3, 5, 5, 7] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 29 257 263 [2, 2, 2, 2, 3, 5, 13] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 30 73 79 [2, 2, 2, 2, 3, 19] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 31 167 173 [2, 2, 2, 3, 5, 17] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 32 67 71 [2, 2, 2, 3, 23] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 33 359 367 [2, 2, 2, 2, 3, 11, 11] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 34 541 547 [2, 2, 2, 2, 2, 2, 2, 3, 17] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 35 263 269 [2, 2, 2, 3, 7, 19] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 36 337 347 [2, 2, 2, 3, 3, 5, 19] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 37 811 821 [2, 2, 2, 2, 2, 2, 3, 5, 17] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 38 709 719 [2, 2, 2, 3, 5, 7, 17] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 39 1021 1031 [2, 2, 2, 3, 3, 3, 5, 19] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 40 347 349 [2, 2, 2, 2, 3, 29] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 41 479 487 [2, 2, 2, 2, 3, 7, 23] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 42 89 97 [2, 2, 2, 2, 3, 31] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 43 277 281 [2, 2, 2, 3, 3, 31] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 44 1249 1259 [2, 2, 2, 3, 5, 11, 19] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
  · exact witness_ok 45 181 191 [2, 2, 2, 3, 5, 31] (by norm_num) (by norm_num) (by omega) (fun k h1 h2 => by interval_cases k <;> norm_num) (by decide) rfl rfl
