import OMAReductions.R_oeis_a221218_R3

section

open OMA.S_oeis_a221218 (f st b)

private noncomputable def stepP (x : ℕ × ℕ) : ℕ × ℕ := (x.2, f (x.1 + x.2))

private lemma st_eq_iter (n m : ℕ) : st n m = stepP^[m] (st n 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

private def Reach (x : ℕ × ℕ) : Prop := ∃ m : ℕ, 570 ≤ (stepP^[m] x).1

private lemma reach_step {a b : ℕ} (hr : 570 ≤ a ∨ Reach (b, f (a + b))) : Reach (a, b) := by
  rcases hr with h | ⟨m, hm⟩
  · exact ⟨0, h⟩
  · exact ⟨m + 1, hm⟩

private lemma nth_prime_succ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hno : ∀ k : ℕ, p < k → k < q → ¬ k.Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
  have hq_idx : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
    have hle : Nat.count Nat.Prime p + 1 ≤ Nat.count Nat.Prime q := by
      have h1 : Nat.count Nat.Prime p < Nat.count Nat.Prime q :=
        Nat.count_strict_mono hp hpq
      omega
    have hge : Nat.count Nat.Prime q ≤ Nat.count Nat.Prime p + 1 := by
      have hsub : (Finset.range q).filter Nat.Prime ⊆ (Finset.range (p + 1)).filter Nat.Prime := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        refine ⟨?_, hk.2⟩
        by_contra hgt
        exact hno k (by omega) hk.1 hk.2
      have hc1 : Nat.count Nat.Prime q = ((Finset.range q).filter Nat.Prime).card := Nat.count_eq_card_filter_range _ _
      have hc2 : Nat.count Nat.Prime (p + 1) = ((Finset.range (p + 1)).filter Nat.Prime).card := Nat.count_eq_card_filter_range _ _
      have hc3 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
        rw [Nat.count_succ, if_pos hp]
      rw [hc1, ← hc3, hc2]
      exact Finset.card_le_card hsub
    omega
  rw [← hq_idx, Nat.nth_count hq]

private lemma R (q : ℕ) {p : ℕ} (hq : q.Prime := by norm_num) (hpq : p < q := by norm_num)
    (hno : ∀ k, p < k → k < q → ¬ k.Prime := by intro j _ _; interval_cases j <;> norm_num)
    (hp : p.Prime := by norm_num)
    (hr : Reach (p, q) := by
      repeat (refine reach_step ?_; norm_num [f, Nat.primeFactorsList_add_two])) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  rwa [nth_prime_succ hp hq hpq hno]

set_option maxHeartbeats 100000000 in
private lemma reach_lt570 (p : ℕ) (hp : p.Prime) (hlt : p < 570) :
    Reach (p, Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  interval_cases p <;> try norm_num at hp
  exacts [R 3, R 5, R 7, R 11, R 13, R 17, R 19, R 23, R 29, R 31, R 37, R 41, R 43, R 47, R 53,
    R 59, R 61, R 67, R 71, R 73, R 79, R 83, R 89, R 97, R 101, R 103, R 107, R 109, R 113, R 127,
    R 131, R 137, R 139, R 149, R 151, R 157, R 163, R 167, R 173, R 179, R 181, R 191, R 193,
    R 197, R 199, R 211, R 223, R 227, R 229, R 233, R 239, R 241, R 251, R 257, R 263, R 269,
    R 271, R 277, R 281, R 283, R 293, R 307, R 311, R 313, R 317, R 331, R 337, R 347, R 349,
    R 353, R 359, R 367, R 373, R 379, R 383, R 389, R 397, R 401, R 409, R 419, R 421, R 431,
    R 433, R 439, R 443, R 449, R 457, R 461, R 463, R 467, R 479, R 487, R 491, R 499, R 503,
    R 509, R 521, R 523, R 541, R 547, R 557, R 563, R 569, R 571]

theorem OMA.solution : OMA.R_oeis_a221218_R3.H1 := by
  intro n hn
  have hp0 : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime (n - 1)
  have hcnt0 : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) + 1 = n := by
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)]
    omega
  by_cases h570 : 570 ≤ Nat.nth Nat.Prime (n - 1)
  · exact ⟨0, by simpa [b, st] using h570⟩
  · have hlt0 : Nat.nth Nat.Prime (n - 1) < 570 := by omega
    have hst0 : st n 0 = (Nat.nth Nat.Prime (n - 1), Nat.nth Nat.Prime (Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) + 1)) := by
      simp [st, hcnt0]
    suffices hreach : Reach (st n 0) by
      obtain ⟨m, hm⟩ := hreach
      exact ⟨m, by rw [b, st_eq_iter]; exact hm⟩
    rw [hst0]
    exact reach_lt570 _ hp0 hlt0

end
