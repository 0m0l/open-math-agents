import OMAReductions.R_OeisA105210_conjecture_R1

/-! Diagonal non-coalescence for the iteration associated with A105210. -/

namespace OMA.A105210Aux

open OMA.R_OeisA105210_conjecture_R1

/-- A large jump: a prime factor `r` of `n` with `r < n` pushes the next term past `n + r`. -/
theorem next_gt {n r : ℕ} (hr : r.Prime) (hrn : r ∣ n) (hlt : r < n) :
    n + r < OeisA105210.nextTermFn n := by
  have hmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, by omega⟩
  have hle : (if r < n then r else 0) ≤ OeisA105210.sumRelevantPrimeFactors n := by
    unfold OeisA105210.sumRelevantPrimeFactors
    exact Finset.single_le_sum (f := fun p => if p < n then p else 0)
      (fun _ _ => Nat.zero_le _) hmem
  rw [if_pos hlt] at hle
  unfold OeisA105210.nextTermFn
  omega

/-- A member below a jump past `S` must be the seed itself. -/
theorem mem_eq {S n m : ℕ} (hnext : S < OeisA105210.nextTermFn n)
    (hm : m ∈ OeisA105210.sequenceSet n) (hle : m ≤ S) : m = n := by
  obtain ⟨t, rfl⟩ := (mem_sequenceSet_iff n m).mp hm
  cases t with
  | zero => rfl
  | succ t =>
      have h : OeisA105210.nextTermFn n ≤ (OeisA105210.nextTermFn^[t + 1]) n := by
        rw [Function.iterate_succ_apply]
        exact le_iterate_nextTermFn _ t
      omega

/-- Each seed `N² - i` with `1 ≤ i ≤ M` and `N = (M + 2)!` jumps past `N²`. -/
theorem jump (M i : ℕ) (hi1 : 1 ≤ i) (hiM : i ≤ M) :
    (M + 2).factorial * (M + 2).factorial <
      OeisA105210.nextTermFn ((M + 2).factorial * (M + 2).factorial - i) := by
  set N := (M + 2).factorial with hN
  have hN6 : 5 ≤ N := by
    have h1 := Nat.factorial_le (show 3 ≤ M + 2 by omega)
    rw [hN]
    exact le_trans (by decide) h1
  have hidvd : i ∣ N := Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨c, hc⟩ := hidvd
  have hc1 : 1 ≤ c := by
    by_contra! h
    have hc0 : c = 0 := by omega
    simp [hc0] at hc
    omega
  set Q := N * c - 1 with hQ
  have hNc : 5 ≤ N * c := le_trans hN6 (Nat.le_mul_of_pos_right N hc1)
  have hQ1 : Q ≠ 1 := by omega
  set r := Q.minFac
  have hrp : r.Prime := Nat.minFac_prime hQ1
  have hrQ : r ∣ Q := Nat.minFac_dvd Q
  have hrbig : M + 2 < r := by
    by_contra! hcon
    have h1 : r ∣ N := Nat.dvd_factorial hrp.pos hcon
    have h2 : r ∣ N * c := Dvd.dvd.mul_right h1 c
    have h3 : r ∣ N * c - Q := Nat.dvd_sub h2 hrQ
    have h4 : N * c - Q = 1 := by omega
    rw [h4] at h3
    exact hrp.one_lt.ne' (Nat.dvd_one.mp h3)
  have hS : N * N - i = i * Q := by
    have : N * N = i * (N * c) := by rw [hc]; ring
    rw [this, hQ, Nat.mul_sub, mul_one]
  have hrS : r ∣ N * N - i := by rw [hS]; exact Dvd.dvd.mul_left hrQ i
  have hrlt : r < N * N - i := by
    rcases Nat.lt_or_ge 1 i with h2 | h1'
    · have hrQle : r ≤ Q := Nat.minFac_le (by omega)
      rw [hS]
      have : Q < i * Q := by
        have : 0 < Q := by omega
        nlinarith
      omega
    · have hi : i = 1 := by omega
      subst hi
      have hcN : c = N := by omega
      have hfac : N - 1 ∣ Q := by
        rw [hQ, hcN]
        refine ⟨N + 1, ?_⟩
        have h := Nat.mul_self_sub_mul_self_eq N 1
        rw [mul_one] at h
        rw [h, mul_comm]
      have : r ≤ N - 1 := Nat.minFac_le_of_dvd (by omega) hfac
      have : N * 2 ≤ N * N := Nat.mul_le_mul_left N (by omega)
      omega
  have := next_gt hrp hrS hrlt
  omega

end OMA.A105210Aux

open OMA.A105210Aux OMA.R_OeisA105210_conjecture_R1 in
theorem OMA.solution : OMA.R_OeisA105210_conjecture_R1.H1 := by
  intro M
  set N := (M + 2).factorial
  have hN6 : M + 2 ≤ N := Nat.self_le_factorial _
  have hMN : M + 2 ≤ N * N := le_trans hN6 (Nat.le_mul_of_pos_right N (by omega))
  refine ⟨N * N, (Finset.range M).image (fun i => N * N - i), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range] at hi
    omega
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_range, Set.mem_Iio] at hx hy
    simp only at hxy
    omega
  · have big : ∀ j ∈ (Finset.range M).image (fun i => N * N - i),
        N * N < OeisA105210.nextTermFn j := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; simpa using lt_nextTermFn (N * N)
      · exact jump M i hpos hi.le
    intro j hj k hk hjk m hm ⟨h1, h2⟩
    exact hjk ((mem_eq (big j hj) h1 hm).symm.trans (mem_eq (big k hk) h2 hm))
