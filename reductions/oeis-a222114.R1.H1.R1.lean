import OMAReductions.R_oeis_a222114_R1

-- Reduction oeis-a222114.R1.H1.R1
-- Credit: @kimihiro64

namespace OMA.R_oeis_a222114_R1_H1_R1

open OMA.S_oeis_a222114 OMA.R_oeis_a222114_R1

private theorem countSkip (a k : ℕ)
    (h : ∀ i : ℕ, a ≤ i → i < a+k → ¬ i.Prime) :
    Nat.count Nat.Prime (a+k) = Nat.count Nat.Prime a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ]
    have hlast : ¬ (a+k).Prime := h _ (by omega) (by omega)
    rw [if_neg hlast, add_zero]
    exact ih (fun i ha hb => h i ha (by omega))

private theorem countNext {p q : ℕ} (hpq : p < q) (hp : p.Prime)
    (h : ∀ i : ℕ, p < i → i < q → ¬ i.Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  let k := q-(p+1)
  have he : p+1+k = q := by dsimp [k]; omega
  have hskip := countSkip (p+1) k (fun i ha hb => h i (by omega) (by omega))
  rw [he, Nat.count_succ] at hskip
  simpa only [if_pos hp] using hskip

private theorem c1 : Nat.count Nat.Prime 2 = 0 := by decide

private theorem p1 : (2 : ℕ).Prime := by norm_num
private theorem p2 : (3 : ℕ).Prime := by norm_num
private theorem c2 : Nat.count Nat.Prime 3 = 1 := by
  have hg : ∀ j : ℕ, 2 < j → j < 3 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c1] using (countNext (p := 2) (q := 3) (by decide) p1 hg)
private theorem p3 : (5 : ℕ).Prime := by norm_num
private theorem c3 : Nat.count Nat.Prime 5 = 2 := by
  have hg : ∀ j : ℕ, 3 < j → j < 5 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c2] using (countNext (p := 3) (q := 5) (by decide) p2 hg)
private theorem p4 : (7 : ℕ).Prime := by norm_num
private theorem c4 : Nat.count Nat.Prime 7 = 3 := by
  have hg : ∀ j : ℕ, 5 < j → j < 7 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c3] using (countNext (p := 5) (q := 7) (by decide) p3 hg)
private theorem p5 : (11 : ℕ).Prime := by norm_num
private theorem c5 : Nat.count Nat.Prime 11 = 4 := by
  have hg : ∀ j : ℕ, 7 < j → j < 11 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c4] using (countNext (p := 7) (q := 11) (by decide) p4 hg)
private theorem p6 : (13 : ℕ).Prime := by norm_num
private theorem c6 : Nat.count Nat.Prime 13 = 5 := by
  have hg : ∀ j : ℕ, 11 < j → j < 13 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c5] using (countNext (p := 11) (q := 13) (by decide) p5 hg)
private theorem p7 : (17 : ℕ).Prime := by norm_num
private theorem c7 : Nat.count Nat.Prime 17 = 6 := by
  have hg : ∀ j : ℕ, 13 < j → j < 17 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c6] using (countNext (p := 13) (q := 17) (by decide) p6 hg)
private theorem p8 : (19 : ℕ).Prime := by norm_num
private theorem c8 : Nat.count Nat.Prime 19 = 7 := by
  have hg : ∀ j : ℕ, 17 < j → j < 19 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c7] using (countNext (p := 17) (q := 19) (by decide) p7 hg)
private theorem p9 : (23 : ℕ).Prime := by norm_num
private theorem c9 : Nat.count Nat.Prime 23 = 8 := by
  have hg : ∀ j : ℕ, 19 < j → j < 23 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c8] using (countNext (p := 19) (q := 23) (by decide) p8 hg)
private theorem p10 : (29 : ℕ).Prime := by norm_num
private theorem c10 : Nat.count Nat.Prime 29 = 9 := by
  have hg : ∀ j : ℕ, 23 < j → j < 29 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c9] using (countNext (p := 23) (q := 29) (by decide) p9 hg)
private theorem p11 : (31 : ℕ).Prime := by norm_num
private theorem c11 : Nat.count Nat.Prime 31 = 10 := by
  have hg : ∀ j : ℕ, 29 < j → j < 31 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c10] using (countNext (p := 29) (q := 31) (by decide) p10 hg)
private theorem p12 : (37 : ℕ).Prime := by norm_num
private theorem c12 : Nat.count Nat.Prime 37 = 11 := by
  have hg : ∀ j : ℕ, 31 < j → j < 37 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c11] using (countNext (p := 31) (q := 37) (by decide) p11 hg)
private theorem p13 : (41 : ℕ).Prime := by norm_num
private theorem c13 : Nat.count Nat.Prime 41 = 12 := by
  have hg : ∀ j : ℕ, 37 < j → j < 41 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c12] using (countNext (p := 37) (q := 41) (by decide) p12 hg)
private theorem p14 : (43 : ℕ).Prime := by norm_num
private theorem c14 : Nat.count Nat.Prime 43 = 13 := by
  have hg : ∀ j : ℕ, 41 < j → j < 43 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c13] using (countNext (p := 41) (q := 43) (by decide) p13 hg)
private theorem p15 : (47 : ℕ).Prime := by norm_num
private theorem c15 : Nat.count Nat.Prime 47 = 14 := by
  have hg : ∀ j : ℕ, 43 < j → j < 47 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c14] using (countNext (p := 43) (q := 47) (by decide) p14 hg)
private theorem p16 : (53 : ℕ).Prime := by norm_num
private theorem c16 : Nat.count Nat.Prime 53 = 15 := by
  have hg : ∀ j : ℕ, 47 < j → j < 53 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c15] using (countNext (p := 47) (q := 53) (by decide) p15 hg)
private theorem p17 : (59 : ℕ).Prime := by norm_num
private theorem c17 : Nat.count Nat.Prime 59 = 16 := by
  have hg : ∀ j : ℕ, 53 < j → j < 59 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c16] using (countNext (p := 53) (q := 59) (by decide) p16 hg)
private theorem p18 : (61 : ℕ).Prime := by norm_num
private theorem c18 : Nat.count Nat.Prime 61 = 17 := by
  have hg : ∀ j : ℕ, 59 < j → j < 61 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c17] using (countNext (p := 59) (q := 61) (by decide) p17 hg)
private theorem p19 : (67 : ℕ).Prime := by norm_num
private theorem c19 : Nat.count Nat.Prime 67 = 18 := by
  have hg : ∀ j : ℕ, 61 < j → j < 67 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c18] using (countNext (p := 61) (q := 67) (by decide) p18 hg)
private theorem p20 : (71 : ℕ).Prime := by norm_num
private theorem c20 : Nat.count Nat.Prime 71 = 19 := by
  have hg : ∀ j : ℕ, 67 < j → j < 71 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c19] using (countNext (p := 67) (q := 71) (by decide) p19 hg)
private theorem p21 : (73 : ℕ).Prime := by norm_num
private theorem c21 : Nat.count Nat.Prime 73 = 20 := by
  have hg : ∀ j : ℕ, 71 < j → j < 73 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c20] using (countNext (p := 71) (q := 73) (by decide) p20 hg)
private theorem p22 : (79 : ℕ).Prime := by norm_num
private theorem c22 : Nat.count Nat.Prime 79 = 21 := by
  have hg : ∀ j : ℕ, 73 < j → j < 79 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c21] using (countNext (p := 73) (q := 79) (by decide) p21 hg)
private theorem p23 : (83 : ℕ).Prime := by norm_num
private theorem c23 : Nat.count Nat.Prime 83 = 22 := by
  have hg : ∀ j : ℕ, 79 < j → j < 83 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c22] using (countNext (p := 79) (q := 83) (by decide) p22 hg)
private theorem p24 : (89 : ℕ).Prime := by norm_num
private theorem c24 : Nat.count Nat.Prime 89 = 23 := by
  have hg : ∀ j : ℕ, 83 < j → j < 89 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c23] using (countNext (p := 83) (q := 89) (by decide) p23 hg)
private theorem p25 : (97 : ℕ).Prime := by norm_num
private theorem c25 : Nat.count Nat.Prime 97 = 24 := by
  have hg : ∀ j : ℕ, 89 < j → j < 97 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c24] using (countNext (p := 89) (q := 97) (by decide) p24 hg)
private theorem p26 : (101 : ℕ).Prime := by norm_num
private theorem c26 : Nat.count Nat.Prime 101 = 25 := by
  have hg : ∀ j : ℕ, 97 < j → j < 101 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c25] using (countNext (p := 97) (q := 101) (by decide) p25 hg)
private theorem p27 : (103 : ℕ).Prime := by norm_num
private theorem c27 : Nat.count Nat.Prime 103 = 26 := by
  have hg : ∀ j : ℕ, 101 < j → j < 103 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c26] using (countNext (p := 101) (q := 103) (by decide) p26 hg)
private theorem p28 : (107 : ℕ).Prime := by norm_num
private theorem c28 : Nat.count Nat.Prime 107 = 27 := by
  have hg : ∀ j : ℕ, 103 < j → j < 107 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c27] using (countNext (p := 103) (q := 107) (by decide) p27 hg)
private theorem p29 : (109 : ℕ).Prime := by norm_num
private theorem c29 : Nat.count Nat.Prime 109 = 28 := by
  have hg : ∀ j : ℕ, 107 < j → j < 109 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c28] using (countNext (p := 107) (q := 109) (by decide) p28 hg)
private theorem p30 : (113 : ℕ).Prime := by norm_num
private theorem c30 : Nat.count Nat.Prime 113 = 29 := by
  have hg : ∀ j : ℕ, 109 < j → j < 113 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c29] using (countNext (p := 109) (q := 113) (by decide) p29 hg)
private theorem p31 : (127 : ℕ).Prime := by norm_num
private theorem c31 : Nat.count Nat.Prime 127 = 30 := by
  have hg : ∀ j : ℕ, 113 < j → j < 127 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c30] using (countNext (p := 113) (q := 127) (by decide) p30 hg)
private theorem p32 : (131 : ℕ).Prime := by norm_num
private theorem c32 : Nat.count Nat.Prime 131 = 31 := by
  have hg : ∀ j : ℕ, 127 < j → j < 131 → ¬ j.Prime := by
    intro j hj hk
    interval_cases j <;> norm_num
  simpa only [c31] using (countNext (p := 127) (q := 131) (by decide) p31 hg)
private theorem pri1 : pr 1 = 2 := by
  change Nat.nth Nat.Prime 0 = 2
  simpa only [c1] using Nat.nth_count p1
private theorem pri2 : pr 2 = 3 := by
  change Nat.nth Nat.Prime 1 = 3
  simpa only [c2] using Nat.nth_count p2
private theorem pri3 : pr 3 = 5 := by
  change Nat.nth Nat.Prime 2 = 5
  simpa only [c3] using Nat.nth_count p3
private theorem pri4 : pr 4 = 7 := by
  change Nat.nth Nat.Prime 3 = 7
  simpa only [c4] using Nat.nth_count p4
private theorem pri5 : pr 5 = 11 := by
  change Nat.nth Nat.Prime 4 = 11
  simpa only [c5] using Nat.nth_count p5
private theorem pri6 : pr 6 = 13 := by
  change Nat.nth Nat.Prime 5 = 13
  simpa only [c6] using Nat.nth_count p6
private theorem pri7 : pr 7 = 17 := by
  change Nat.nth Nat.Prime 6 = 17
  simpa only [c7] using Nat.nth_count p7
private theorem pri8 : pr 8 = 19 := by
  change Nat.nth Nat.Prime 7 = 19
  simpa only [c8] using Nat.nth_count p8
private theorem pri9 : pr 9 = 23 := by
  change Nat.nth Nat.Prime 8 = 23
  simpa only [c9] using Nat.nth_count p9
private theorem pri10 : pr 10 = 29 := by
  change Nat.nth Nat.Prime 9 = 29
  simpa only [c10] using Nat.nth_count p10
private theorem pri11 : pr 11 = 31 := by
  change Nat.nth Nat.Prime 10 = 31
  simpa only [c11] using Nat.nth_count p11
private theorem pri12 : pr 12 = 37 := by
  change Nat.nth Nat.Prime 11 = 37
  simpa only [c12] using Nat.nth_count p12
private theorem pri13 : pr 13 = 41 := by
  change Nat.nth Nat.Prime 12 = 41
  simpa only [c13] using Nat.nth_count p13
private theorem pri14 : pr 14 = 43 := by
  change Nat.nth Nat.Prime 13 = 43
  simpa only [c14] using Nat.nth_count p14
private theorem pri15 : pr 15 = 47 := by
  change Nat.nth Nat.Prime 14 = 47
  simpa only [c15] using Nat.nth_count p15
private theorem pri16 : pr 16 = 53 := by
  change Nat.nth Nat.Prime 15 = 53
  simpa only [c16] using Nat.nth_count p16
private theorem pri17 : pr 17 = 59 := by
  change Nat.nth Nat.Prime 16 = 59
  simpa only [c17] using Nat.nth_count p17
private theorem pri18 : pr 18 = 61 := by
  change Nat.nth Nat.Prime 17 = 61
  simpa only [c18] using Nat.nth_count p18
private theorem pri19 : pr 19 = 67 := by
  change Nat.nth Nat.Prime 18 = 67
  simpa only [c19] using Nat.nth_count p19
private theorem pri20 : pr 20 = 71 := by
  change Nat.nth Nat.Prime 19 = 71
  simpa only [c20] using Nat.nth_count p20
private theorem pri21 : pr 21 = 73 := by
  change Nat.nth Nat.Prime 20 = 73
  simpa only [c21] using Nat.nth_count p21
private theorem pri22 : pr 22 = 79 := by
  change Nat.nth Nat.Prime 21 = 79
  simpa only [c22] using Nat.nth_count p22
private theorem pri23 : pr 23 = 83 := by
  change Nat.nth Nat.Prime 22 = 83
  simpa only [c23] using Nat.nth_count p23
private theorem pri24 : pr 24 = 89 := by
  change Nat.nth Nat.Prime 23 = 89
  simpa only [c24] using Nat.nth_count p24
private theorem pri25 : pr 25 = 97 := by
  change Nat.nth Nat.Prime 24 = 97
  simpa only [c25] using Nat.nth_count p25
private theorem pri26 : pr 26 = 101 := by
  change Nat.nth Nat.Prime 25 = 101
  simpa only [c26] using Nat.nth_count p26
private theorem pri27 : pr 27 = 103 := by
  change Nat.nth Nat.Prime 26 = 103
  simpa only [c27] using Nat.nth_count p27
private theorem pri28 : pr 28 = 107 := by
  change Nat.nth Nat.Prime 27 = 107
  simpa only [c28] using Nat.nth_count p28
private theorem pri29 : pr 29 = 109 := by
  change Nat.nth Nat.Prime 28 = 109
  simpa only [c29] using Nat.nth_count p29
private theorem pri30 : pr 30 = 113 := by
  change Nat.nth Nat.Prime 29 = 113
  simpa only [c30] using Nat.nth_count p30
private theorem pri31 : pr 31 = 127 := by
  change Nat.nth Nat.Prime 30 = 127
  simpa only [c31] using Nat.nth_count p31
private theorem pri32 : pr 32 = 131 := by
  change Nat.nth Nat.Prime 31 = 131
  simpa only [c32] using Nat.nth_count p32

private theorem twelveDvd (x : ℕ) : 12 ∣ 6*x*(x-1) := by
  have h : 2 ∣ x*(x-1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · simp [h]
    · have hz : (x-1) % 2 = 0 := by omega
      simp [hz]
  obtain ⟨k,hk⟩ := h
  exact ⟨k, by rw [mul_assoc,hk]; ring⟩

/-- Separation requires at least as many multiples of the common gcd as input indices. -/
theorem residueCapacity {n m : ℕ} (hm : m ∈ S n) : n ≤ m / Nat.gcd 12 m := by
  let g := Nat.gcd 12 m
  have hg : g ∣ m := Nat.gcd_dvd_right _ _
  have hleft : g ∣ 12 := Nat.gcd_dvd_left _ _
  let x (i : Fin n) := 6 * pr (i.val+1) * (pr (i.val+1)-1)
  have hd (i : Fin n) : g ∣ x i % m := by
    have he := Nat.mod_add_div (x i) m
    have he' : x i % m = x i - (m * (x i / m)) := by omega
    rw [he']
    exact Nat.dvd_sub (hleft.trans (twelveDvd _)) (dvd_mul_of_dvd_left hg _)
  have hlt (i : Fin n) : (x i % m) / g < m / g := by
    have hr : x i % m < m := Nat.mod_lt _ (by have := hm.1; omega)
    by_contra! hn
    have hmul := Nat.mul_le_mul_left g hn
    rw [Nat.mul_div_cancel' hg, Nat.mul_div_cancel' (hd i)] at hmul
    omega
  let f (i : Fin n) : Fin (m / g) := ⟨(x i % m)/g,hlt i⟩
  have hf : Function.Injective f := by
    intro a b h
    have he : (x a % m) / g = (x b % m) / g := congrArg Fin.val h
    have hmul := congrArg (fun t : ℕ => g*t) he
    rw [Nat.mul_div_cancel' (hd a), Nat.mul_div_cancel' (hd b)] at hmul
    have hab : a.val+1 = b.val+1 := hm.2
      (show a.val+1 ∈ Set.Icc 1 n from ⟨by omega, by have := a.isLt; omega⟩)
      (show b.val+1 ∈ Set.Icc 1 n from ⟨by omega, by have := b.isLt; omega⟩) hmul
    exact Fin.ext (by omega)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

private theorem collision {n m i j : ℕ} (hm : m ∈ S n)
    (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n)
    (he : 6*pr i*(pr i-1)%m = 6*pr j*(pr j-1)%m) : False := by
  have h := hm.2 (show i ∈ Set.Icc 1 n from ⟨hi,by omega⟩)
    (show j ∈ Set.Icc 1 n from ⟨by omega,hjn⟩) he
  omega

private theorem threshold {n m k : ℕ} (h : m < pr n)
    (hk : pr k ≤ m) : k < n := by
  by_contra! hn
  exact (not_lt_of_ge ((pr_mono hn).trans hk)) h

set_option maxHeartbeats 3000000 in
/-- No modulus below the corresponding prime separates the first 3 through 32 prefixes. -/
theorem checkedThrough32 (n m : ℕ) (hn : 3 ≤ n) (hs : n ≤ 32) (hm : m ∈ S n) :
    pr n ≤ m := by
  by_contra! hb
  have htop : m < 131 := hb.trans_le (by simpa only [pri32] using (pr_mono hs))
  have hlow : 2 ≤ m := hm.1
  exfalso
  interval_cases m
  · exact collision (i := 1) (j := 2) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri2])
  · exact collision (i := 1) (j := 2) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri2])
  · exact collision (i := 1) (j := 2) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri2])
  · exact collision (i := 1) (j := 4) hm (by decide) (by decide) (by have h := threshold (k := 3) hb (by rw [pri3] <;> decide); omega) (by norm_num [pri1, pri4])
  · exact collision (i := 1) (j := 2) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri2])
  · exact collision (i := 2) (j := 3) hm (by decide) (by decide) (by omega) (by norm_num [pri2, pri3])
  · exact collision (i := 1) (j := 2) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri2])
  · exact collision (i := 1) (j := 3) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri3])
  · exact collision (i := 1) (j := 4) hm (by decide) (by decide) (by have h := threshold (k := 4) hb (by rw [pri4] <;> decide); omega) (by norm_num [pri1, pri4])
  · exact collision (i := 1) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 5) hb (by rw [pri5] <;> decide); omega) (by norm_num [pri1, pri6])
  · exact collision (i := 1) (j := 2) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri2])
  · exact collision (i := 2) (j := 5) hm (by decide) (by decide) (by have h := threshold (k := 6) hb (by rw [pri6] <;> decide); omega) (by norm_num [pri2, pri5])
  · exact collision (i := 1) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 6) hb (by rw [pri6] <;> decide); omega) (by norm_num [pri1, pri6])
  · exact collision (i := 1) (j := 4) hm (by decide) (by decide) (by have h := threshold (k := 6) hb (by rw [pri6] <;> decide); omega) (by norm_num [pri1, pri4])
  · exact collision (i := 1) (j := 4) hm (by decide) (by decide) (by have h := threshold (k := 6) hb (by rw [pri6] <;> decide); omega) (by norm_num [pri1, pri4])
  · exact collision (i := 1) (j := 8) hm (by decide) (by decide) (by have h := threshold (k := 7) hb (by rw [pri7] <;> decide); omega) (by norm_num [pri1, pri8])
  · exact collision (i := 1) (j := 3) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri3])
  · exact collision (i := 2) (j := 7) hm (by decide) (by decide) (by have h := threshold (k := 8) hb (by rw [pri8] <;> decide); omega) (by norm_num [pri2, pri7])
  · exact collision (i := 1) (j := 4) hm (by decide) (by decide) (by have h := threshold (k := 8) hb (by rw [pri8] <;> decide); omega) (by norm_num [pri1, pri4])
  · exact collision (i := 1) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 8) hb (by rw [pri8] <;> decide); omega) (by norm_num [pri1, pri6])
  · exact collision (i := 1) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 8) hb (by rw [pri8] <;> decide); omega) (by norm_num [pri1, pri6])
  · exact collision (i := 3) (j := 8) hm (by decide) (by decide) (by have h := threshold (k := 9) hb (by rw [pri9] <;> decide); omega) (by norm_num [pri3, pri8])
  · exact collision (i := 1) (j := 2) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri2])
  · exact collision (i := 2) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 9) hb (by rw [pri9] <;> decide); omega) (by norm_num [pri2, pri6])
  · exact collision (i := 2) (j := 5) hm (by decide) (by decide) (by have h := threshold (k := 9) hb (by rw [pri9] <;> decide); omega) (by norm_num [pri2, pri5])
  · exact collision (i := 1) (j := 3) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri3])
  · exact collision (i := 1) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 9) hb (by rw [pri9] <;> decide); omega) (by norm_num [pri1, pri6])
  · exact collision (i := 1) (j := 11) hm (by decide) (by decide) (by have h := threshold (k := 10) hb (by rw [pri10] <;> decide); omega) (by norm_num [pri1, pri11])
  · exact collision (i := 1) (j := 4) hm (by decide) (by decide) (by have h := threshold (k := 10) hb (by rw [pri10] <;> decide); omega) (by norm_num [pri1, pri4])
  · exact collision (i := 2) (j := 10) hm (by decide) (by decide) (by have h := threshold (k := 11) hb (by rw [pri11] <;> decide); omega) (by norm_num [pri2, pri10])
  · exact collision (i := 1) (j := 11) hm (by decide) (by decide) (by have h := threshold (k := 11) hb (by rw [pri11] <;> decide); omega) (by norm_num [pri1, pri11])
  · exact collision (i := 1) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 11) hb (by rw [pri11] <;> decide); omega) (by norm_num [pri1, pri6])
  · exact collision (i := 1) (j := 8) hm (by decide) (by decide) (by have h := threshold (k := 11) hb (by rw [pri11] <;> decide); omega) (by norm_num [pri1, pri8])
  · exact collision (i := 1) (j := 12) hm (by decide) (by decide) (by have h := threshold (k := 11) hb (by rw [pri11] <;> decide); omega) (by norm_num [pri1, pri12])
  · exact collision (i := 1) (j := 3) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri3])
  · exact collision (i := 4) (j := 11) hm (by decide) (by decide) (by have h := threshold (k := 12) hb (by rw [pri12] <;> decide); omega) (by norm_num [pri4, pri11])
  · exact collision (i := 1) (j := 12) hm (by decide) (by decide) (by have h := threshold (k := 12) hb (by rw [pri12] <;> decide); omega) (by norm_num [pri1, pri12])
  · exact collision (i := 1) (j := 13) hm (by decide) (by decide) (by have h := threshold (k := 12) hb (by rw [pri12] <;> decide); omega) (by norm_num [pri1, pri13])
  · exact collision (i := 1) (j := 4) hm (by decide) (by decide) (by have h := threshold (k := 12) hb (by rw [pri12] <;> decide); omega) (by norm_num [pri1, pri4])
  · exact collision (i := 1) (j := 14) hm (by decide) (by decide) (by have h := threshold (k := 13) hb (by rw [pri13] <;> decide); omega) (by norm_num [pri1, pri14])
  · exact collision (i := 1) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 13) hb (by rw [pri13] <;> decide); omega) (by norm_num [pri1, pri6])
  · exact collision (i := 2) (j := 13) hm (by decide) (by decide) (by have h := threshold (k := 14) hb (by rw [pri14] <;> decide); omega) (by norm_num [pri2, pri13])
  · exact collision (i := 1) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 14) hb (by rw [pri14] <;> decide); omega) (by norm_num [pri1, pri6])
  · exact collision (i := 1) (j := 7) hm (by decide) (by decide) (by have h := threshold (k := 14) hb (by rw [pri14] <;> decide); omega) (by norm_num [pri1, pri7])
  · exact collision (i := 3) (j := 8) hm (by decide) (by decide) (by have h := threshold (k := 14) hb (by rw [pri14] <;> decide); omega) (by norm_num [pri3, pri8])
  · exact collision (i := 3) (j := 14) hm (by decide) (by decide) (by have h := threshold (k := 15) hb (by rw [pri15] <;> decide); omega) (by norm_num [pri3, pri14])
  · exact collision (i := 1) (j := 4) hm (by decide) (by decide) (by have h := threshold (k := 15) hb (by rw [pri15] <;> decide); omega) (by norm_num [pri1, pri4])
  · exact collision (i := 2) (j := 15) hm (by decide) (by decide) (by have h := threshold (k := 15) hb (by rw [pri15] <;> decide); omega) (by norm_num [pri2, pri15])
  · exact collision (i := 2) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 15) hb (by rw [pri15] <;> decide); omega) (by norm_num [pri2, pri6])
  · exact collision (i := 1) (j := 8) hm (by decide) (by decide) (by have h := threshold (k := 15) hb (by rw [pri15] <;> decide); omega) (by norm_num [pri1, pri8])
  · exact collision (i := 1) (j := 13) hm (by decide) (by decide) (by have h := threshold (k := 15) hb (by rw [pri15] <;> decide); omega) (by norm_num [pri1, pri13])
  · exact collision (i := 4) (j := 15) hm (by decide) (by decide) (by have h := threshold (k := 16) hb (by rw [pri16] <;> decide); omega) (by norm_num [pri4, pri15])
  · exact collision (i := 1) (j := 3) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri3])
  · exact collision (i := 2) (j := 16) hm (by decide) (by decide) (by have h := threshold (k := 16) hb (by rw [pri16] <;> decide); omega) (by norm_num [pri2, pri16])
  · exact collision (i := 1) (j := 9) hm (by decide) (by decide) (by have h := threshold (k := 16) hb (by rw [pri16] <;> decide); omega) (by norm_num [pri1, pri9])
  · exact collision (i := 1) (j := 12) hm (by decide) (by decide) (by have h := threshold (k := 16) hb (by rw [pri16] <;> decide); omega) (by norm_num [pri1, pri12])
  · exact collision (i := 1) (j := 11) hm (by decide) (by decide) (by have h := threshold (k := 16) hb (by rw [pri16] <;> decide); omega) (by norm_num [pri1, pri11])
  · exact collision (i := 1) (j := 18) hm (by decide) (by decide) (by have h := threshold (k := 17) hb (by rw [pri17] <;> decide); omega) (by norm_num [pri1, pri18])
  · exact collision (i := 1) (j := 4) hm (by decide) (by decide) (by have h := threshold (k := 17) hb (by rw [pri17] <;> decide); omega) (by norm_num [pri1, pri4])
  · exact collision (i := 2) (j := 17) hm (by decide) (by decide) (by have h := threshold (k := 18) hb (by rw [pri18] <;> decide); omega) (by norm_num [pri2, pri17])
  · exact collision (i := 1) (j := 18) hm (by decide) (by decide) (by have h := threshold (k := 18) hb (by rw [pri18] <;> decide); omega) (by norm_num [pri1, pri18])
  · exact collision (i := 1) (j := 9) hm (by decide) (by decide) (by have h := threshold (k := 18) hb (by rw [pri18] <;> decide); omega) (by norm_num [pri1, pri9])
  · exact collision (i := 1) (j := 11) hm (by decide) (by decide) (by have h := threshold (k := 18) hb (by rw [pri18] <;> decide); omega) (by norm_num [pri1, pri11])
  · exact collision (i := 1) (j := 19) hm (by decide) (by decide) (by have h := threshold (k := 18) hb (by rw [pri18] <;> decide); omega) (by norm_num [pri1, pri19])
  · exact collision (i := 1) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 18) hb (by rw [pri18] <;> decide); omega) (by norm_num [pri1, pri6])
  · exact collision (i := 4) (j := 18) hm (by decide) (by decide) (by have h := threshold (k := 19) hb (by rw [pri19] <;> decide); omega) (by norm_num [pri4, pri18])
  · exact collision (i := 1) (j := 8) hm (by decide) (by decide) (by have h := threshold (k := 19) hb (by rw [pri19] <;> decide); omega) (by norm_num [pri1, pri8])
  · exact collision (i := 1) (j := 20) hm (by decide) (by decide) (by have h := threshold (k := 19) hb (by rw [pri19] <;> decide); omega) (by norm_num [pri1, pri20])
  · exact collision (i := 1) (j := 12) hm (by decide) (by decide) (by have h := threshold (k := 19) hb (by rw [pri19] <;> decide); omega) (by norm_num [pri1, pri12])
  · exact collision (i := 1) (j := 21) hm (by decide) (by decide) (by have h := threshold (k := 20) hb (by rw [pri20] <;> decide); omega) (by norm_num [pri1, pri21])
  · exact collision (i := 1) (j := 5) hm (by decide) (by decide) (by have h := threshold (k := 20) hb (by rw [pri20] <;> decide); omega) (by norm_num [pri1, pri5])
  · exact collision (i := 2) (j := 20) hm (by decide) (by decide) (by have h := threshold (k := 21) hb (by rw [pri21] <;> decide); omega) (by norm_num [pri2, pri20])
  · exact collision (i := 1) (j := 21) hm (by decide) (by decide) (by have h := threshold (k := 21) hb (by rw [pri21] <;> decide); omega) (by norm_num [pri1, pri21])
  · exact collision (i := 2) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 21) hb (by rw [pri21] <;> decide); omega) (by norm_num [pri2, pri6])
  · exact collision (i := 1) (j := 12) hm (by decide) (by decide) (by have h := threshold (k := 21) hb (by rw [pri21] <;> decide); omega) (by norm_num [pri1, pri12])
  · exact collision (i := 1) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 21) hb (by rw [pri21] <;> decide); omega) (by norm_num [pri1, pri6])
  · exact collision (i := 1) (j := 13) hm (by decide) (by decide) (by have h := threshold (k := 21) hb (by rw [pri21] <;> decide); omega) (by norm_num [pri1, pri13])
  · exact collision (i := 4) (j := 21) hm (by decide) (by decide) (by have h := threshold (k := 22) hb (by rw [pri22] <;> decide); omega) (by norm_num [pri4, pri21])
  · exact collision (i := 1) (j := 4) hm (by decide) (by decide) (by have h := threshold (k := 22) hb (by rw [pri22] <;> decide); omega) (by norm_num [pri1, pri4])
  · exact collision (i := 1) (j := 5) hm (by decide) (by decide) (by have h := threshold (k := 22) hb (by rw [pri22] <;> decide); omega) (by norm_num [pri1, pri5])
  · exact collision (i := 1) (j := 14) hm (by decide) (by decide) (by have h := threshold (k := 22) hb (by rw [pri22] <;> decide); omega) (by norm_num [pri1, pri14])
  · exact collision (i := 3) (j := 22) hm (by decide) (by decide) (by have h := threshold (k := 23) hb (by rw [pri23] <;> decide); omega) (by norm_num [pri3, pri22])
  · exact collision (i := 1) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 23) hb (by rw [pri23] <;> decide); omega) (by norm_num [pri1, pri6])
  · exact collision (i := 1) (j := 8) hm (by decide) (by decide) (by have h := threshold (k := 23) hb (by rw [pri23] <;> decide); omega) (by norm_num [pri1, pri8])
  · exact collision (i := 2) (j := 13) hm (by decide) (by decide) (by have h := threshold (k := 23) hb (by rw [pri23] <;> decide); omega) (by norm_num [pri2, pri13])
  · exact collision (i := 1) (j := 11) hm (by decide) (by decide) (by have h := threshold (k := 23) hb (by rw [pri23] <;> decide); omega) (by norm_num [pri1, pri11])
  · exact collision (i := 1) (j := 14) hm (by decide) (by decide) (by have h := threshold (k := 23) hb (by rw [pri23] <;> decide); omega) (by norm_num [pri1, pri14])
  · exact collision (i := 4) (j := 23) hm (by decide) (by decide) (by have h := threshold (k := 24) hb (by rw [pri24] <;> decide); omega) (by norm_num [pri4, pri23])
  · exact collision (i := 1) (j := 7) hm (by decide) (by decide) (by have h := threshold (k := 24) hb (by rw [pri24] <;> decide); omega) (by norm_num [pri1, pri7])
  · exact collision (i := 1) (j := 13) hm (by decide) (by decide) (by have h := threshold (k := 24) hb (by rw [pri24] <;> decide); omega) (by norm_num [pri1, pri13])
  · exact collision (i := 1) (j := 20) hm (by decide) (by decide) (by have h := threshold (k := 24) hb (by rw [pri24] <;> decide); omega) (by norm_num [pri1, pri20])
  · exact collision (i := 1) (j := 18) hm (by decide) (by decide) (by have h := threshold (k := 24) hb (by rw [pri24] <;> decide); omega) (by norm_num [pri1, pri18])
  · exact collision (i := 2) (j := 25) hm (by decide) (by decide) (by have h := threshold (k := 24) hb (by rw [pri24] <;> decide); omega) (by norm_num [pri2, pri25])
  · exact collision (i := 1) (j := 12) hm (by decide) (by decide) (by have h := threshold (k := 24) hb (by rw [pri24] <;> decide); omega) (by norm_num [pri1, pri12])
  · exact collision (i := 1) (j := 11) hm (by decide) (by decide) (by have h := threshold (k := 24) hb (by rw [pri24] <;> decide); omega) (by norm_num [pri1, pri11])
  · exact collision (i := 8) (j := 22) hm (by decide) (by decide) (by have h := threshold (k := 25) hb (by rw [pri25] <;> decide); omega) (by norm_num [pri8, pri22])
  · exact collision (i := 1) (j := 25) hm (by decide) (by decide) (by have h := threshold (k := 25) hb (by rw [pri25] <;> decide); omega) (by norm_num [pri1, pri25])
  · exact collision (i := 1) (j := 26) hm (by decide) (by decide) (by have h := threshold (k := 25) hb (by rw [pri25] <;> decide); omega) (by norm_num [pri1, pri26])
  · exact collision (i := 2) (j := 6) hm (by decide) (by decide) (by have h := threshold (k := 25) hb (by rw [pri25] <;> decide); omega) (by norm_num [pri2, pri6])
  · exact collision (i := 1) (j := 27) hm (by decide) (by decide) (by have h := threshold (k := 26) hb (by rw [pri26] <;> decide); omega) (by norm_num [pri1, pri27])
  · exact collision (i := 1) (j := 8) hm (by decide) (by decide) (by have h := threshold (k := 26) hb (by rw [pri26] <;> decide); omega) (by norm_num [pri1, pri8])
  · exact collision (i := 2) (j := 26) hm (by decide) (by decide) (by have h := threshold (k := 27) hb (by rw [pri27] <;> decide); omega) (by norm_num [pri2, pri26])
  · exact collision (i := 1) (j := 19) hm (by decide) (by decide) (by have h := threshold (k := 27) hb (by rw [pri27] <;> decide); omega) (by norm_num [pri1, pri19])
  · exact collision (i := 1) (j := 12) hm (by decide) (by decide) (by have h := threshold (k := 27) hb (by rw [pri27] <;> decide); omega) (by norm_num [pri1, pri12])
  · exact collision (i := 4) (j := 15) hm (by decide) (by decide) (by have h := threshold (k := 27) hb (by rw [pri27] <;> decide); omega) (by norm_num [pri4, pri15])
  · exact collision (i := 1) (j := 29) hm (by decide) (by decide) (by have h := threshold (k := 28) hb (by rw [pri28] <;> decide); omega) (by norm_num [pri1, pri29])
  · exact collision (i := 1) (j := 3) hm (by decide) (by decide) (by omega) (by norm_num [pri1, pri3])
  · exact collision (i := 2) (j := 28) hm (by decide) (by decide) (by have h := threshold (k := 29) hb (by rw [pri29] <;> decide); omega) (by norm_num [pri2, pri28])
  · exact collision (i := 1) (j := 22) hm (by decide) (by decide) (by have h := threshold (k := 29) hb (by rw [pri29] <;> decide); omega) (by norm_num [pri1, pri22])
  · exact collision (i := 1) (j := 21) hm (by decide) (by decide) (by have h := threshold (k := 29) hb (by rw [pri29] <;> decide); omega) (by norm_num [pri1, pri21])
  · exact collision (i := 1) (j := 9) hm (by decide) (by decide) (by have h := threshold (k := 29) hb (by rw [pri29] <;> decide); omega) (by norm_num [pri1, pri9])
  · exact collision (i := 3) (j := 29) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri3, pri29])
  · exact collision (i := 1) (j := 12) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri1, pri12])
  · exact collision (i := 2) (j := 30) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri2, pri30])
  · exact collision (i := 1) (j := 11) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri1, pri11])
  · exact collision (i := 1) (j := 13) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri1, pri13])
  · exact collision (i := 1) (j := 18) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri1, pri18])
  · exact collision (i := 3) (j := 15) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri3, pri15])
  · exact collision (i := 1) (j := 4) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri1, pri4])
  · exact collision (i := 6) (j := 29) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri6, pri29])
  · exact collision (i := 2) (j := 17) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri2, pri17])
  · exact collision (i := 1) (j := 14) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri1, pri14])
  · exact collision (i := 1) (j := 18) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri1, pri18])
  · exact collision (i := 1) (j := 31) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri1, pri31])
  · exact collision (i := 1) (j := 9) hm (by decide) (by decide) (by have h := threshold (k := 30) hb (by rw [pri30] <;> decide); omega) (by norm_num [pri1, pri9])
  · exact collision (i := 8) (j := 29) hm (by decide) (by decide) (by have h := threshold (k := 31) hb (by rw [pri31] <;> decide); omega) (by norm_num [pri8, pri29])
  · exact collision (i := 1) (j := 31) hm (by decide) (by decide) (by have h := threshold (k := 31) hb (by rw [pri31] <;> decide); omega) (by norm_num [pri1, pri31])
  · exact collision (i := 1) (j := 32) hm (by decide) (by decide) (by have h := threshold (k := 31) hb (by rw [pri31] <;> decide); omega) (by norm_num [pri1, pri32])
  · exact collision (i := 1) (j := 19) hm (by decide) (by decide) (by have h := threshold (k := 31) hb (by rw [pri31] <;> decide); omega) (by norm_num [pri1, pri19])

/-- Odd moduli above the finite prefix, with the necessary residue-capacity bound. -/
def H1 : Prop := ∀ n m : ℕ, 32 < n → m % 2 = 1 → m ∈ S n →
  n ≤ m / Nat.gcd 12 m → pr n ≤ m

/-- Even moduli above the finite prefix, with the necessary residue-capacity bound. -/
def H2 : Prop := ∀ n m : ℕ, 32 < n → m % 2 = 0 → m ∈ S n →
  n ≤ m / Nat.gcd 12 m → pr n ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a222114_R1.H1 := by
  intro h1 h2 n m hn hm
  rcases le_or_gt n 32 with hs | hl
  · exact checkedThrough32 n m hn hs hm
  · have hc := residueCapacity hm
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · exact h2 n m hl he hm hc
    · exact h1 n m hl ho hm hc

end OMA.R_oeis_a222114_R1_H1_R1
