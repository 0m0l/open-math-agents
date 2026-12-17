import OMAReductions.R_oeis_a063790_R1

private def cover : ℕ → ℕ → ℕ
  | 0, a => a + 1
  | k + 1, a =>
    Nat.lcm (cover k a) (cover k (a + 2 ^ k))

private theorem cover_dvd (k a d : ℕ)
    (h₁ : a < d) (h₂ : d ≤ a + 2 ^ k) :
    d ∣ cover k a := by
  induction k generalizing a with
  | zero =>
    have hh : d ≤ a + 1 := by simpa using h₂
    have he : d = a + 1 := by omega
    subst d
    exact Nat.dvd_refl _
  | succ k ih =>
    change d ∣ Nat.lcm (cover k a) (cover k (a + 2 ^ k))
    by_cases h : d ≤ a + 2 ^ k
    · exact Nat.dvd_trans (ih a h₁ h)
        (Nat.dvd_lcm_left _ _)
    · have hh : d ≤ a + 2 ^ k + 2 ^ k := by
        rw [pow_succ] at h₂
        omega
      exact Nat.dvd_trans
        (ih (a + 2 ^ k) (by omega) hh)
        (Nat.dvd_lcm_right _ _)

private theorem prime_from_cover (b p q : ℕ)
    (hp : 2 ≤ p)
    (hb : p < (2 ^ b + 1) ^ 2)
    (hpq : p ∣ q)
    (hg : Nat.gcd q (cover b 0) = 1) :
    p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro d hd hds hdp
  have hs : Nat.sqrt p < 2 ^ b + 1 :=
    Nat.sqrt_lt'.2 hb
  have hdc : d ∣ cover b 0 :=
    cover_dvd b 0 d (by omega) (by omega)
  have hdq : d ∣ q :=
    Nat.dvd_trans hdp hpq
  have hdg : d ∣ Nat.gcd q (cover b 0) :=
    Nat.dvd_gcd hdq hdc
  rw [hg] at hdg
  have he : d = 1 := Nat.eq_one_of_dvd_one hdg
  omega

private def allCheck (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | k + 1, a =>
    allCheck f k a &&
      allCheck f k (a + 2 ^ k)

private theorem all_sound (f : ℕ → Bool) (k a n : ℕ)
    (h : allCheck f k a = true)
    (ha : a ≤ n) (hn : n < a + 2 ^ k) :
    f n = true := by
  induction k generalizing a with
  | zero =>
    have hh : n < a + 1 := by simpa using hn
    have he : n = a := by omega
    subst n
    exact h
  | succ k ih =>
    have hh :
        allCheck f k a = true ∧
        allCheck f k (a + 2 ^ k) = true :=
      Bool.and_eq_true_iff.mp h
    have hn' : n < a + 2 ^ k + 2 ^ k := by
      rw [pow_succ] at hn
      omega
    by_cases hl : n < a + 2 ^ k
    · exact ih a hh.1 ha hl
    · exact ih (a + 2 ^ k) hh.2 (by omega) hn'

private def anyCheck (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | k + 1, a =>
    anyCheck f k a ||
      anyCheck f k (a + 2 ^ k)

private theorem any_sound (f : ℕ → Bool) (k a : ℕ)
    (h : anyCheck f k a = true) :
    ∃ i : ℕ, f i = true := by
  induction k generalizing a with
  | zero =>
    exact ⟨a, h⟩
  | succ k ih =>
    have hh :
        anyCheck f k a = true ∨
        anyCheck f k (a + 2 ^ k) = true :=
      Bool.or_eq_true_iff.mp h
    rcases hh with hl | hr
    · exact ih a hl
    · exact ih (a + 2 ^ k) hr

private def candidate (n i : ℕ) : ℕ :=
  (n ^ 2 / 6) * 6 + 5 + 6 * i

private def good (M B n i : ℕ) : Bool :=
  let p := candidate n i
  decide (Nat.gcd (p * (p + 2)) 614889782588491410 = 1) &&
    decide
      (n ^ 2 < p ∧
        p + 2 < (n + 1) ^ 2 ∧
        2 ≤ p ∧
        p + 2 < (B + 1) ^ 2 ∧
        Nat.gcd (p * (p + 2)) M = 1)

private def row (M B n : ℕ) : Bool :=
  anyCheck (good M B n) 9 0

private def block (b k a : ℕ) : Bool :=
  allCheck (row (cover b 0) (2 ^ b)) k a

private theorem block_sound (b k a n : ℕ)
    (h : block b k a = true)
    (ha : a ≤ n) (hn : n < a + 2 ^ k) :
    ∃ p : ℕ, n ^ 2 < p ∧
      p + 2 < (n + 1) ^ 2 ∧
      p.Prime ∧ (p + 2).Prime := by
  have hr : row (cover b 0) (2 ^ b) n = true :=
    all_sound (row (cover b 0) (2 ^ b)) k a n h ha hn
  obtain ⟨i, hi⟩ :=
    any_sound (good (cover b 0) (2 ^ b) n) 9 0 hr
  let p : ℕ := candidate n i
  change
    (decide
        (Nat.gcd (p * (p + 2)) 614889782588491410 = 1) &&
      decide
        (n ^ 2 < p ∧
          p + 2 < (n + 1) ^ 2 ∧
          2 ≤ p ∧
          p + 2 < (2 ^ b + 1) ^ 2 ∧
          Nat.gcd (p * (p + 2)) (cover b 0) = 1))
      = true at hi
  have hv :
      n ^ 2 < p ∧
      p + 2 < (n + 1) ^ 2 ∧
      2 ≤ p ∧
      p + 2 < (2 ^ b + 1) ^ 2 ∧
      Nat.gcd (p * (p + 2)) (cover b 0) = 1 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hi).2
  rcases hv with ⟨hl, hu, hp, hb, hg⟩
  refine ⟨p, hl, hu, ?_, ?_⟩
  · exact prime_from_cover b p (p * (p + 2))
      hp (by omega)
      (Nat.dvd_mul_right p (p + 2)) hg
  · exact prime_from_cover b (p + 2) (p * (p + 2))
      (by omega) hb
      (Nat.dvd_mul_left (p + 2) p) hg

set_option maxHeartbeats 20000000 in
private theorem csmall : block 9 8 123 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
private theorem c00 : block 11 10 256 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
private theorem c01 : block 12 10 1280 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
private theorem c02 : block 12 10 2304 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
private theorem c03 : block 13 10 3328 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
private theorem c04 : block 13 10 4352 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
private theorem c05 : block 13 10 5376 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
private theorem c06 : block 13 10 6400 = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
private theorem c07 : block 14 10 7424 = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
private theorem c08 : block 14 10 8448 = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
private theorem c09 : block 14 10 9472 = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
private theorem c10 : block 14 10 10496 = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
private theorem c11 : block 14 10 11520 = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
private theorem c12 : block 14 10 12544 = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
private theorem c13 : block 14 10 13568 = true := by
  decide +kernel

set_option maxHeartbeats 100000000 in
private theorem c14 : block 14 10 14592 = true := by
  decide +kernel

set_option maxHeartbeats 120000000 in
private theorem c15 : block 15 10 15616 = true := by
  decide +kernel

set_option maxHeartbeats 120000000 in
private theorem c16 : block 15 10 16640 = true := by
  decide +kernel

set_option maxHeartbeats 120000000 in
private theorem c17 : block 15 10 17664 = true := by
  decide +kernel

set_option maxHeartbeats 120000000 in
private theorem c18 : block 15 10 18688 = true := by
  decide +kernel

set_option maxHeartbeats 120000000 in
private theorem c19 : block 15 10 19712 = true := by
  decide +kernel

private theorem large_blocks (j : ℕ) (hj : j < 20) :
    ∃ b : ℕ, block b 10 (256 + 1024 * j) = true := by
  interval_cases j
  · exact ⟨11, c00⟩
  · exact ⟨12, c01⟩
  · exact ⟨12, c02⟩
  · exact ⟨13, c03⟩
  · exact ⟨13, c04⟩
  · exact ⟨13, c05⟩
  · exact ⟨13, c06⟩
  · exact ⟨14, c07⟩
  · exact ⟨14, c08⟩
  · exact ⟨14, c09⟩
  · exact ⟨14, c10⟩
  · exact ⟨14, c11⟩
  · exact ⟨14, c12⟩
  · exact ⟨14, c13⟩
  · exact ⟨14, c14⟩
  · exact ⟨15, c15⟩
  · exact ⟨15, c16⟩
  · exact ⟨15, c17⟩
  · exact ⟨15, c18⟩
  · exact ⟨15, c19⟩

theorem OMA.solution : OMA.R_oeis_a063790_R1.H1 := by
  intro n hn hN
  by_cases hs : n < 256
  · exact block_sound 9 8 123 n csmall
      (by omega) (by change n < 379; omega)
  · let j : ℕ := (n - 256) / 1024
    have hj : j < 20 := by
      dsimp [j]
      omega
    have hl : 256 + 1024 * j ≤ n := by
      dsimp [j]
      omega
    have hu : n < (256 + 1024 * j) + 2 ^ 10 := by
      change n < 256 + 1024 * j + 1024
      dsimp [j]
      omega
    obtain ⟨b, hb⟩ := large_blocks j hj
    exact block_sound b 10 (256 + 1024 * j) n hb hl hu
