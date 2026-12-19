import OMAReductions.R_mo_478556_R1

/-!
# Four cubes for all nonexceptional residues modulo nine

Following Demjanenko (1966), we prove that every integer `k` with `k % 6 ≠ 3`
and `k % 9 ∉ {4, 5}` has infinitely many representations as a sum of four
integer cubes. Every class except `k ≡ ±2 (mod 18)` with `83 ∤ k` is covered by
explicit linear or quadratic four-cube identities feeding into `pell_seed`,
while the class `k ≡ 2 (mod 18)` with `83 ∤ k` is covered directly by
Demjanenko's Pell-equation recurrence modulo 83.
-/

namespace OMA.P_mo_478556_R1_H1

open OMA.R_mo_478556_R1

private lemma neg_reps {k : ℤ}
    (h : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = -k}).Infinite := by
  apply (h.image (f := fun x => -x) neg_injective.injOn).mono
  rintro _ ⟨x, hx, rfl⟩
  change (∑ i, (-x i) ^ 3) = -k
  simp only [show ∀ t : ℤ, (-t) ^ 3 = -(t ^ 3) by intro t; ring, Finset.sum_neg_distrib]
  exact congrArg Neg.neg hx

private lemma nonsquare_between (m n : ℤ) (hm : 0 ≤ m)
    (hl : m ^ 2 < n) (hu : n < (m + 1) ^ 2) : ¬ IsSquare n := by
  rintro ⟨x, rfl⟩
  have hx : x * x = |x| ^ 2 := by rw [sq_abs, pow_two]
  by_cases h : |x| ≤ m
  · have hh := mul_self_le_mul_self (abs_nonneg x) h
    nlinarith
  · have hh := mul_self_le_mul_self (by omega : 0 ≤ m + 1) (by omega : m + 1 ≤ |x|)
    nlinarith

private lemma quad_pos (A B C x : ℤ) (hA : 0 < A) (hD : B ^ 2 < 4 * A * C) :
    0 < A * x ^ 2 + B * x + C := by
  have hsq : 0 ≤ (2 * A * x + B) ^ 2 := sq_nonneg _
  nlinarith

private lemma quad_pos_between (A B C k x : ℤ) (hA : 0 < A)
    (h1 : 0 < A * k ^ 2 + B * k + C) (h2 : 0 < A * (k + 1) ^ 2 + B * (k + 1) + C)
    (h3 : 2 * A * k + B ≤ 0) (h4 : 0 ≤ 2 * A * (k + 1) + B) :
    0 < A * x ^ 2 + B * x + C := by
  rcases le_or_gt x k with hx | hx
  · have hle : x - k ≤ 0 := by omega
    nlinarith [sq_nonneg (x - k)]
  · have hge : 0 ≤ x - (k + 1) := by omega
    nlinarith [sq_nonneg (x - (k + 1))]

private lemma pell_seed_any (a b c d k : ℤ) (hsum : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = k)
    (hu : 0 < a + b) (hv : c + d < 0) (hne : a ≠ b ∨ c ≠ d)
    (hns : ¬ IsSquare (-(a + b) * (c + d))) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
  apply pell_seed (max a b) (min a b) (max c d) (min c d) k
  · have h1 : max a b ^ 3 + min a b ^ 3 = a ^ 3 + b ^ 3 := by
      rcases le_total a b with h | h
      · simp [h]; ring
      · simp [h]
    have h2 : max c d ^ 3 + min c d ^ 3 = c ^ 3 + d ^ 3 := by
      rcases le_total c d with h | h
      · simp [h]; ring
      · simp [h]
    linarith
  · rcases le_total a b with h | h <;> simp [h] <;> omega
  · rcases le_total c d with h | h <;> simp [h] <;> omega
  · exact min_le_max
  · exact min_le_max
  · rcases le_total a b with h1 | h1 <;> rcases le_total c d with h2 | h2 <;>
      simp [h1, h2] <;> omega
  · have h1 : max a b + min a b = a + b := by
      rcases le_total a b with h | h
      · simp [h]; ring
      · simp [h]
    have h2 : max c d + min c d = c + d := by
      rcases le_total c d with h | h
      · simp [h]; ring
      · simp [h]
    rw [h1, h2]
    exact hns

private lemma pell_seed_swap (a b c d k : ℤ) (hsum : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = k)
    (hu : a + b < 0) (hv : 0 < c + d) (hne : a ≠ b ∨ c ≠ d)
    (hns : ¬ IsSquare (-(c + d) * (a + b))) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite :=
  pell_seed_any c d a b k (by linarith) hv hu hne.symm hns

/-! ### Part 1: Multiples of 6 (`k % 6 = 0`) -/

private lemma reps_zero : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 0}).Infinite := by
  let f : ℕ → (Fin 4 → ℤ) := fun t => ![(t : ℤ), -(t : ℤ), 0, 0]
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro t1 t2 h
    have h0 := congrFun h 0
    change (t1 : ℤ) = (t2 : ℤ) at h0
    exact Int.ofNat.inj h0
  · intro t
    change ∑ i : Fin 4, (f t i) ^ 3 = 0
    simp [f, Fin.sum_univ_four]
    ring

private lemma reps_36x (x : ℤ) (hx : x ≠ 0) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 36 * x}).Infinite := by
  let a := 378 * x ^ 2 + 6 * x + 1
  let b := -378 * x ^ 2 + 6 * x - 1
  let c := 189 * x ^ 2 - 24 * x
  let d := -189 * x ^ 2 - 24 * x
  apply pell_seed_any a c b d (36 * x)
  · dsimp [a, b, c, d]; ring
  · have h : a + c = 567 * x ^ 2 + (-18) * x + 1 := by dsimp [a, c]; ring
    rw [h]; exact quad_pos 567 (-18) 1 x (by norm_num) (by norm_num)
  · have h : -(b + d) = 567 * x ^ 2 + 18 * x + 1 := by dsimp [b, d]; ring
    have hp := quad_pos 567 18 1 x (by norm_num) (by norm_num)
    linarith
  · left
    have h : a - c = 189 * x ^ 2 + 30 * x + 1 := by dsimp [a, c]; ring
    have hp := quad_pos_between 189 30 1 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · apply nonsquare_between (567 * x ^ 2)
    · positivity
    · have h : -(a + c) * (b + d) - (567 * x ^ 2) ^ 2 = 810 * x ^ 2 + 1 := by dsimp [a, b, c, d]; ring
      nlinarith [sq_nonneg x]
    · have h : (567 * x ^ 2 + 1) ^ 2 - -(a + c) * (b + d) = (18 * x) ^ 2 := by dsimp [a, b, c, d]; ring
      have hsq : 0 < (18 * x) ^ 2 := sq_pos_of_ne_zero (by omega)
      linarith

private lemma reps_36x_24 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 36 * x + 24}).Infinite := by
  let a := 378 * x ^ 2 + 510 * x + 173
  let b := -378 * x ^ 2 - 498 * x - 165
  let c := 189 * x ^ 2 + 228 * x + 68
  let d := -189 * x ^ 2 - 276 * x - 100
  apply pell_seed_any a c b d (36 * x + 24)
  · dsimp [a, b, c, d]; ring
  · have h : a + c = 567 * x ^ 2 + 738 * x + 241 := by dsimp [a, c]; ring
    rw [h]; exact quad_pos 567 738 241 x (by norm_num) (by norm_num)
  · have h : -(b + d) = 567 * x ^ 2 + 774 * x + 265 := by dsimp [b, d]; ring
    have hp := quad_pos 567 774 265 x (by norm_num) (by norm_num)
    linarith
  · left
    have h : a - c = 189 * x ^ 2 + 282 * x + 105 := by dsimp [a, c]; ring
    have hp := quad_pos_between 189 282 105 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · apply nonsquare_between (567 * x ^ 2 + 756 * x + 252)
    · have h : 567 * x ^ 2 + 756 * x + 252 = 63 * (3 * x + 2) ^ 2 := by ring
      rw [h]; positivity
    · have h : -(a + c) * (b + d) - (567 * x ^ 2 + 756 * x + 252) ^ 2 = 810 * x ^ 2 + 1080 * x + 361 := by
        dsimp [a, b, c, d]; ring
      have hp := quad_pos 810 1080 361 x (by norm_num) (by norm_num)
      linarith
    · have h : (567 * x ^ 2 + 756 * x + 252 + 1) ^ 2 - -(a + c) * (b + d) = (18 * x + 12) ^ 2 := by
        dsimp [a, b, c, d]; ring
      have hsq : 0 < (18 * x + 12) ^ 2 := sq_pos_of_ne_zero (by omega)
      linarith

private lemma reps_72x_6 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 72 * x + 6}).Infinite := by
  let a := -756 * x ^ 2 - 138 * x - 7
  let b := 756 * x ^ 2 + 114 * x + 5
  let c := -378 * x ^ 2 - 15 * x + 2
  let d := 378 * x ^ 2 + 111 * x + 6
  apply pell_seed_any b d a c (72 * x + 6)
  · dsimp [a, b, c, d]; ring
  · have h : b + d = 1134 * x ^ 2 + 225 * x + 11 := by dsimp [b, d]; ring
    rw [h]; exact quad_pos_between 1134 225 11 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h : -(a + c) = 1134 * x ^ 2 + 153 * x + 5 := by dsimp [a, c]; ring
    have hp := quad_pos_between 1134 153 5 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · left
    intro heq
    have h : 3 * (126 * x ^ 2 + x) = 1 := by dsimp [b, d] at heq; linarith
    omega
  · apply nonsquare_between (1134 * x ^ 2 + 189 * x + 7)
    · exact (quad_pos_between 1134 189 7 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).le
    · have h : -(b + d) * (a + c) - (1134 * x ^ 2 + 189 * x + 7) ^ 2 = 972 * x ^ 2 + 162 * x + 6 := by
        dsimp [a, b, c, d]; ring
      have hp := quad_pos_between 972 162 6 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have h : (1134 * x ^ 2 + 189 * x + 7 + 1) ^ 2 - -(b + d) * (a + c) = (36 * x + 3) ^ 2 := by
        dsimp [a, b, c, d]; ring
      have hsq : 0 < (36 * x + 3) ^ 2 := sq_pos_of_ne_zero (by omega)
      linarith

private lemma reps_72x_18 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 72 * x + 18}).Infinite := by
  let a := -756 * x ^ 2 - 390 * x - 51
  let b := 756 * x ^ 2 + 366 * x + 45
  let c := -378 * x ^ 2 - 141 * x - 11
  let d := 378 * x ^ 2 + 237 * x + 35
  apply pell_seed_any b d a c (72 * x + 18)
  · dsimp [a, b, c, d]; ring
  · have h : b + d = 1134 * x ^ 2 + 603 * x + 80 := by dsimp [b, d]; ring
    rw [h]; exact quad_pos_between 1134 603 80 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h : -(a + c) = 1134 * x ^ 2 + 531 * x + 62 := by dsimp [a, c]; ring
    have hp := quad_pos_between 1134 531 62 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · left
    have h : b - d = 378 * x ^ 2 + 129 * x + 10 := by dsimp [b, d]; ring
    have hp := quad_pos_between 378 129 10 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · apply nonsquare_between (1134 * x ^ 2 + 567 * x + 70)
    · exact (quad_pos_between 1134 567 70 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).le
    · have h : -(b + d) * (a + c) - (1134 * x ^ 2 + 567 * x + 70) ^ 2 = 972 * x ^ 2 + 486 * x + 60 := by
        dsimp [a, b, c, d]; ring
      have hp := quad_pos_between 972 486 60 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have h : (1134 * x ^ 2 + 567 * x + 70 + 1) ^ 2 - -(b + d) * (a + c) = (36 * x + 9) ^ 2 := by
        dsimp [a, b, c, d]; ring
      have hsq : 0 < (36 * x + 9) ^ 2 := sq_pos_of_ne_zero (by omega)
      linarith

private lemma reps_72x_42 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 72 * x + 42}).Infinite := by
  let a := -756 * x ^ 2 - 894 * x - 265
  let b := 756 * x ^ 2 + 870 * x + 251
  let c := -378 * x ^ 2 - 393 * x - 100
  let d := 378 * x ^ 2 + 489 * x + 156
  apply pell_seed_any b d a c (72 * x + 42)
  · dsimp [a, b, c, d]; ring
  · have h : b + d = 1134 * x ^ 2 + 1359 * x + 407 := by dsimp [b, d]; ring
    rw [h]; exact quad_pos_between 1134 1359 407 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h : -(a + c) = 1134 * x ^ 2 + 1287 * x + 365 := by dsimp [a, c]; ring
    have hp := quad_pos_between 1134 1287 365 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · left
    have h : b - d = 378 * x ^ 2 + 381 * x + 95 := by dsimp [b, d]; ring
    have hp := quad_pos_between 378 381 95 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · apply nonsquare_between (1134 * x ^ 2 + 1323 * x + 385)
    · exact (quad_pos_between 1134 1323 385 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).le
    · have h : -(b + d) * (a + c) - (1134 * x ^ 2 + 1323 * x + 385) ^ 2 = 972 * x ^ 2 + 1134 * x + 330 := by
        dsimp [a, b, c, d]; ring
      have hp := quad_pos_between 972 1134 330 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have h : (1134 * x ^ 2 + 1323 * x + 385 + 1) ^ 2 - -(b + d) * (a + c) = (36 * x + 21) ^ 2 := by
        dsimp [a, b, c, d]; ring
      have hsq : 0 < (36 * x + 21) ^ 2 := sq_pos_of_ne_zero (by omega)
      linarith

/-! ### Part 2: Linear classes `k % 18 ∈ {1, 7, 8, 10, 11, 17}` -/

private lemma nat_isSquare_right_of_coprime_mul {a b : ℕ} (hcop : Nat.Coprime a b)
    (hb : 0 < b) (hsq : IsSquare (a * b)) : IsSquare b := by
  rcases hsq with ⟨s, hs⟩
  let g := Nat.gcd b s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s hb
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_left b s
  obtain ⟨s', hs'⟩ := Nat.gcd_dvd_right b s
  have hcop_bs : Nat.Coprime b' s' := by
    have h1 := Nat.coprime_div_gcd_div_gcd hg_pos (m := b) (n := s)
    rwa [show b / g = b' by rw [hb', Nat.mul_div_cancel_left _ hg_pos],
         show s / g = s' by rw [hs', Nat.mul_div_cancel_left _ hg_pos]] at h1
  have heq : a * b' = g * (s' * s') := by
    have hmul : g * (a * b') = g * (g * (s' * s')) := by
      calc g * (a * b') = a * (g * b') := by ring
        _ = a * b := by rw [← hb']
        _ = s * s := hs
        _ = (g * s') * (g * s') := by rw [hs']
        _ = g * (g * (s' * s')) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hb'_dvd_g : b' ∣ g := by
    have hd : b' ∣ g * (s' * s') := ⟨a, by rw [← heq, mul_comm]⟩
    exact (hcop_bs.mul_right hcop_bs).dvd_of_dvd_mul_right hd
  have hcop_ag : Nat.Coprime a g := hcop.coprime_dvd_right (Nat.gcd_dvd_left b s)
  have hg_dvd_b' : g ∣ b' := by
    have hd : g ∣ a * b' := ⟨s' * s', heq⟩
    exact hcop_ag.symm.dvd_of_dvd_mul_left hd
  have hgb' : g = b' := Nat.dvd_antisymm hg_dvd_b' hb'_dvd_g
  exact ⟨g, by rw [hb', ← hgb']⟩

private lemma not_isSquare_3x_sub_1 (x : ℕ) (hx : 1 ≤ x) :
    ¬ IsSquare ((9 : ℤ) * (x : ℤ) * (3 * (x : ℤ) - 1)) := by
  rintro ⟨s, hs⟩
  have h3 : (3 : ℤ) ∣ s := by
    have h3s2 : (3 : ℤ) ∣ s * s := ⟨3 * (x : ℤ) * (3 * (x : ℤ) - 1), by linarith⟩
    exact (Int.prime_three.2.2 s s h3s2).elim id id
  rcases h3 with ⟨t, rfl⟩
  have ht : (x : ℤ) * (3 * (x : ℤ) - 1) = t * t := by nlinarith
  have hnat : x * (3 * x - 1) = t.natAbs * t.natAbs := by
    have hcast : ((x * (3 * x - 1) : ℕ) : ℤ) = ((t.natAbs * t.natAbs : ℕ) : ℤ) := by
      push_cast [Int.ofNat_sub (show 1 ≤ 3 * x by omega)]
      rw [← sq, sq_abs, sq, ht]
    exact Int.ofNat.inj hcast
  have hcop : Nat.Coprime x (3 * x - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd x (3 * x - 1) ∣ x := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd x (3 * x - 1) ∣ 3 * x - 1 := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd x (3 * x - 1) ∣ 3 * x := dvd_mul_of_dvd_right hd1 3
    have hd4 : Nat.gcd x (3 * x - 1) ∣ 3 * x - (3 * x - 1) := Nat.dvd_sub hd3 hd2
    have h1 : 3 * x - (3 * x - 1) = 1 := by omega
    rw [h1] at hd4
    exact Nat.dvd_one.mp hd4
  have hsq : IsSquare (3 * x - 1) :=
    nat_isSquare_right_of_coprime_mul hcop (by omega) ⟨t.natAbs, hnat⟩
  rcases hsq with ⟨w, hw⟩
  have hmod : (w * w) % 3 = (3 * x - 1) % 3 := by rw [← hw]
  have hmul : (w * w) % 3 = ((w % 3) * (w % 3)) % 3 := Nat.mul_mod w w 3
  have hr : (3 * x - 1) % 3 = 2 := by omega
  rw [hr, hmul] at hmod
  have hw3 : w % 3 < 3 := Nat.mod_lt w (by omega)
  interval_cases (w % 3) <;> norm_num at hmod

private lemma not_isSquare_7y_sub_1 (y : ℕ) (hy : 1 ≤ y) :
    ¬ IsSquare ((y : ℤ) * (7 * (y : ℤ) - 1)) := by
  rintro ⟨t, ht⟩
  have hnat : y * (7 * y - 1) = t.natAbs * t.natAbs := by
    have hcast : ((y * (7 * y - 1) : ℕ) : ℤ) = ((t.natAbs * t.natAbs : ℕ) : ℤ) := by
      push_cast [Int.ofNat_sub (show 1 ≤ 7 * y by omega)]
      rw [← sq, sq_abs, sq, ht]
    exact Int.ofNat.inj hcast
  have hcop : Nat.Coprime y (7 * y - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd y (7 * y - 1) ∣ y := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd y (7 * y - 1) ∣ 7 * y - 1 := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd y (7 * y - 1) ∣ 7 * y := dvd_mul_of_dvd_right hd1 7
    have hd4 : Nat.gcd y (7 * y - 1) ∣ 7 * y - (7 * y - 1) := Nat.dvd_sub hd3 hd2
    have h1 : 7 * y - (7 * y - 1) = 1 := by omega
    rw [h1] at hd4
    exact Nat.dvd_one.mp hd4
  have hsq : IsSquare (7 * y - 1) :=
    nat_isSquare_right_of_coprime_mul hcop (by omega) ⟨t.natAbs, hnat⟩
  rcases hsq with ⟨w, hw⟩
  have hmod : (w * w) % 7 = (7 * y - 1) % 7 := by rw [← hw]
  have hmul : (w * w) % 7 = ((w % 7) * (w % 7)) % 7 := Nat.mul_mod w w 7
  have hr : (7 * y - 1) % 7 = 6 := by omega
  rw [hr, hmul] at hmod
  have hw7 : w % 7 < 7 := Nat.mod_lt w (by omega)
  interval_cases (w % 7) <;> norm_num at hmod

private lemma reps_18x_7 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 18 * x + 7}).Infinite := by
  by_cases h0 : x = 0
  · subst h0
    apply pell_seed 2 0 0 (-1) 7 <;> norm_num
  · by_cases hp : 1 ≤ x
    · let a := x + 2
      let b := 6 * x - 1
      let c := 8 * x - 2
      let d := -9 * x + 2
      apply pell_seed_any a c b d (18 * x + 7)
      · dsimp [a, b, c, d]; ring
      · dsimp [a, c]; omega
      · dsimp [b, d]; omega
      · left; dsimp [a, c]; omega
      · have heq : -(a + c) * (b + d) = (9 : ℤ) * (x.toNat : ℤ) * (3 * (x.toNat : ℤ) - 1) := by
          have hxnat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
          dsimp [a, b, c, d]; rw [hxnat]; ring
        rw [heq]
        exact not_isSquare_3x_sub_1 x.toNat (by omega)
    · have hn : x ≤ -1 := by omega
      let a := x + 2
      let b := 6 * x - 1
      let c := 8 * x - 2
      let d := -9 * x + 2
      apply pell_seed_any c d a b (18 * x + 7)
      · dsimp [a, b, c, d]; ring
      · dsimp [c, d]; omega
      · dsimp [a, b]; omega
      · left; dsimp [c, d]; omega
      · let y := (-x).toNat
        have hy : (y : ℤ) = -x := Int.toNat_of_nonneg (by omega)
        have heq : -(c + d) * (a + b) = (y : ℤ) * (7 * (y : ℤ) - 1) := by
          dsimp [a, b, c, d]; rw [hy]; ring
        rw [heq]
        exact not_isSquare_7y_sub_1 y (by omega)

private lemma reps_18x_1 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 18 * x + 1}).Infinite := by
  by_cases hp : -7 ≤ x
  · let a := 2 * x + 14
    let b := -2 * x - 23
    let c := -3 * x - 26
    let d := 3 * x + 30
    apply pell_seed_any a d b c (18 * x + 1)
    · dsimp [a, b, c, d]; ring
    · dsimp [a, d]; omega
    · dsimp [b, c]; omega
    · left; dsimp [a, d]; omega
    · apply nonsquare_between (5 * x + 46)
      · omega
      · dsimp [a, b, c, d]; nlinarith
      · dsimp [a, b, c, d]; nlinarith
  · by_cases hn : x ≤ -11
    · let a := 2 * x + 14
      let b := -2 * x - 23
      let c := -3 * x - 26
      let d := 3 * x + 30
      apply pell_seed_swap a d b c (18 * x + 1)
      · dsimp [a, b, c, d]; ring
      · dsimp [a, d]; omega
      · dsimp [b, c]; omega
      · right; dsimp [b, c]; omega
      · apply nonsquare_between (-5 * x - 47)
        · omega
        · dsimp [a, b, c, d]; nlinarith
        · dsimp [a, b, c, d]; nlinarith
    · have hcases : x = -10 ∨ x = -9 ∨ x = -8 := by omega
      rcases hcases with rfl | rfl | rfl
      · apply pell_seed 4 (-3) 0 (-6) (-179) <;> norm_num
      · apply pell_seed 3 1 3 (-6) (-161) <;> norm_num
      · apply pell_seed 2 1 (-3) (-5) (-143) <;> norm_num

private lemma reps_18x_8 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 18 * x + 8}).Infinite := by
  by_cases hp : 12 ≤ x
  · let a := x - 5
    let b := -x + 14
    let c := -3 * x + 29
    let d := 3 * x - 30
    apply pell_seed_any a d b c (18 * x + 8)
    · dsimp [a, b, c, d]; ring
    · dsimp [a, d]; omega
    · dsimp [b, c]; omega
    · left; dsimp [a, d]; omega
    · apply nonsquare_between (4 * x - 40)
      · omega
      · dsimp [a, b, c, d]; nlinarith
      · dsimp [a, b, c, d]; nlinarith
  · by_cases hn : x ≤ 7
    · let a := x - 5
      let b := -x + 14
      let c := -3 * x + 29
      let d := 3 * x - 30
      apply pell_seed_swap a d b c (18 * x + 8)
      · dsimp [a, b, c, d]; ring
      · dsimp [a, d]; omega
      · dsimp [b, c]; omega
      · left; dsimp [a, d]; omega
      · apply nonsquare_between (-4 * x + 38)
        · omega
        · dsimp [a, b, c, d]; nlinarith
        · dsimp [a, b, c, d]; nlinarith
    · have hcases : x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · apply pell_seed 5 5 3 (-5) 152 <;> norm_num
      · apply pell_seed 6 (-3) 2 (-3) 170 <;> norm_num
      · apply pell_seed 6 (-3) 0 (-1) 188 <;> norm_num
      · apply pell_seed 6 (-2) (-1) (-1) 206 <;> norm_num

/-! ### Part 3: Demjanenko's Pell recurrence for `k % 18 = 2` and `k % 83 ≠ 0` -/

private def demP : ℤ := -112488782561
private def demQ : ℤ := -6578430178320
private def demR : ℤ := -1923517596

private def demStep (p : ℤ × ℤ) : ℤ × ℤ :=
  (demP * p.1 + demQ * p.2, demR * p.1 + demP * p.2)

private def demSeq : ℕ → ℤ × ℤ
  | 0 => (-3041, -52)
  | n + 1 => demStep (demSeq n)

private def demV (a b : ℤ) : ℤ :=
  (27 * a - 928 * b) ^ 3 + (-9 * a - 602 * b) ^ 3 +
  (25 * a - 2937 * b) ^ 3 + (-19 * a + 2746 * b) ^ 3

private lemma demSeq_inv (n : ℕ) :
    (demSeq n).1 ^ 2 - 3420 * (demSeq n).2 ^ 2 = 1 ∧
    (demSeq n).1 % 6 = 1 ∧ (demSeq n).2 % 6 = 2 ∧
    (((demSeq n).1 < 0 ∧ (demSeq n).2 < 0) ∨ (0 < (demSeq n).1 ∧ 0 < (demSeq n).2)) := by
  induction n with
  | zero =>
    dsimp [demSeq]
    refine ⟨by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  | succ n ih =>
    rcases ih with ⟨hpell, ha6, hb6, hsgn⟩
    dsimp [demSeq, demStep]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [demP, demQ, demR]
      linear_combination (1 : ℤ) * hpell
    · dsimp [demP, demQ]
      omega
    · dsimp [demP, demR]
      omega
    · rcases hsgn with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · right
        dsimp [demP, demQ, demR]
        constructor <;> nlinarith
      · left
        dsimp [demP, demQ, demR]
        constructor <;> nlinarith

private lemma demSeq_abs_lt_succ (n : ℕ) :
    (demSeq n).1.natAbs < (demSeq (n + 1)).1.natAbs := by
  have hsgn := (demSeq_inv n).2.2.2
  have hgt : |(demSeq n).1| < |(demSeq (n + 1)).1| := by
    dsimp [demSeq, demStep, demP, demQ]
    rcases hsgn with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_neg ha, abs_of_pos (by nlinarith)]
      nlinarith
    · rw [abs_of_pos ha, abs_of_neg (by nlinarith)]
      nlinarith
  exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using hgt)

private lemma demSeq_fst_injective : Function.Injective (fun n => (demSeq n).1) := by
  have hsm : StrictMono (fun n => (demSeq n).1.natAbs) :=
    strictMono_nat_of_lt_succ demSeq_abs_lt_succ
  intro m n h
  exact hsm.injective (congrArg Int.natAbs h)

private lemma demV_mod18 (a b : ℤ) (ha : a % 6 = 1) (hb : b % 6 = 2) :
    demV a b % 18 = 2 := by
  have ha' : a = 6 * (a / 6) + 1 := by omega
  have hb' : b = 6 * (b / 6) + 2 := by omega
  set u := a / 6
  set v := b / 6
  rw [ha', hb']
  have hexp : demV (6 * u + 1) (6 * v + 2) =
      18 * (-2448079590 - 22214330489 * v - 67192501206 * v ^ 2 - 67746719724 * v ^ 3 +
            363228360 * u + 2198038956 * u * v + 3325311108 * u * v ^ 2 -
            18668796 * u ^ 2 - 56505348 * u ^ 2 * v + 332640 * u ^ 3) + 2 := by
    dsimp [demV]
    ring
  omega

private lemma dem_cube_identity (a b t : ℤ) (hpell : a ^ 2 - 3420 * b ^ 2 = 1) :
    (27 * a - 928 * b + 10 * t) ^ 3 + (-9 * a - 602 * b - 19 * t) ^ 3 +
    (25 * a - 2937 * b - 24 * t) ^ 3 + (-19 * a + 2746 * b + 27 * t) ^ 3 =
    demV a b + 1494 * t := by
  dsimp [demV]
  linear_combination 1494 * t * hpell

private lemma demSeq_eigen83 (n : ℕ) :
    ((demSeq n).1 : ZMod 83) - 10 * ((demSeq n).2 : ZMod 83) = 52 * (6 : ZMod 83) ^ n := by
  induction n with
  | zero =>
    dsimp [demSeq]
    decide
  | succ n ih =>
    have hstep : (demStep (demSeq n)).1 - 10 * (demStep (demSeq n)).2 -
        6 * ((demSeq n).1 - 10 * (demSeq n).2) =
        83 * (-1123537429 * (demSeq n).1 - 65705329550 * (demSeq n).2) := by
      dsimp [demStep, demP, demQ, demR]
      ring
    have hcast : (((demStep (demSeq n)).1 - 10 * (demStep (demSeq n)).2 -
        6 * ((demSeq n).1 - 10 * (demSeq n).2) : ℤ) : ZMod 83) = 0 := by
      rw [hstep]
      push_cast
      have h83 : (83 : ZMod 83) = 0 := rfl
      rw [h83, zero_mul]
    push_cast at hcast
    dsimp [demSeq]
    calc ((demStep (demSeq n)).1 : ZMod 83) - 10 * ((demStep (demSeq n)).2 : ZMod 83)
        = 6 * (((demSeq n).1 : ZMod 83) - 10 * ((demSeq n).2 : ZMod 83)) := sub_eq_zero.mp hcast
      _ = 6 * (52 * (6 : ZMod 83) ^ n) := by rw [ih]
      _ = 52 * (6 : ZMod 83) ^ (n + 1) := by ring

private lemma demV_zmod83 (n : ℕ) :
    ((demV (demSeq n).1 (demSeq n).2 : ℤ) : ZMod 83) = 71 * (50 : ZMod 83) ^ n := by
  set a := (demSeq n).1
  set b := (demSeq n).2
  have hpoly : demV a b + 2 * (a - 10 * b) ^ 3 =
      83 * (334 * a ^ 3 - 56733 * a ^ 2 * b + 3338673 * a * b ^ 2 - 68018819 * b ^ 3) := by
    dsimp [demV]
    ring
  have hcast : ((demV a b + 2 * (a - 10 * b) ^ 3 : ℤ) : ZMod 83) = 0 := by
    rw [hpoly]
    push_cast
    have h83 : (83 : ZMod 83) = 0 := rfl
    rw [h83, zero_mul]
  push_cast at hcast
  have hv : ((demV a b : ℤ) : ZMod 83) = -(2 * ((a : ZMod 83) - 10 * (b : ZMod 83)) ^ 3) :=
    eq_neg_of_add_eq_zero_left hcast
  rw [hv, demSeq_eigen83 n, mul_pow, ← pow_mul, mul_comm n 3, pow_mul]
  have hc1 : -(2 * (52 : ZMod 83) ^ 3) = 71 := by decide
  have hc2 : (6 : ZMod 83) ^ 3 = 50 := by decide
  rw [hc2, ← mul_assoc, ← neg_mul, hc1]

private lemma ne71_mod83 : (71 : ZMod 83) ≠ 0 := by decide
private lemma ne50_mod83 : (50 : ZMod 83) ≠ 0 := by decide

private lemma pow50_2_mod83 : (50 : ZMod 83) ^ 2 = 10 := by decide

private lemma pow50_41_mod83 : (50 : ZMod 83) ^ 41 = 82 := by
  have h2 : (50 : ZMod 83) ^ 2 = 10 := pow50_2_mod83
  have h4 : (50 : ZMod 83) ^ 4 = 17 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h2]; decide
  have h8 : (50 : ZMod 83) ^ 8 = 40 := by rw [show 8 = 4 * 2 from rfl, pow_mul, h4]; decide
  have h16 : (50 : ZMod 83) ^ 16 = 23 := by rw [show 16 = 8 * 2 from rfl, pow_mul, h8]; decide
  have h32 : (50 : ZMod 83) ^ 32 = 31 := by rw [show 32 = 16 * 2 from rfl, pow_mul, h16]; decide
  rw [show 41 = 32 + 8 + 1 from rfl, pow_add, pow_add, h32, h8, pow_one]
  decide

private lemma pow50_82_mod83 : (50 : ZMod 83) ^ 82 = 1 := by
  rw [show 82 = 41 * 2 from rfl, pow_mul, pow50_41_mod83]
  decide

private lemma orderOf_50_mod83 : orderOf (50 : ZMod 83) = 82 := by
  have h41 : (50 : ZMod 83) ^ 41 ≠ 1 := by rw [pow50_41_mod83]; decide
  have h2 : (50 : ZMod 83) ^ 2 ≠ 1 := by rw [pow50_2_mod83]; decide
  have hdvd : orderOf (50 : ZMod 83) ∣ 82 := orderOf_dvd_of_pow_eq_one pow50_82_mod83
  have hle : orderOf (50 : ZMod 83) ≤ 82 := Nat.le_of_dvd (by omega) hdvd
  have hcases : ∀ d : Fin 83, d.1 ∣ 82 → d.1 = 1 ∨ d.1 = 2 ∨ d.1 = 41 ∨ d.1 = 82 := by decide
  have hor := hcases ⟨orderOf (50 : ZMod 83), by omega⟩ hdvd
  dsimp only at hor
  have hpow : (50 : ZMod 83) ^ orderOf (50 : ZMod 83) = 1 := pow_orderOf_eq_one _
  rcases hor with h | h | h | h
  · rw [h, pow_one] at hpow
    exact absurd (by rw [sq, hpow, mul_one]) h2
  · rw [h] at hpow; exact absurd hpow h2
  · rw [h] at hpow; exact absurd hpow h41
  · exact h

private lemma pow50_surj (r : ZMod 83) (hr : r ≠ 0) :
    ∃ e : Fin 82, 71 * (50 : ZMod 83) ^ e.1 = r := by
  have : Fact (Nat.Prime 83) := ⟨by decide⟩
  let g : Fin 82 → (ZMod 83)ˣ := fun e =>
    Units.mk0 (71 * (50 : ZMod 83) ^ e.1) (mul_ne_zero ne71_mod83 (pow_ne_zero _ ne50_mod83))
  have hg_inj : Function.Injective g := by
    have step : ∀ a b : Fin 82, (50 : ZMod 83) ^ a.1 = (50 : ZMod 83) ^ b.1 → a.1 ≤ b.1 → a.1 = b.1 := by
      intro a b hpow hle
      have hdiff : (50 : ZMod 83) ^ (b.1 - a.1) = 1 := by
        have hmul : (50 : ZMod 83) ^ a.1 * (50 : ZMod 83) ^ (b.1 - a.1) = (50 : ZMod 83) ^ a.1 * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hpow]
        exact mul_left_cancel₀ (pow_ne_zero _ ne50_mod83) hmul
      have hdvd : orderOf (50 : ZMod 83) ∣ b.1 - a.1 := orderOf_dvd_of_pow_eq_one hdiff
      rw [orderOf_50_mod83] at hdvd
      have hlt : b.1 - a.1 < 82 := by omega
      have h0 : b.1 - a.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    intro a b hab
    have hval : (71 : ZMod 83) * (50 : ZMod 83) ^ a.1 = 71 * (50 : ZMod 83) ^ b.1 :=
      congrArg Units.val hab
    have hpow : (50 : ZMod 83) ^ a.1 = (50 : ZMod 83) ^ b.1 :=
      mul_left_cancel₀ ne71_mod83 hval
    rcases le_total a.1 b.1 with hle | hle
    · exact Fin.ext (step a b hpow hle)
    · exact Fin.ext (step b a hpow.symm hle).symm
  have hcard : Fintype.card (Fin 82) = Fintype.card (ZMod 83)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime (by decide)]
  have hg_surj : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩).2
  obtain ⟨e, he⟩ := hg_surj (Units.mk0 r hr)
  exact ⟨e, congrArg Units.val he⟩

private lemma reps_mod18_2_not83 (k : ℤ) (h18 : k % 18 = 2) (h83 : k % 83 ≠ 0) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
  have hk83 : (k : ZMod 83) ≠ 0 := by
    intro h0
    have hd : (83 : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k 83).mp h0
    omega
  obtain ⟨e, he⟩ := pow50_surj (k : ZMod 83) hk83
  have h50_82 : (50 : ZMod 83) ^ 82 = 1 := pow50_82_mod83
  let f : ℕ → (Fin 4 → ℤ) := fun j =>
    let ab := demSeq (e.1 + 82 * j)
    let t := (k - demV ab.1 ab.2) / 1494
    ![27 * ab.1 - 928 * ab.2 + 10 * t,
      -9 * ab.1 - 602 * ab.2 - 19 * t,
      25 * ab.1 - 2937 * ab.2 - 24 * t,
      -19 * ab.1 + 2746 * ab.2 + 27 * t]
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro j1 j2 h
    set a1 := (demSeq (e.1 + 82 * j1)).1
    set b1 := (demSeq (e.1 + 82 * j1)).2
    set t1 := (k - demV a1 b1) / 1494
    set a2 := (demSeq (e.1 + 82 * j2)).1
    set b2 := (demSeq (e.1 + 82 * j2)).2
    set t2 := (k - demV a2 b2) / 1494
    have h0 : 27 * a1 - 928 * b1 + 10 * t1 = 27 * a2 - 928 * b2 + 10 * t2 := congrFun h 0
    have h1 : -9 * a1 - 602 * b1 - 19 * t1 = -9 * a2 - 602 * b2 - 19 * t2 := congrFun h 1
    have h2 : 25 * a1 - 2937 * b1 - 24 * t1 = 25 * a2 - 2937 * b2 - 24 * t2 := congrFun h 2
    have hlin : -6723 * a1 = -6723 * a2 := by linarith
    have haeq : a1 = a2 := by omega
    have hidx := demSeq_fst_injective haeq
    omega
  · intro j
    set n := e.1 + 82 * j
    obtain ⟨hpell, ha6, hb6, _⟩ := demSeq_inv n
    have hv18 : demV (demSeq n).1 (demSeq n).2 % 18 = 2 := demV_mod18 _ _ ha6 hb6
    have hv83_cast : ((demV (demSeq n).1 (demSeq n).2 : ℤ) : ZMod 83) = (k : ZMod 83) := by
      rw [demV_zmod83 n, show n = e.1 + 82 * j from rfl, pow_add, pow_mul, h50_82, one_pow, mul_one, he]
    have hd18 : (18 : ℤ) ∣ k - demV (demSeq n).1 (demSeq n).2 := by omega
    have hd83 : (83 : ℤ) ∣ k - demV (demSeq n).1 (demSeq n).2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (k - demV (demSeq n).1 (demSeq n).2) 83).mp
      push_cast
      rw [hv83_cast, sub_self]
    have hd1494 : (1494 : ℤ) ∣ k - demV (demSeq n).1 (demSeq n).2 := by
      rcases hd18 with ⟨q1, hq1⟩
      rcases hd83 with ⟨q2, hq2⟩
      refine ⟨5 * q1 - 23 * q2, ?_⟩
      linarith
    have ht_mul : 1494 * ((k - demV (demSeq n).1 (demSeq n).2) / 1494) =
        k - demV (demSeq n).1 (demSeq n).2 := Int.mul_ediv_cancel' hd1494
    change ∑ i : Fin 4, (f j i) ^ 3 = k
    rw [Fin.sum_univ_four]
    change (27 * (demSeq n).1 - 928 * (demSeq n).2 + 10 * ((k - demV (demSeq n).1 (demSeq n).2) / 1494)) ^ 3 +
      (-9 * (demSeq n).1 - 602 * (demSeq n).2 - 19 * ((k - demV (demSeq n).1 (demSeq n).2) / 1494)) ^ 3 +
      (25 * (demSeq n).1 - 2937 * (demSeq n).2 - 24 * ((k - demV (demSeq n).1 (demSeq n).2) / 1494)) ^ 3 +
      (-19 * (demSeq n).1 + 2746 * (demSeq n).2 + 27 * ((k - demV (demSeq n).1 (demSeq n).2) / 1494)) ^ 3 = k
    rw [dem_cube_identity (demSeq n).1 (demSeq n).2 _ hpell, ht_mul]
    ring

/-! ### Part 4: Remaining subcases `k % 18 = 2` and `83 ∣ k` -/

private lemma reps_54x_2 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 54 * x + 2}).Infinite := by
  let a := 29484 * x ^ 2 + 2211 * x + 43
  let b := -29484 * x ^ 2 - 2157 * x - 41
  let c := 9828 * x ^ 2 + 485 * x + 4
  let d := -9828 * x ^ 2 - 971 * x - 22
  apply pell_seed_any a c b d (54 * x + 2)
  · dsimp [a, b, c, d]; ring
  · have h : a + c = 39312 * x ^ 2 + 2696 * x + 47 := by dsimp [a, c]; ring
    rw [h]; exact quad_pos 39312 2696 47 x (by norm_num) (by norm_num)
  · have h : -(b + d) = 39312 * x ^ 2 + 3128 * x + 63 := by dsimp [b, d]; ring
    have hp := quad_pos 39312 3128 63 x (by norm_num) (by norm_num)
    linarith
  · left
    have h : a - c = 19656 * x ^ 2 + 1726 * x + 39 := by dsimp [a, c]; ring
    have hp := quad_pos 19656 1726 39 x (by norm_num) (by norm_num)
    linarith
  · apply nonsquare_between (39312 * x ^ 2 + 2912 * x + 54)
    · exact (quad_pos 39312 2912 54 x (by norm_num) (by norm_num)).le
    · have h : -(a + c) * (b + d) - (39312 * x ^ 2 + 2912 * x + 54) ^ 2 = 31968 * x ^ 2 + 2368 * x + 45 := by
        dsimp [a, b, c, d]; ring
      have hp := quad_pos 31968 2368 45 x (by norm_num) (by norm_num)
      linarith
    · have h : (39312 * x ^ 2 + 2912 * x + 54 + 1) ^ 2 - -(a + c) * (b + d) = (216 * x + 8) ^ 2 := by
        dsimp [a, b, c, d]; ring
      have hsq : 0 < (216 * x + 8) ^ 2 := sq_pos_of_ne_zero (by omega)
      linarith

private lemma reps_54x_20_div83 (x : ℤ) (h83 : (54 * x + 20) % 83 = 0) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 54 * x + 20}).Infinite := by
  have hx2 : x ≠ 2 := by intro h; subst h; norm_num at h83
  have hx3 : x ≠ 3 := by intro h; subst h; norm_num at h83
  have hx4 : x ≠ 4 := by intro h; subst h; norm_num at h83
  have hx5 : x ≠ 5 := by intro h; subst h; norm_num at h83
  by_cases hp : 6 ≤ x
  · let a := x + 2
    let b := -x + 7
    let c := 3 * x - 11
    let d := -3 * x + 10
    apply pell_seed_any a c b d (54 * x + 20)
    · dsimp [a, b, c, d]; ring
    · dsimp [a, c]; omega
    · dsimp [b, d]; omega
    · left; dsimp [a, c]; omega
    · apply nonsquare_between (4 * x - 14)
      · omega
      · dsimp [a, b, c, d]; nlinarith
      · dsimp [a, b, c, d]; nlinarith
  · have hn : x ≤ 1 := by omega
    let a := x + 2
    let b := -x + 7
    let c := 3 * x - 11
    let d := -3 * x + 10
    apply pell_seed_swap a c b d (54 * x + 20)
    · dsimp [a, b, c, d]; ring
    · dsimp [a, c]; omega
    · dsimp [b, d]; omega
    · left; dsimp [a, c]; omega
    · apply nonsquare_between (-4 * x + 12)
      · omega
      · dsimp [a, b, c, d]; nlinarith
      · dsimp [a, b, c, d]; nlinarith

private lemma reps_216x_92 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 216 * x + 92}).Infinite := by
  let a := -14742 * x ^ 2 - 12531 * x - 2666
  let b := 14742 * x ^ 2 + 12585 * x + 2689
  let c := -4914 * x ^ 2 - 4429 * x - 994
  let d := 4914 * x ^ 2 + 3943 * x + 787
  apply pell_seed_any b d a c (216 * x + 92)
  · dsimp [a, b, c, d]; ring
  · have h : b + d = 19656 * x ^ 2 + 16528 * x + 3476 := by dsimp [b, d]; ring
    rw [h]; exact quad_pos 19656 16528 3476 x (by norm_num) (by norm_num)
  · have h : -(a + c) = 19656 * x ^ 2 + 16960 * x + 3660 := by dsimp [a, c]; ring
    have hp := quad_pos 19656 16960 3660 x (by norm_num) (by norm_num)
    linarith
  · left
    have h : b - d = 9828 * x ^ 2 + 8642 * x + 1902 := by dsimp [b, d]; ring
    have hp := quad_pos 9828 8642 1902 x (by norm_num) (by norm_num)
    linarith
  · apply nonsquare_between (19656 * x ^ 2 + 16744 * x + 3566)
    · exact (quad_pos 19656 16744 3566 x (by norm_num) (by norm_num)).le
    · have h : -(b + d) * (a + c) - (19656 * x ^ 2 + 16744 * x + 3566) ^ 2 =
          31968 * x ^ 2 + 27232 * x + 5804 := by dsimp [a, b, c, d]; ring
      have hp := quad_pos 31968 27232 5804 x (by norm_num) (by norm_num)
      linarith
    · have h : (19656 * x ^ 2 + 16744 * x + 3566 + 1) ^ 2 - -(b + d) * (a + c) =
          7344 * x ^ 2 + 6256 * x + 1329 := by dsimp [a, b, c, d]; ring
      have hp := quad_pos_between 7344 6256 1329 (-1) x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith

private lemma reps_216x_m16 (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 216 * x - 16}).Infinite := by
  let a := 14742 * x ^ 2 - 2157 * x + 82
  let b := -14742 * x ^ 2 + 2211 * x - 86
  let c := 4914 * x ^ 2 - 971 * x + 44
  let d := -4914 * x ^ 2 + 485 * x - 8
  apply pell_seed_any a c b d (216 * x - 16)
  · dsimp [a, b, c, d]; ring
  · have h : a + c = 19656 * x ^ 2 + (-3128) * x + 126 := by dsimp [a, c]; ring
    rw [h]; exact quad_pos 19656 (-3128) 126 x (by norm_num) (by norm_num)
  · have h : -(b + d) = 19656 * x ^ 2 + (-2696) * x + 94 := by dsimp [b, d]; ring
    have hp := quad_pos 19656 (-2696) 94 x (by norm_num) (by norm_num)
    linarith
  · left
    have h : a - c = 9828 * x ^ 2 + (-1186) * x + 38 := by dsimp [a, c]; ring
    have hp := quad_pos 9828 (-1186) 38 x (by norm_num) (by norm_num)
    linarith
  · apply nonsquare_between (19656 * x ^ 2 + (-2912) * x + 108)
    · exact (quad_pos 19656 (-2912) 108 x (by norm_num) (by norm_num)).le
    · have h : -(a + c) * (b + d) - (19656 * x ^ 2 + (-2912) * x + 108) ^ 2 =
          31968 * x ^ 2 + (-4736) * x + 180 := by dsimp [a, b, c, d]; ring
      have hp := quad_pos 31968 (-4736) 180 x (by norm_num) (by norm_num)
      linarith
    · have h : (19656 * x ^ 2 + (-2912) * x + 108 + 1) ^ 2 - -(a + c) * (b + d) =
          7344 * x ^ 2 + (-1088) * x + 37 := by dsimp [a, b, c, d]; ring
      have hp := quad_pos_between 7344 (-1088) 37 0 x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith

private lemma reps_83_108x (x : ℤ) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = 83 * 108 * x + 83 * 46}).Infinite := by
  let a := 29484 * x ^ 2 + 25143 * x + 5371
  let b := -29484 * x ^ 2 - 25089 * x - 5348
  let c := 9828 * x ^ 2 + 8129 * x + 1682
  let d := -9828 * x ^ 2 - 8615 * x - 1889
  apply pell_seed_any a c b d (83 * 108 * x + 83 * 46)
  · dsimp [a, b, c, d]; ring
  · have h : a + c = 39312 * x ^ 2 + 33272 * x + 7053 := by dsimp [a, c]; ring
    rw [h]; exact quad_pos 39312 33272 7053 x (by norm_num) (by norm_num)
  · have h : -(b + d) = 39312 * x ^ 2 + 33704 * x + 7237 := by dsimp [b, d]; ring
    have hp := quad_pos 39312 33704 7237 x (by norm_num) (by norm_num)
    linarith
  · left
    have h : a - c = 19656 * x ^ 2 + 17014 * x + 3689 := by dsimp [a, c]; ring
    have hp := quad_pos 19656 17014 3689 x (by norm_num) (by norm_num)
    linarith
  · apply nonsquare_between (39312 * x ^ 2 + 33488 * x + 7144)
    · exact (quad_pos 39312 33488 7144 x (by norm_num) (by norm_num)).le
    · have h : -(a + c) * (b + d) - (39312 * x ^ 2 + 33488 * x + 7144) ^ 2 =
          31968 * x ^ 2 + 27232 * x + 5825 := by dsimp [a, b, c, d]; ring
      have hp := quad_pos 31968 27232 5825 x (by norm_num) (by norm_num)
      linarith
    · have h : (39312 * x ^ 2 + 33488 * x + 7144 + 1) ^ 2 - -(a + c) * (b + d) = (216 * x + 92) ^ 2 := by
        dsimp [a, b, c, d]; ring
      have hsq : 0 < (216 * x + 92) ^ 2 := sq_pos_of_ne_zero (by omega)
      linarith

private lemma reps_mod18_2 (k : ℤ) (h18 : k % 18 = 2) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}).Infinite := by
  by_cases h83 : k % 83 = 0
  · by_cases h54a : k % 54 = 2
    · have heq : k = 54 * (k / 54) + 2 := by
        have := Int.mul_ediv_add_emod k 54; linarith
      rw [heq]; exact reps_54x_2 _
    · by_cases h54b : k % 54 = 20
      · have heq : k = 54 * (k / 54) + 20 := by
          have := Int.mul_ediv_add_emod k 54; linarith
        have h83' : (54 * (k / 54) + 20) % 83 = 0 := by rwa [← heq]
        rw [heq]; exact reps_54x_20_div83 (k / 54) h83'
      · by_cases h216a : k % 216 = 92
        · have heq : k = 216 * (k / 216) + 92 := by
            have := Int.mul_ediv_add_emod k 216; linarith
          rw [heq]; exact reps_216x_92 _
        · by_cases h216b : k % 216 = 200
          · have heq : k = 216 * (k / 216 + 1) - 16 := by
              have := Int.mul_ediv_add_emod k 216; linarith
            rw [heq]; exact reps_216x_m16 _
          · have h108 : k % 108 = 38 := by
              clear h83
              omega
            set q := k / 108
            have hk_q : k = 108 * q + 38 := by
              have := Int.mul_ediv_add_emod k 108; linarith
            have hd83 : (83 : ℤ) ∣ 108 * q + 38 := by
              rw [← hk_q]; exact Int.dvd_of_emod_eq_zero h83
            have hqr : q % 83 = 35 := by
              have hd2 : (83 : ℤ) ∣ q - 35 := by
                rcases hd83 with ⟨m, hm⟩
                refine ⟨10 * m - 13 * q - 5, ?_⟩
                linarith
              rcases hd2 with ⟨m, hm⟩
              have hq_eq : q = 83 * m + 35 := by linarith
              rw [hq_eq]
              omega
            have h8964 : k = 83 * 108 * (q / 83) + 83 * 46 := by
              have hq_div : q = 83 * (q / 83) + 35 := by
                have := Int.mul_ediv_add_emod q 83; linarith
              linarith
            rw [h8964]
            exact reps_83_108x _
  · exact reps_mod18_2_not83 k h18 h83

private lemma reps_mod6_0 (k : ℤ) (h6 : k % 6 = 0) :
    ({v : Fin 4 → ℤ | ∑ i, v i ^ 3 = k}).Infinite := by
  by_cases h0 : k = 0
  · subst h0; exact reps_zero
  · by_cases h36a : k % 36 = 0
    · rw [show k = 36 * (k / 36) by omega]
      exact reps_36x (k / 36) (by omega)
    · by_cases h36b : k % 36 = 24
      · rw [show k = 36 * (k / 36) + 24 by omega]
        exact reps_36x_24 _
      · by_cases h36c : k % 36 = 12
        · have h := reps_36x_24 (-(k / 36) - 1)
          simpa only [show -(36 * (-(k / 36) - 1) + 24) = k by omega] using neg_reps h
        · by_cases h72a : k % 72 = 6
          · rw [show k = 72 * (k / 72) + 6 by omega]
            exact reps_72x_6 _
          · by_cases h72b : k % 72 = 66
            · have h := reps_72x_6 (-(k / 72) - 1)
              simpa only [show -(72 * (-(k / 72) - 1) + 6) = k by omega] using neg_reps h
            · by_cases h72c : k % 72 = 18
              · rw [show k = 72 * (k / 72) + 18 by omega]
                exact reps_72x_18 _
              · by_cases h72d : k % 72 = 54
                · have h := reps_72x_18 (-(k / 72) - 1)
                  simpa only [show -(72 * (-(k / 72) - 1) + 18) = k by omega] using neg_reps h
                · by_cases h72e : k % 72 = 42
                  · rw [show k = 72 * (k / 72) + 42 by omega]
                    exact reps_72x_42 _
                  · have h := reps_72x_42 (-(k / 72) - 1)
                    simpa only [show -(72 * (-(k / 72) - 1) + 42) = k by omega] using neg_reps h

end OMA.P_mo_478556_R1_H1

theorem OMA.solution : OMA.R_mo_478556_R1.H1 := by
  open OMA.P_mo_478556_R1_H1 in
  intro k _ h6 h9a h9b
  have hr : k % 18 = 0 ∨ k % 18 = 1 ∨ k % 18 = 2 ∨ k % 18 = 6 ∨ k % 18 = 7 ∨
      k % 18 = 8 ∨ k % 18 = 10 ∨ k % 18 = 11 ∨ k % 18 = 12 ∨ k % 18 = 16 ∨ k % 18 = 17 := by
    omega
  rcases hr with h | h | h | h | h | h | h | h | h | h | h
  · exact reps_mod6_0 k (by omega)
  · rw [show k = 18 * (k / 18) + 1 by omega]; exact reps_18x_1 _
  · exact reps_mod18_2 k h
  · exact reps_mod6_0 k (by omega)
  · rw [show k = 18 * (k / 18) + 7 by omega]; exact reps_18x_7 _
  · rw [show k = 18 * (k / 18) + 8 by omega]; exact reps_18x_8 _
  · have h' := reps_18x_8 (-(k / 18) - 1)
    simpa only [show -(18 * (-(k / 18) - 1) + 8) = k by omega] using neg_reps h'
  · have h' := reps_18x_7 (-(k / 18) - 1)
    simpa only [show -(18 * (-(k / 18) - 1) + 7) = k by omega] using neg_reps h'
  · exact reps_mod6_0 k (by omega)
  · have h' := reps_mod18_2 (-k) (by omega)
    simpa only [neg_neg] using neg_reps h'
  · have h' := reps_18x_1 (-(k / 18) - 1)
    simpa only [show -(18 * (-(k / 18) - 1) + 1) = k by omega] using neg_reps h'
