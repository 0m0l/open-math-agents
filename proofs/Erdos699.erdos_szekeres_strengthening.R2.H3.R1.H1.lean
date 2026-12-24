import OMAReductions.R_Erdos699_erdos_szekeres_strengthening_R2_H3_R1

-- Step Erdos699.erdos_szekeres_strengthening.R2.H3.R1.H1
-- Credit: @para1lel

/-!
# Central smooth-block exclusion for Erdős Problem 699 (`R2.H3.R1.H1`)

We prove that there exists `N : ℕ` such that for every prime `p ≥ 5` and every
`m > p` with `N < 2 * m`, at least one odd offset `1 ≤ a < p` yields a
non-`p`-smooth integer `2 * m - a`.

* `p = 5`: elementary modular obstructions for `5 ^ b = 3 ^ a + 2` (mod 9, 7, 8)
  and `3 ^ a = 5 ^ b + 2` (mod 81, 109).
* `p = 7`: pairwise coprimality forces `{2m - 5, 2m - 3, 2m - 1} = {3^a, 5^b, 7^c}`,
  discharged by the `p = 5` bounds, mod 8, and `(3^r - 2)(3^r + 2) = 5^b`.
* `p ≥ 11`: Erdős-Sylvester-Schur max-valuation removal yields
  `(2m - p) ^ (k - oddPi p) * 2 ^ v_2((k - 1)!) ≤ (k - 1)!`, combined with a
  pure-`ℕ` Chebyshev 1850 30-step primorial bound `primorial(m)^49 ≤ C30^(2m + 30000)`.
-/

namespace OMA.P_Erdos699_R2_H3_R1_H1

open Nat Finset

/-- Smoothness predicate matching the private `IsPSmooth` in the prerequisite module. -/
def smooth (p N : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ N → q ≤ p

/- Section 1: Small primes `p = 5` and `p = 7` -/

/-- Fast computable modular exponentiation for kernel `decide` checks. -/
def powMod (a m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n + 1 => (powMod a m n * a) % m

lemma powMod_eq (a m : ℕ) : ∀ n : ℕ, powMod a m n = a ^ n % m := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powMod, ih, pow_succ, Nat.mod_mul_mod]

lemma pow_mod_periodic (a m k : ℕ) (_hk : 0 < k) (hper : a ^ k % m = 1) (n : ℕ) :
    a ^ n % m = a ^ (n % k) % m := by
  have hdiv : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
  conv_lhs =>
    rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hper, one_pow, ← Nat.mul_mod, one_mul]

lemma eq_pow_three_mul_pow_five : ∀ n : ℕ, 0 < n → n % 2 = 1 → smooth 5 n →
    ∃ a b : ℕ, n = 3 ^ a * 5 ^ b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hpos hodd hsm
    by_cases hn1 : n = 1
    · exact ⟨0, 0, by simp [hn1]⟩
    · let q := n.minFac
      have hqp : q.Prime := Nat.minFac_prime hn1
      have hqd : q ∣ n := Nat.minFac_dvd n
      have hqle : q ≤ 5 := hsm q hqp hqd
      have hqne2 : q ≠ 2 := by
        rintro h2; rw [h2] at hqd; omega
      have hq35 : q = 3 ∨ q = 5 := by
        have h2le := hqp.two_le
        have : q = 3 ∨ q = 4 ∨ q = 5 := by omega
        rcases this with h | h | h
        · exact Or.inl h
        · rw [h] at hqp; norm_num at hqp
        · exact Or.inr h
      have hlt : n / q < n := Nat.div_lt_self hpos hqp.one_lt
      have hqpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hpos hqd) hqp.pos
      have hm : q * (n / q) = n := Nat.mul_div_cancel' hqd
      have hodd' : (n / q) % 2 = 1 := by
        by_contra h0
        have h2d : 2 ∣ n / q := by omega
        have h2n : 2 ∣ n := dvd_trans h2d (Nat.div_dvd_of_dvd hqd)
        omega
      have hsm' : smooth 5 (n / q) := fun r hr hrd => hsm r hr (dvd_trans hrd (Nat.div_dvd_of_dvd hqd))
      obtain ⟨a, b, hab⟩ := ih (n / q) hlt hqpos hodd' hsm'
      rcases hq35 with hq | hq
      · refine ⟨a + 1, b, ?_⟩; rw [← hm, hab, hq]; ring
      · refine ⟨a, b + 1, ?_⟩; rw [← hm, hab, hq]; ring

lemma eq_pow_three_five_seven : ∀ n : ℕ, 0 < n → n % 2 = 1 → smooth 7 n →
    ∃ a b c : ℕ, n = 3 ^ a * 5 ^ b * 7 ^ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hpos hodd hsm
    by_cases hn1 : n = 1
    · exact ⟨0, 0, 0, by simp [hn1]⟩
    · let q := n.minFac
      have hqp : q.Prime := Nat.minFac_prime hn1
      have hqd : q ∣ n := Nat.minFac_dvd n
      have hqle : q ≤ 7 := hsm q hqp hqd
      have hqne2 : q ≠ 2 := by
        rintro h2; rw [h2] at hqd; omega
      have hq357 : q = 3 ∨ q = 5 ∨ q = 7 := by
        have h2le := hqp.two_le
        have : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
        rcases this with h | h | h | h | h
        · exact Or.inl h
        · rw [h] at hqp; norm_num at hqp
        · exact Or.inr (Or.inl h)
        · rw [h] at hqp; norm_num at hqp
        · exact Or.inr (Or.inr h)
      have hlt : n / q < n := Nat.div_lt_self hpos hqp.one_lt
      have hqpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hpos hqd) hqp.pos
      have hm : q * (n / q) = n := Nat.mul_div_cancel' hqd
      have hodd' : (n / q) % 2 = 1 := by
        by_contra h0
        have h2d : 2 ∣ n / q := by omega
        have h2n : 2 ∣ n := dvd_trans h2d (Nat.div_dvd_of_dvd hqd)
        omega
      have hsm' : smooth 7 (n / q) := fun r hr hrd => hsm r hr (dvd_trans hrd (Nat.div_dvd_of_dvd hqd))
      obtain ⟨a, b, c, habc⟩ := ih (n / q) hlt hqpos hodd' hsm'
      rcases hq357 with hq | hq | hq
      · refine ⟨a + 1, b, c, ?_⟩; rw [← hm, habc, hq]; ring
      · refine ⟨a, b + 1, c, ?_⟩; rw [← hm, habc, hq]; ring
      · refine ⟨a, b, c + 1, ?_⟩; rw [← hm, habc, hq]; ring

lemma mod9_five_pow : ∀ r : Fin 6, powMod 5 9 r.1 = 2 → r.1 = 5 := by decide

lemma mod7_three_pow : ∀ r : Fin 6, powMod 3 7 r.1 = 1 → r.1 = 0 := by decide

lemma mod81_five_pow : ∀ r : Fin 54, powMod 5 81 r.1 = 79 → r.1 = 20 := by decide

lemma mod109_three_pow : ∀ r : Fin 27, powMod 3 109 r.1 ≠ 37 := by decide

lemma five_pow_ne_three_pow_add_two {a b : ℕ} (ha : 2 ≤ a) : 5 ^ b ≠ 3 ^ a + 2 := by
  intro heq
  have h9 : 9 ∣ 3 ^ a := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 3 ha
  have h5_mod9 : 5 ^ b % 9 = 2 := by
    rw [heq, Nat.add_mod, Nat.mod_eq_zero_of_dvd h9]
  have h5_per9 : 5 ^ b % 9 = 5 ^ (b % 6) % 9 :=
    pow_mod_periodic 5 9 6 (by norm_num) (by norm_num) b
  have hb6 : b % 6 = 5 :=
    mod9_five_pow ⟨b % 6, Nat.mod_lt b (by norm_num)⟩ (by rw [powMod_eq, ← h5_per9]; exact h5_mod9)
  have h5_per7 : 5 ^ b % 7 = 5 ^ (b % 6) % 7 :=
    pow_mod_periodic 5 7 6 (by norm_num) (by norm_num) b
  have h5_mod7 : 5 ^ b % 7 = 3 := by rw [h5_per7, hb6]; norm_num
  have h3_mod7 : 3 ^ a % 7 = 1 := by
    have h := congrArg (· % 7) heq
    rw [h5_mod7, Nat.add_mod] at h
    clear h9 h5_mod9 h5_per9 hb6 h5_per7 h5_mod7 heq
    omega
  have h3_per7 : 3 ^ a % 7 = 3 ^ (a % 6) % 7 :=
    pow_mod_periodic 3 7 6 (by norm_num) (by norm_num) a
  have ha6 : a % 6 = 0 :=
    mod7_three_pow ⟨a % 6, Nat.mod_lt a (by norm_num)⟩ (by rw [powMod_eq, ← h3_per7]; exact h3_mod7)
  have ha2 : a % 2 = 0 := by
    clear h9 h5_mod9 h5_per9 hb6 h5_per7 h5_mod7 h3_mod7 h3_per7 heq
    omega
  have hb2 : b % 2 = 1 := by
    clear h9 h5_mod9 h5_per9 ha6 h5_per7 h5_mod7 h3_mod7 h3_per7 ha2 heq
    omega
  have h3_mod8 : 3 ^ a % 8 = 1 := by
    rw [pow_mod_periodic 3 8 2 (by norm_num) (by norm_num) a, ha2]; norm_num
  have h5_mod8 : 5 ^ b % 8 = 5 := by
    rw [pow_mod_periodic 5 8 2 (by norm_num) (by norm_num) b, hb2]; norm_num
  have h8 : 5 = 3 := by
    have h := congrArg (· % 8) heq
    rw [h5_mod8, Nat.add_mod, h3_mod8] at h
    exact h
  norm_num at h8

lemma three_pow_ne_five_pow_add_two {a b : ℕ} (ha : 4 ≤ a) : 3 ^ a ≠ 5 ^ b + 2 := by
  intro heq
  have h81 : 81 ∣ 3 ^ a := by
    rw [show (81 : ℕ) = 3 ^ 4 by norm_num]; exact Nat.pow_dvd_pow 3 ha
  have h5_mod81 : 5 ^ b % 81 = 79 := by
    have := congrArg (· % 81) heq
    have h3m : 3 ^ a % 81 = 0 := Nat.mod_eq_zero_of_dvd h81
    omega
  have h5_per81 : 5 ^ b % 81 = 5 ^ (b % 54) % 81 :=
    pow_mod_periodic 5 81 54 (by norm_num) (by rw [← powMod_eq]; decide) b
  have hb54 : b % 54 = 20 :=
    mod81_five_pow ⟨b % 54, Nat.mod_lt b (by norm_num)⟩ (by rw [powMod_eq, ← h5_per81]; exact h5_mod81)
  have hb27 : b % 27 = 20 := by omega
  have h5_mod109 : 5 ^ b % 109 = 35 := by
    rw [pow_mod_periodic 5 109 27 (by norm_num) (by rw [← powMod_eq]; decide) b, hb27, ← powMod_eq]
    decide
  have h3_mod109 : 3 ^ a % 109 = 37 := by
    have := congrArg (· % 109) heq
    omega
  have h3_per109 : 3 ^ a % 109 = 3 ^ (a % 27) % 109 :=
    pow_mod_periodic 3 109 27 (by norm_num) (by rw [← powMod_eq]; decide) a
  exact mod109_three_pow ⟨a % 27, Nat.mod_lt a (by norm_num)⟩ (by rw [powMod_eq, ← h3_per109]; exact h3_mod109)

lemma three_pow_ne_five_pow_add_four_of_even {a b : ℕ} (ha : 4 ≤ a) (heven : a % 2 = 0) :
    3 ^ a ≠ 5 ^ b + 4 := by
  intro heq
  let r := a / 2
  have ha_eq : a = 2 * r := by omega
  have hr2 : 2 ≤ r := by omega
  have h3r : 9 ≤ 3 ^ r := calc
    9 = 3 ^ 2 := by norm_num
    _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hr2
  have hfac : (3 ^ r - 2) * (3 ^ r + 2) = 5 ^ b := by
    have hsq : (3 ^ r) ^ 2 = 5 ^ b + 4 := by
      rw [← pow_mul, mul_comm, ← ha_eq]; exact heq
    zify [show 2 ≤ 3 ^ r by omega] at hsq ⊢
    nlinarith
  have hdvd1 : (3 ^ r - 2) ∣ 5 ^ b := ⟨3 ^ r + 2, hfac.symm⟩
  have hdvd2 : (3 ^ r + 2) ∣ 5 ^ b := ⟨3 ^ r - 2, by rw [mul_comm]; exact hfac.symm⟩
  have hnd5 : ¬ 5 ∣ (3 ^ r - 2) := by
    intro h5
    have hnd5' : ¬ 5 ∣ (3 ^ r + 2) := by
      intro h5'
      have : 5 ∣ (3 ^ r + 2) - (3 ^ r - 2) := Nat.dvd_sub h5' h5
      have h4 : (3 ^ r + 2) - (3 ^ r - 2) = 4 := by omega
      rw [h4] at this; norm_num at this
    have hcop : Nat.Coprime (3 ^ r + 2) (5 ^ b) :=
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mpr hnd5').symm.pow_right b
    have hle1 : 3 ^ r + 2 = 1 := Nat.eq_one_of_dvd_one (by
      rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl _) hdvd2)
    omega
  have hcop1 : Nat.Coprime (3 ^ r - 2) (5 ^ b) :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mpr hnd5).symm.pow_right b
  have h1 : 3 ^ r - 2 = 1 := Nat.eq_one_of_dvd_one (by
    rw [← hcop1.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl _) hdvd1)
  omega

lemma case_p_eq_five {m : ℕ} (hm : 30 < 2 * m) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 5 ∧ a % 2 = 1 ∧ ¬ smooth 5 (2 * m - a) := by
  by_contra hall
  push Not at hall
  have hs1 : smooth 5 (2 * m - 1) := hall 1 (by omega) (by omega) (by omega)
  have hs3 : smooth 5 (2 * m - 3) := hall 3 (by omega) (by omega) (by omega)
  obtain ⟨a1, b1, h1⟩ := eq_pow_three_mul_pow_five (2 * m - 3) (by omega) (by omega) hs3
  obtain ⟨a2, b2, h2⟩ := eq_pow_three_mul_pow_five (2 * m - 1) (by omega) (by omega) hs1
  have hnot3 : ¬ (1 ≤ a1 ∧ 1 ≤ a2) := by
    rintro ⟨ha1, ha2⟩
    have d1 : 3 ∣ 2 * m - 3 := by rw [h1]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    have d2 : 3 ∣ 2 * m - 1 := by rw [h2]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    have dsub : 3 ∣ (2 * m - 1) - (2 * m - 3) := Nat.dvd_sub d2 d1
    have h2eq : (2 * m - 1) - (2 * m - 3) = 2 := by omega
    rw [h2eq] at dsub; norm_num at dsub
  have hnot5 : ¬ (1 ≤ b1 ∧ 1 ≤ b2) := by
    rintro ⟨hb1, hb2⟩
    have d1 : 5 ∣ 2 * m - 3 := by rw [h1]; exact dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
    have d2 : 5 ∣ 2 * m - 1 := by rw [h2]; exact dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
    have dsub : 5 ∣ (2 * m - 1) - (2 * m - 3) := Nat.dvd_sub d2 d1
    have h2eq : (2 * m - 1) - (2 * m - 3) = 2 := by omega
    rw [h2eq] at dsub; norm_num at dsub
  have hne1_1 : 1 < 3 ^ a1 * 5 ^ b1 := by omega
  have hne1_2 : 1 < 3 ^ a2 * 5 ^ b2 := by omega
  by_cases ha1 : a1 = 0
  · have hb1 : 1 ≤ b1 := by
      by_contra h0; have : b1 = 0 := by omega
      rw [ha1, this] at hne1_1; norm_num at hne1_1
    have hb2 : b2 = 0 := by omega
    rw [ha1, pow_zero, one_mul] at h1
    rw [hb2, pow_zero, mul_one] at h2
    have heq : 3 ^ a2 = 5 ^ b1 + 2 := by omega
    have ha2_lt : a2 < 4 := by
      by_contra hge
      exact three_pow_ne_five_pow_add_two (by omega) heq
    have hle : 3 ^ a2 ≤ 27 := calc
      3 ^ a2 ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 27 := by norm_num
    omega
  · have ha2 : a2 = 0 := by omega
    have hb2 : 1 ≤ b2 := by
      by_contra h0; have : b2 = 0 := by omega
      rw [ha2, this] at hne1_2; norm_num at hne1_2
    have hb1 : b1 = 0 := by omega
    rw [hb1, pow_zero, mul_one] at h1
    rw [ha2, pow_zero, one_mul] at h2
    have heq : 5 ^ b2 = 3 ^ a1 + 2 := by omega
    have ha1_lt : a1 < 2 := by
      by_contra hge
      exact five_pow_ne_three_pow_add_two (by omega) heq
    have hle : 3 ^ a1 ≤ 3 := calc
      3 ^ a1 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 3 := by norm_num
    omega

lemma no_common_357 (q x y : ℕ) (hq : q = 3 ∨ q = 5 ∨ q = 7) (hdiff : y - x = 2 ∨ y - x = 4)
    (hdx : q ∣ x) (hdy : q ∣ y) : False := by
  have hd : q ∣ y - x := Nat.dvd_sub hdy hdx
  rcases hdiff with h | h <;> rw [h] at hd <;> rcases hq with rfl | rfl | rfl <;> norm_num at hd

lemma case_p_eq_seven {m : ℕ} (hm : 30 < 2 * m) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 7 ∧ a % 2 = 1 ∧ ¬ smooth 7 (2 * m - a) := by
  by_contra hall
  push Not at hall
  have hs1 : smooth 7 (2 * m - 1) := hall 1 (by omega) (by omega) (by omega)
  have hs3 : smooth 7 (2 * m - 3) := hall 3 (by omega) (by omega) (by omega)
  have hs5 : smooth 7 (2 * m - 5) := hall 5 (by omega) (by omega) (by omega)
  obtain ⟨a1, b1, c1, h1⟩ := eq_pow_three_five_seven (2 * m - 5) (by omega) (by omega) hs5
  obtain ⟨a2, b2, c2, h2⟩ := eq_pow_three_five_seven (2 * m - 3) (by omega) (by omega) hs3
  obtain ⟨a3, b3, c3, h3⟩ := eq_pow_three_five_seven (2 * m - 1) (by omega) (by omega) hs1
  have h3_12 : ¬ (1 ≤ a1 ∧ 1 ≤ a2) := fun ⟨p1, p2⟩ =>
    no_common_357 3 (2 * m - 5) (2 * m - 3) (Or.inl rfl) (Or.inl (by omega))
      (by rw [h1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) _)
      (by rw [h2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) _)
  have h3_23 : ¬ (1 ≤ a2 ∧ 1 ≤ a3) := fun ⟨p1, p2⟩ =>
    no_common_357 3 (2 * m - 3) (2 * m - 1) (Or.inl rfl) (Or.inl (by omega))
      (by rw [h2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) _)
      (by rw [h3]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) _)
  have h3_13 : ¬ (1 ≤ a1 ∧ 1 ≤ a3) := fun ⟨p1, p2⟩ =>
    no_common_357 3 (2 * m - 5) (2 * m - 1) (Or.inl rfl) (Or.inr (by omega))
      (by rw [h1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) _)
      (by rw [h3]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) _)
  have h5_12 : ¬ (1 ≤ b1 ∧ 1 ≤ b2) := fun ⟨p1, p2⟩ =>
    no_common_357 5 (2 * m - 5) (2 * m - 3) (Or.inr (Or.inl rfl)) (Or.inl (by omega))
      (by rw [h1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _)
      (by rw [h2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _)
  have h5_23 : ¬ (1 ≤ b2 ∧ 1 ≤ b3) := fun ⟨p1, p2⟩ =>
    no_common_357 5 (2 * m - 3) (2 * m - 1) (Or.inr (Or.inl rfl)) (Or.inl (by omega))
      (by rw [h2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _)
      (by rw [h3]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _)
  have h5_13 : ¬ (1 ≤ b1 ∧ 1 ≤ b3) := fun ⟨p1, p2⟩ =>
    no_common_357 5 (2 * m - 5) (2 * m - 1) (Or.inr (Or.inl rfl)) (Or.inr (by omega))
      (by rw [h1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _)
      (by rw [h3]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _)
  have h7_12 : ¬ (1 ≤ c1 ∧ 1 ≤ c2) := fun ⟨p1, p2⟩ =>
    no_common_357 7 (2 * m - 5) (2 * m - 3) (Or.inr (Or.inr rfl)) (Or.inl (by omega))
      (by rw [h1]; exact dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _)
      (by rw [h2]; exact dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _)
  have h7_23 : ¬ (1 ≤ c2 ∧ 1 ≤ c3) := fun ⟨p1, p2⟩ =>
    no_common_357 7 (2 * m - 3) (2 * m - 1) (Or.inr (Or.inr rfl)) (Or.inl (by omega))
      (by rw [h2]; exact dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _)
      (by rw [h3]; exact dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _)
  have h7_13 : ¬ (1 ≤ c1 ∧ 1 ≤ c3) := fun ⟨p1, p2⟩ =>
    no_common_357 7 (2 * m - 5) (2 * m - 1) (Or.inr (Or.inr rfl)) (Or.inr (by omega))
      (by rw [h1]; exact dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _)
      (by rw [h3]; exact dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _)
  have hgt1 : 1 ≤ a1 + b1 + c1 := by
    by_contra h0; have : a1 = 0 ∧ b1 = 0 ∧ c1 = 0 := by omega
    rw [this.1, this.2.1, this.2.2] at h1; norm_num at h1; omega
  have hgt2 : 1 ≤ a2 + b2 + c2 := by
    by_contra h0; have : a2 = 0 ∧ b2 = 0 ∧ c2 = 0 := by omega
    rw [this.1, this.2.1, this.2.2] at h2; norm_num at h2; omega
  have hgt3 : 1 ≤ a3 + b3 + c3 := by
    by_contra h0; have : a3 = 0 ∧ b3 = 0 ∧ c3 = 0 := by omega
    rw [this.1, this.2.1, this.2.2] at h3; norm_num at h3; omega
  have hkill_5_3 : ∀ a b : ℕ, 5 ^ b = 3 ^ a + 2 → 25 < 3 ^ a → False := by
    intro a b heq hbig
    have ha : 2 ≤ a := by
      by_contra hlt
      have : 3 ^ a ≤ 3 := calc
        3 ^ a ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 3 := by norm_num
      omega
    exact five_pow_ne_three_pow_add_two ha heq
  have hkill_3_5 : ∀ a b : ℕ, 3 ^ a = 5 ^ b + 2 → 27 < 3 ^ a → False := by
    intro a b heq hbig
    have ha : 4 ≤ a := by
      by_contra hlt
      have : 3 ^ a ≤ 27 := calc
        3 ^ a ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 27 := by norm_num
      omega
    exact three_pow_ne_five_pow_add_two ha heq
  have hmod8_3 : ∀ a : ℕ, 3 ^ a % 8 = 1 ∨ 3 ^ a % 8 = 3 := by
    intro a; rw [pow_mod_periodic 3 8 2 (by norm_num) (by norm_num) a]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> norm_num
  have hmod8_5 : ∀ b : ℕ, 5 ^ b % 8 = 1 ∨ 5 ^ b % 8 = 5 := by
    intro b; rw [pow_mod_periodic 5 8 2 (by norm_num) (by norm_num) b]
    rcases Nat.mod_two_eq_zero_or_one b with h | h <;> rw [h] <;> norm_num
  have hmod8_7 : ∀ c : ℕ, 7 ^ c % 8 = 1 ∨ 7 ^ c % 8 = 7 := by
    intro c; rw [pow_mod_periodic 7 8 2 (by norm_num) (by norm_num) c]
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [h] <;> norm_num
  by_cases ha1 : 1 ≤ a1
  · have ha2 : a2 = 0 := by omega
    have ha3 : a3 = 0 := by omega
    by_cases hb2 : 1 ≤ b2
    · have hb1 : b1 = 0 := by omega
      have hb3 : b3 = 0 := by omega
      have hc3 : 1 ≤ c3 := by omega
      have hc1 : c1 = 0 := by omega
      have hc2 : c2 = 0 := by omega
      have p1 : 2 * m - 5 = 3 ^ a1 := by simpa [hb1, hc1] using h1
      have p2 : 2 * m - 3 = 5 ^ b2 := by simpa [ha2, hc2] using h2
      exact hkill_5_3 a1 b2 (by omega) (by omega)
    · have hb2' : b2 = 0 := by omega
      have hc2 : 1 ≤ c2 := by omega
      have hc1 : c1 = 0 := by omega
      have hc3 : c3 = 0 := by omega
      have hb3 : 1 ≤ b3 := by omega
      have hb1 : b1 = 0 := by omega
      have p1 : 2 * m - 5 = 3 ^ a1 := by simpa [hb1, hc1] using h1
      have p2 : 2 * m - 3 = 7 ^ c2 := by simpa [ha2, hb2'] using h2
      have h3m := hmod8_3 a1
      have h7m := hmod8_7 c2
      have heq : 7 ^ c2 = 3 ^ a1 + 2 := by omega
      have := congrArg (· % 8) heq
      omega
  · have ha1' : a1 = 0 := by omega
    by_cases ha2 : 1 ≤ a2
    · have ha3 : a3 = 0 := by omega
      by_cases hb1 : 1 ≤ b1
      · have hb2 : b2 = 0 := by omega
        have hb3 : b3 = 0 := by omega
        have hc3 : 1 ≤ c3 := by omega
        have hc1 : c1 = 0 := by omega
        have hc2 : c2 = 0 := by omega
        have p1 : 2 * m - 5 = 5 ^ b1 := by simpa [ha1', hc1] using h1
        have p2 : 2 * m - 3 = 3 ^ a2 := by simpa [hb2, hc2] using h2
        exact hkill_3_5 a2 b1 (by omega) (by omega)
      · have hb1' : b1 = 0 := by omega
        have hc1 : 1 ≤ c1 := by omega
        have hc2 : c2 = 0 := by omega
        have hc3 : c3 = 0 := by omega
        have hb3 : 1 ≤ b3 := by omega
        have hb2 : b2 = 0 := by omega
        have p2 : 2 * m - 3 = 3 ^ a2 := by simpa [hb2, hc2] using h2
        have p3 : 2 * m - 1 = 5 ^ b3 := by simpa [ha3, hc3] using h3
        exact hkill_5_3 a2 b3 (by omega) (by omega)
    · have ha2' : a2 = 0 := by omega
      have ha3 : 1 ≤ a3 := by omega
      by_cases hb1 : 1 ≤ b1
      · have hb2 : b2 = 0 := by omega
        have hb3 : b3 = 0 := by omega
        have hc2 : 1 ≤ c2 := by omega
        have hc1 : c1 = 0 := by omega
        have hc3 : c3 = 0 := by omega
        have p1 : 2 * m - 5 = 5 ^ b1 := by simpa [ha1', hc1] using h1
        have p2 : 2 * m - 3 = 7 ^ c2 := by simpa [ha2', hb2] using h2
        have p3 : 2 * m - 1 = 3 ^ a3 := by simpa [hb3, hc3] using h3
        have h5m := hmod8_5 b1
        have h7m := hmod8_7 c2
        have h3m := hmod8_3 a3
        have heq1 : 7 ^ c2 = 5 ^ b1 + 2 := by omega
        have heq2 : 3 ^ a3 = 5 ^ b1 + 4 := by omega
        have hm1 := congrArg (· % 8) heq1
        have hm2 := congrArg (· % 8) heq2
        have h3_1 : 3 ^ a3 % 8 = 1 := by omega
        have ha3_even : a3 % 2 = 0 := by
          have hp := pow_mod_periodic 3 8 2 (by norm_num) (by norm_num) a3
          rcases Nat.mod_two_eq_zero_or_one a3 with h | h
          · exact h
          · rw [h] at hp; norm_num at hp; omega
        have ha3_ge4 : 4 ≤ a3 := by
          by_contra hlt
          have : 3 ^ a3 ≤ 27 := calc
            3 ^ a3 ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 27 := by norm_num
          omega
        exact three_pow_ne_five_pow_add_four_of_even ha3_ge4 ha3_even heq2
      · have hb1' : b1 = 0 := by omega
        have hc1 : 1 ≤ c1 := by omega
        have hc2 : c2 = 0 := by omega
        have hc3 : c3 = 0 := by omega
        have hb2 : 1 ≤ b2 := by omega
        have hb3 : b3 = 0 := by omega
        have p2 : 2 * m - 3 = 5 ^ b2 := by simpa [ha2', hc2] using h2
        have p3 : 2 * m - 1 = 3 ^ a3 := by simpa [hb3, hc3] using h3
        exact hkill_3_5 a3 b2 (by omega) (by omega)


/- Section 2: Erdős-Sylvester-Schur valuation bound for `p ≥ 11` -/

def oddPrimes (p : ℕ) : Finset ℕ := (Finset.Icc 3 p).filter Nat.Prime

lemma padicValNat_prod_eq {ι : Type*} [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat q (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat q (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a t))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma oddPrimes_card_lt {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    (oddPrimes p).card < (p - 1) / 2 := by
  let k := (p - 1) / 2
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2k : 2 * k + 1 = p := by omega
  let oddS : Finset ℕ := (Finset.range k).image (fun j => 2 * j + 3)
  have hcardS : oddS.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hsub : oddPrimes p ⊆ oddS := by
    intro q hq
    simp only [oddPrimes, Finset.mem_filter, Finset.mem_Icc] at hq
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.2.odd_of_ne_two (by omega))
    simp only [oddS, Finset.mem_image, Finset.mem_range]
    exact ⟨(q - 3) / 2, by omega, by omega⟩
  have h9_in : 9 ∈ oddS := by
    simp only [oddS, Finset.mem_image, Finset.mem_range]
    exact ⟨3, by omega, by norm_num⟩
  have h9_not : 9 ∉ oddPrimes p := by
    simp only [oddPrimes, Finset.mem_filter]
    intro h; exact absurd h.2 (by norm_num)
  have hss : oddPrimes p ⊂ oddS := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => h9_not (heq ▸ h9_in)⟩
  simpa [hcardS] using Finset.card_lt_card hss

lemma prod_erase_dist_eq_factorial_mul (k : ℕ) (jq : Fin k) :
    ∏ j ∈ Finset.univ.erase jq, Nat.dist j.1 jq.1 =
      jq.1.factorial * (k - 1 - jq.1).factorial := by
  let lo : Finset (Fin k) := (Finset.univ.erase jq).filter (fun j => j.1 < jq.1)
  let hi : Finset (Fin k) := (Finset.univ.erase jq).filter (fun j => jq.1 < j.1)
  have hdisj : Disjoint lo hi := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion : lo ∪ hi = Finset.univ.erase jq := by
    ext j; simp only [lo, hi, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hne
      have : j.1 ≠ jq.1 := fun h => hne (Fin.ext h)
      omega
  rw [← hunion, Finset.prod_union hdisj]
  congr 1
  · have hbij : ∏ j ∈ lo, Nat.dist j.1 jq.1 = ∏ d ∈ Finset.Icc 1 jq.1, d := by
      refine Finset.prod_bij (fun j _ => jq.1 - j.1) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro d hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
        refine ⟨⟨jq.1 - d, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [lo, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, by omega⟩
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        rw [Nat.dist_eq_sub_of_le (le_of_lt hlt)]
    rw [hbij]
    clear hbij lo hi hdisj hunion
    induction jq.1 with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.prod_insert (by simp), ih, Nat.factorial_succ]
  · have hbij : ∏ j ∈ hi, Nat.dist j.1 jq.1 = ∏ d ∈ Finset.Icc 1 (k - 1 - jq.1), d := by
      refine Finset.prod_bij (fun j _ => j.1 - jq.1) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        have := j.2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro d hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
        have := jq.2
        refine ⟨⟨jq.1 + d, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [hi, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, by omega⟩
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hlt)]
    rw [hbij]
    clear hbij lo hi hdisj hunion
    generalize (k - 1 - jq.1) = t
    induction t with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.prod_insert (by simp), ih, Nat.factorial_succ]

lemma erdos_sylvester_bound {p m : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hpm : p < m)
    (hall : ∀ a : ℕ, 1 ≤ a → a < p → a % 2 = 1 → smooth p (2 * m - a)) :
    (2 * m - p) ^ ((p - 1) / 2 - (oddPrimes p).card) * 2 ^ padicValNat 2 (((p - 1) / 2) - 1).factorial ≤
      (((p - 1) / 2) - 1).factorial := by
  classical
  let k := (p - 1) / 2
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2k : 2 * k + 1 = p := by omega
  have hk_pos : 0 < k := by omega
  let x : Fin k → ℕ := fun j => 2 * m - (2 * j.1 + 1)
  have hx_ge : ∀ j : Fin k, 2 * m - p ≤ x j := fun j => by dsimp [x]; have := j.2; omega
  have hx_pos : ∀ j : Fin k, 0 < x j := fun j => by have := hx_ge j; omega
  have hx_odd : ∀ j : Fin k, x j % 2 = 1 := fun j => by dsimp [x]; have := j.2; omega
  have hx_smooth : ∀ j : Fin k, smooth p (x j) := fun j =>
    hall (2 * j.1 + 1) (by omega) (by have := j.2; omega) (by omega)
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  let jMax : ℕ → Fin k := fun q =>
    (Finset.exists_max_image Finset.univ (fun j : Fin k => padicValNat q (x j)) huniv_ne).choose
  have hjMax : ∀ (q : ℕ) (j : Fin k), padicValNat q (x j) ≤ padicValNat q (x (jMax q)) := fun q j =>
    (Finset.exists_max_image Finset.univ (fun j : Fin k => padicValNat q (x j)) huniv_ne).choose_spec.2
      j (Finset.mem_univ j)
  let R : Finset (Fin k) := Finset.univ \ (oddPrimes p).image jMax
  have hR_card : k - (oddPrimes p).card ≤ R.card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) ((oddPrimes p).image jMax)
    have h2 : (Finset.univ ∩ (oddPrimes p).image jMax).card ≤ ((oddPrimes p).image jMax).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : ((oddPrimes p).image jMax).card ≤ (oddPrimes p).card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h1
    dsimp only [R]; omega
  let P : ℕ := ∏ j ∈ R, x j
  have hP_pos : 0 < P := Finset.prod_pos fun j _ => hx_pos j
  have hP_ge : (2 * m - p) ^ (k - (oddPrimes p).card) ≤ P := by
    calc (2 * m - p) ^ (k - (oddPrimes p).card)
        ≤ (2 * m - p) ^ R.card := Nat.pow_le_pow_right (by omega) hR_card
      _ = ∏ _j ∈ R, (2 * m - p) := by rw [Finset.prod_const]
      _ ≤ ∏ j ∈ R, x j := Finset.prod_le_prod' fun j _ => hx_ge j
  have hfac_pos : 0 < (k - 1).factorial := Nat.factorial_pos _
  have hdvd : P * 2 ^ padicValNat 2 (k - 1).factorial ∣ (k - 1).factorial := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hP_pos.ne' (pow_ne_zero _ (by norm_num))) hfac_pos.ne']
    intro q
    by_cases hqp : q.Prime
    · have : Fact q.Prime := ⟨hqp⟩
      rw [Nat.factorization_mul hP_pos.ne' (pow_ne_zero _ (by norm_num)), Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_def P hqp, Nat.factorization_def (k - 1).factorial hqp,
        Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2), Finsupp.single_apply]
      by_cases hq2 : q = 2
      · subst hq2
        have hP_nd2 : ¬ 2 ∣ P := by
          intro h2P
          obtain ⟨j, _, hj2⟩ := ((Nat.Prime.prime (by norm_num : Nat.Prime 2)).dvd_finsetProd_iff x).mp h2P
          have := hx_odd j; omega
        have hP_v2 : padicValNat 2 P = 0 := padicValNat.eq_zero_of_not_dvd hP_nd2
        simp [hP_v2]
      · simp only [show (2 : ℕ) ≠ q from Ne.symm hq2, ↓reduceIte, add_zero]
        by_cases hqle : q ≤ p
        · have hq_in : q ∈ oddPrimes p := by
            simp only [oddPrimes, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by have := hqp.two_le; omega, hqle⟩, hqp⟩
          let jq := jMax q
          have hR_sub : R ⊆ Finset.univ.erase jq := by
            intro j hj
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ j⟩
            intro heq; subst heq
            exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨q, hq_in, rfl⟩)
          have hv_le : ∀ j ∈ R, padicValNat q (x j) ≤ padicValNat q (Nat.dist j.1 jq.1) := by
            intro j hj
            have hne : j ≠ jq := (Finset.mem_erase.mp (hR_sub hj)).1
            have hdist_ne : Nat.dist j.1 jq.1 ≠ 0 := by
              intro h0
              exact hne (Fin.ext (by unfold Nat.dist at h0; omega))
            have hmax : padicValNat q (x j) ≤ padicValNat q (x jq) := hjMax q j
            have hd1 : q ^ padicValNat q (x j) ∣ x j := pow_padicValNat_dvd
            have hd2 : q ^ padicValNat q (x j) ∣ x jq :=
              dvd_trans (Nat.pow_dvd_pow q hmax) pow_padicValNat_dvd
            have hdist_x : Nat.dist (x j) (x jq) = 2 * Nat.dist j.1 jq.1 := by
              dsimp [x]; unfold Nat.dist; have := j.2; have := jq.2; omega
            have hd_dist : q ^ padicValNat q (x j) ∣ 2 * Nat.dist j.1 jq.1 := by
              rw [← hdist_x]
              rcases le_total (x j) (x jq) with hle | hle
              · rw [Nat.dist_eq_sub_of_le hle]; exact Nat.dvd_sub hd2 hd1
              · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle]; exact Nat.dvd_sub hd1 hd2
            have hcop : Nat.Coprime (q ^ padicValNat q (x j)) 2 :=
              ((Nat.Prime.coprime_iff_not_dvd hqp).mpr (by
                intro hq2'; have := Nat.le_of_dvd (by norm_num) hq2'; have := hqp.two_le; omega)).pow_left _
            have hd_final : q ^ padicValNat q (x j) ∣ Nat.dist j.1 jq.1 := hcop.dvd_of_dvd_mul_left hd_dist
            exact (padicValNat_dvd_iff_le hdist_ne).mp hd_final
          have hP_val : padicValNat q P = ∑ j ∈ R, padicValNat q (x j) :=
            padicValNat_prod_eq R x fun j _ => (hx_pos j).ne'
          have hprod_ne : ∀ j ∈ Finset.univ.erase jq, Nat.dist j.1 jq.1 ≠ 0 := by
            intro j hj h0
            exact (Finset.mem_erase.mp hj).1 (Fin.ext (by unfold Nat.dist at h0; omega))
          calc padicValNat q P
              = ∑ j ∈ R, padicValNat q (x j) := hP_val
            _ ≤ ∑ j ∈ R, padicValNat q (Nat.dist j.1 jq.1) := Finset.sum_le_sum hv_le
            _ ≤ ∑ j ∈ Finset.univ.erase jq, padicValNat q (Nat.dist j.1 jq.1) :=
                Finset.sum_le_sum_of_subset hR_sub
            _ = padicValNat q (∏ j ∈ Finset.univ.erase jq, Nat.dist j.1 jq.1) :=
                (padicValNat_prod_eq _ _ hprod_ne).symm
            _ = padicValNat q (jq.1.factorial * (k - 1 - jq.1).factorial) := by
                rw [prod_erase_dist_eq_factorial_mul k jq]
            _ ≤ padicValNat q (k - 1).factorial := by
                rw [← Nat.factorization_def _ hqp, ← Nat.factorization_def _ hqp]
                exact (Nat.factorization_le_iff_dvd
                  (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
                  hfac_pos.ne').mpr (Nat.factorial_mul_factorial_dvd_factorial (by have := jq.2; omega)) q
        · have hnd : ¬ q ∣ P := by
            intro hqP
            obtain ⟨j, _, hjq⟩ := (hqp.prime.dvd_finsetProd_iff x).mp hqP
            exact hqle (hx_smooth j q hqp hjq)
          rw [padicValNat.eq_zero_of_not_dvd hnd]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hqp]; exact Nat.zero_le _
  exact le_trans (Nat.mul_le_mul_right _ hP_ge) (Nat.le_of_dvd hfac_pos hdvd)


/- Section 3: Pure-`ℕ` Chebyshev 1850 bound and factorial/2-adic estimates -/

lemma factorial_mul_exp_le (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) * Real.exp n ≤ Real.exp 1 * (n : ℝ) * (n : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : Real.exp 1 * ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) ≤ 1 := by
      have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ Real.exp (-(1 : ℝ) / ((m : ℝ) + 1)) := by
        have := Real.add_one_le_exp (-(1 : ℝ) / ((m : ℝ) + 1))
        have heq : -(1 : ℝ) / ((m : ℝ) + 1) + 1 = (m : ℝ) / ((m : ℝ) + 1) := by field_simp; ring
        linarith
      have h2 : ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) ≤ Real.exp (-1) := by
        calc ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1)
            ≤ (Real.exp (-(1 : ℝ) / ((m : ℝ) + 1))) ^ (m + 1) :=
              pow_le_pow_left₀ (by positivity) h1 (m + 1)
          _ = Real.exp (((m + 1 : ℕ) : ℝ) * (-(1 : ℝ) / ((m : ℝ) + 1))) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp (-1) := by congr 1; push_cast; field_simp
      calc Real.exp 1 * ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1)
          ≤ Real.exp 1 * Real.exp (-1) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hpow : ((m : ℝ) + 1) ^ (m + 1) * ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) = (m : ℝ) ^ (m + 1) := by
      rw [← mul_pow, mul_div_cancel₀ _ hm1_pos.ne']
    calc (((m + 1).factorial : ℕ) : ℝ) * Real.exp ((m + 1 : ℕ) : ℝ)
        = ((m : ℝ) + 1) * Real.exp 1 * ((m.factorial : ℝ) * Real.exp m) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.exp_add]; ring
      _ ≤ ((m : ℝ) + 1) * Real.exp 1 * (Real.exp 1 * (m : ℝ) * (m : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (Real.exp 1 * ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (m + 1)) *
            (Real.exp 1 * ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1)) := by
            have hmp : (m : ℝ) * (m : ℝ) ^ m = (m : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
            calc ((m : ℝ) + 1) * Real.exp 1 * (Real.exp 1 * (m : ℝ) * (m : ℝ) ^ m)
                = ((m : ℝ) + 1) * Real.exp 1 * Real.exp 1 * ((m : ℝ) * (m : ℝ) ^ m) := by ring
              _ = ((m : ℝ) + 1) * Real.exp 1 * Real.exp 1 * ((m : ℝ) ^ (m + 1)) := by rw [hmp]
              _ = ((m : ℝ) + 1) * Real.exp 1 * Real.exp 1 *
                    (((m : ℝ) + 1) ^ (m + 1) * ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1)) := by rw [hpow]
              _ = _ := by ring
      _ ≤ (Real.exp 1 * ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (m + 1)) * 1 :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
            push_cast; ring

lemma padicValNat_two_factorial_rec (n : ℕ) :
    padicValNat 2 n.factorial = n / 2 + padicValNat 2 (n / 2).factorial := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  let b := n + 2
  have hb1 : Nat.log 2 n < b := lt_of_le_of_lt (Nat.log_le_self 2 n) (by omega)
  have hb2 : Nat.log 2 (n / 2) < b - 1 :=
    lt_of_le_of_lt (le_trans (Nat.log_le_self 2 (n / 2)) (Nat.div_le_self n 2)) (by omega)
  rw [padicValNat_factorial hb1, padicValNat_factorial hb2]
  have hsplit : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_one]
  congr 1
  refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
  · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Ico] at hi1 hi2; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j + 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    rw [Nat.div_div_eq_div_mul, ← pow_succ', show (i - 1).succ = i by omega]

lemma le_v2_factorial_add_log : ∀ n : ℕ, n ≤ padicValNat 2 n.factorial + Nat.log 2 n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n < 2
    · interval_cases n <;> simp
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
      have hih := ih (n / 2) hlt
      have hrec := padicValNat_two_factorial_rec n
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by norm_num) (by omega)
      omega

lemma two_pow_le_four_mul_v2_factorial {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k ≤ 4 * k * 2 ^ padicValNat 2 (k - 1).factorial := by
  have h1 := le_v2_factorial_add_log (k - 1)
  have hlog : 2 ^ Nat.log 2 (k - 1) ≤ k := by
    by_cases hk1 : k = 1
    · subst hk1; simp
    · exact le_trans (Nat.pow_log_le_self 2 (by omega)) (by omega)
  calc 2 ^ k
      ≤ 2 ^ (padicValNat 2 (k - 1).factorial + Nat.log 2 (k - 1) + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4 * 2 ^ Nat.log 2 (k - 1) * 2 ^ padicValNat 2 (k - 1).factorial := by
        rw [pow_add, pow_add]; ring
    _ ≤ 4 * k * 2 ^ padicValNat 2 (k - 1).factorial := by
        gcongr

def C30 : ℕ := 2 ^ 14 * 3 ^ 9 * 5 ^ 5

def M30 (j : ℕ) : ℕ :=
  (30 * j).factorial * j.factorial / ((15 * j).factorial * (10 * j).factorial * (6 * j).factorial)

lemma cheb30_step (t : ℕ) : t / 2 + t / 3 + t / 5 ≤ t + t / 30 := by omega

lemma cheb30_one (t : ℕ) (h1 : 1 ≤ t) (h6 : t < 6) : t / 2 + t / 3 + t / 5 + 1 ≤ t + t / 30 := by omega

lemma M30_dvd (j : ℕ) :
    (15 * j).factorial * (10 * j).factorial * (6 * j).factorial ∣ (30 * j).factorial * j.factorial := by
  have hne1 : (15 * j).factorial * (10 * j).factorial * (6 * j).factorial ≠ 0 := by positivity
  have hne2 : (30 * j).factorial * j.factorial ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd hne1 hne2]
  intro q
  by_cases hqp : q.Prime
  · have : Fact q.Prime := ⟨hqp⟩
    simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_def _ hqp]
    let b := 30 * j + 2
    have hlog_le : ∀ a : ℕ, a ≤ 30 * j → Nat.log q a < b := fun a ha =>
      lt_of_le_of_lt (le_trans (Nat.log_le_self q a) ha) (by omega)
    rw [padicValNat_factorial (hlog_le (15 * j) (by omega)),
      padicValNat_factorial (hlog_le (10 * j) (by omega)),
      padicValNat_factorial (hlog_le (6 * j) (by omega)),
      padicValNat_factorial (hlog_le (30 * j) le_rfl),
      padicValNat_factorial (hlog_le j (by omega))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h15 : 15 * j / q ^ i = (30 * j / q ^ i) / 2 := by
      rw [Nat.div_div_eq_div_mul, show 30 * j = 15 * j * 2 by ring,
        Nat.mul_div_mul_right _ _ (by norm_num : 0 < 2)]
    have h10 : 10 * j / q ^ i = (30 * j / q ^ i) / 3 := by
      rw [Nat.div_div_eq_div_mul, show 30 * j = 10 * j * 3 by ring,
        Nat.mul_div_mul_right _ _ (by norm_num : 0 < 3)]
    have h6 : 6 * j / q ^ i = (30 * j / q ^ i) / 5 := by
      rw [Nat.div_div_eq_div_mul, show 30 * j = 6 * j * 5 by ring,
        Nat.mul_div_mul_right _ _ (by norm_num : 0 < 5)]
    have h1 : j / q ^ i = (30 * j / q ^ i) / 30 := by
      rw [Nat.div_div_eq_div_mul, show 30 * j = j * 30 by ring,
        Nat.mul_div_mul_right _ _ (by norm_num : 0 < 30)]
    rw [h15, h10, h6, h1]
    exact cheb30_step (30 * j / q ^ i)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hqp]; exact Nat.zero_le _

lemma M30_pos (j : ℕ) : 0 < M30 j :=
  Nat.div_pos (Nat.le_of_dvd (by positivity) (M30_dvd j)) (by positivity)

lemma M30_prime_dvd {j q : ℕ} (hq : q.Prime) (hlo : 5 * j < q) (hhi : q ≤ 30 * j) :
    q ∣ M30 j := by
  have : Fact q.Prime := ⟨hq⟩
  have hd := M30_dvd j
  have hmul : M30 j * ((15 * j).factorial * (10 * j).factorial * (6 * j).factorial) =
      (30 * j).factorial * j.factorial := Nat.div_mul_cancel hd
  have hne_den : (15 * j).factorial * (10 * j).factorial * (6 * j).factorial ≠ 0 := by positivity
  have hval_eq := congrArg (padicValNat q) hmul
  rw [padicValNat.mul (M30_pos j).ne' hne_den,
    padicValNat.mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hval_eq
  let b := 30 * j + 2
  have hlog_le : ∀ a : ℕ, a ≤ 30 * j → Nat.log q a < b := fun a ha =>
    lt_of_le_of_lt (le_trans (Nat.log_le_self q a) ha) (by omega)
  rw [padicValNat_factorial (hlog_le (15 * j) (by omega)),
    padicValNat_factorial (hlog_le (10 * j) (by omega)),
    padicValNat_factorial (hlog_le (6 * j) (by omega)),
    padicValNat_factorial (hlog_le (30 * j) le_rfl),
    padicValNat_factorial (hlog_le j (by omega))] at hval_eq
  have hsum_le :
      (∑ i ∈ Finset.Ico 1 b, (15 * j / q ^ i + 10 * j / q ^ i + 6 * j / q ^ i)) + 1 ≤
      ∑ i ∈ Finset.Ico 1 b, (30 * j / q ^ i + j / q ^ i) := by
    have h1_in : 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ h1_in, ← Finset.add_sum_erase _ _ h1_in]
    have hterm : ∀ i : ℕ, 15 * j / q ^ i + 10 * j / q ^ i + 6 * j / q ^ i ≤ 30 * j / q ^ i + j / q ^ i := by
      intro i
      have h15 : 15 * j / q ^ i = (30 * j / q ^ i) / 2 := by
        rw [Nat.div_div_eq_div_mul, show 30 * j = 15 * j * 2 by ring, Nat.mul_div_mul_right _ _ (by norm_num)]
      have h10 : 10 * j / q ^ i = (30 * j / q ^ i) / 3 := by
        rw [Nat.div_div_eq_div_mul, show 30 * j = 10 * j * 3 by ring, Nat.mul_div_mul_right _ _ (by norm_num)]
      have h6 : 6 * j / q ^ i = (30 * j / q ^ i) / 5 := by
        rw [Nat.div_div_eq_div_mul, show 30 * j = 6 * j * 5 by ring, Nat.mul_div_mul_right _ _ (by norm_num)]
      have h1 : j / q ^ i = (30 * j / q ^ i) / 30 := by
        rw [Nat.div_div_eq_div_mul, show 30 * j = j * 30 by ring, Nat.mul_div_mul_right _ _ (by norm_num)]
      rw [h15, h10, h6, h1]; exact cheb30_step _
    have h1_strict : 15 * j / q ^ 1 + 10 * j / q ^ 1 + 6 * j / q ^ 1 + 1 ≤ 30 * j / q ^ 1 + j / q ^ 1 := by
      have h15 : 15 * j / q ^ 1 = (30 * j / q ^ 1) / 2 := by
        rw [Nat.div_div_eq_div_mul, show 30 * j = 15 * j * 2 by ring, Nat.mul_div_mul_right _ _ (by norm_num)]
      have h10 : 10 * j / q ^ 1 = (30 * j / q ^ 1) / 3 := by
        rw [Nat.div_div_eq_div_mul, show 30 * j = 10 * j * 3 by ring, Nat.mul_div_mul_right _ _ (by norm_num)]
      have h6 : 6 * j / q ^ 1 = (30 * j / q ^ 1) / 5 := by
        rw [Nat.div_div_eq_div_mul, show 30 * j = 6 * j * 5 by ring, Nat.mul_div_mul_right _ _ (by norm_num)]
      have h1 : j / q ^ 1 = (30 * j / q ^ 1) / 30 := by
        rw [Nat.div_div_eq_div_mul, show 30 * j = j * 30 by ring, Nat.mul_div_mul_right _ _ (by norm_num)]
      rw [h15, h10, h6, h1]
      apply cheb30_one
      · rw [pow_one]; exact Nat.div_pos hhi hq.pos
      · rw [pow_one]; exact Nat.div_lt_of_lt_mul (by omega)
    have hrest := Finset.sum_le_sum fun i (_ : i ∈ (Finset.Ico 1 b).erase 1) => hterm i
    omega
  simp only [Finset.sum_add_distrib] at hsum_le
  have hv1 : 1 ≤ padicValNat q (M30 j) := by omega
  have : q ^ 1 ∣ M30 j := (padicValNat_dvd_iff_le (M30_pos j).ne').mpr hv1
  simpa using this

lemma prod_range_factorial (a d : ℕ) : (a + d).factorial = a.factorial * ∏ i ∈ Finset.range d, (a + i + 1) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [show a + (n + 1) = (a + n) + 1 by omega, Nat.factorial_succ, ih, Finset.prod_range_succ]
    ring

lemma M30_step_poly (j : ℕ) :
    (30 * j + 1) * (30 * j + 7) * (30 * j + 11) * (30 * j + 13) *
      (30 * j + 17) * (30 * j + 19) * (30 * j + 23) * (30 * j + 29) ≤
    3 ^ 5 * 5 ^ 3 * ((10 * j + 2) * (10 * j + 4) * (10 * j + 6) * (10 * j + 8) * (10 * j + 10)) *
      ((6 * j + 2) * (6 * j + 3) * (6 * j + 4)) := by
  have heq :
      3 ^ 5 * 5 ^ 3 * ((10 * j + 2) * (10 * j + 4) * (10 * j + 6) * (10 * j + 8) * (10 * j + 10)) *
        ((6 * j + 2) * (6 * j + 3) * (6 * j + 4)) =
      (30 * j + 1) * (30 * j + 7) * (30 * j + 11) * (30 * j + 13) *
        (30 * j + 17) * (30 * j + 19) * (30 * j + 23) * (30 * j + 29) +
      (328050000000 * j ^ 7 + 1268460000000 * j ^ 6 + 2041200000000 * j ^ 5 +
        1769482260000 * j ^ 4 + 890711640000 * j ^ 3 + 259669998000 * j ^ 2 +
        40449978000 * j + 2583703559) := by ring
  omega

lemma M30_prod_step_ineq (j : ℕ) :
    (j + 1) * (∏ i ∈ Finset.range 30, (30 * j + i + 1)) ≤
    C30 * (∏ i ∈ Finset.range 15, (15 * j + i + 1)) *
      (∏ i ∈ Finset.range 10, (10 * j + i + 1)) *
      (∏ i ∈ Finset.range 6, (6 * j + i + 1)) := by
  have hP30 : ∏ i ∈ Finset.range 30, (30 * j + i + 1) =
      (2 ^ 15 * ∏ i ∈ Finset.range 15, (15 * j + i + 1)) *
      (3 ^ 5 * ((10 * j + 1) * (10 * j + 3) * (10 * j + 5) * (10 * j + 7) * (10 * j + 9))) *
      (5 ^ 2 * ((6 * j + 1) * (6 * j + 5))) *
      ((30 * j + 1) * (30 * j + 7) * (30 * j + 11) * (30 * j + 13) *
        (30 * j + 17) * (30 * j + 19) * (30 * j + 23) * (30 * j + 29)) := by
    -- Split `range 30` into 15 even indices (`2*t+1`) and 15 odd indices (`2*t`)
    have heven : ∏ t ∈ Finset.range 15, (30 * j + (2 * t + 1) + 1) =
        2 ^ 15 * ∏ t ∈ Finset.range 15, (15 * j + t + 1) := by
      rw [show (2 : ℕ) ^ 15 = ∏ _t ∈ Finset.range 15, 2 by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => by ring
    have hsplit : ∏ i ∈ Finset.range 30, (30 * j + i + 1) =
        (∏ t ∈ Finset.range 15, (30 * j + 2 * t + 1)) *
        (∏ t ∈ Finset.range 15, (30 * j + (2 * t + 1) + 1)) := by
      have : ∀ n : ℕ, ∏ i ∈ Finset.range (2 * n), (30 * j + i + 1) =
          (∏ t ∈ Finset.range n, (30 * j + 2 * t + 1)) *
          (∏ t ∈ Finset.range n, (30 * j + (2 * t + 1) + 1)) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
            ih, Finset.prod_range_succ, Finset.prod_range_succ]
          ring
      exact this 15
    rw [hsplit, heven]
    have hodd : ∏ t ∈ Finset.range 15, (30 * j + 2 * t + 1) =
        (3 ^ 5 * ((10 * j + 1) * (10 * j + 3) * (10 * j + 5) * (10 * j + 7) * (10 * j + 9))) *
        (5 ^ 2 * ((6 * j + 1) * (6 * j + 5))) *
        ((30 * j + 1) * (30 * j + 7) * (30 * j + 11) * (30 * j + 13) *
          (30 * j + 17) * (30 * j + 19) * (30 * j + 23) * (30 * j + 29)) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero]
      ring
    rw [hodd]; ring
  have hP10 : ∏ i ∈ Finset.range 10, (10 * j + i + 1) =
      ((10 * j + 1) * (10 * j + 3) * (10 * j + 5) * (10 * j + 7) * (10 * j + 9)) *
      ((10 * j + 2) * (10 * j + 4) * (10 * j + 6) * (10 * j + 8) * (10 * j + 10)) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]; ring
  have hP6 : ∏ i ∈ Finset.range 6, (6 * j + i + 1) =
      (6 * (j + 1)) * ((6 * j + 1) * (6 * j + 5)) * ((6 * j + 2) * (6 * j + 3) * (6 * j + 4)) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]; ring
  set A := (j + 1) * (2 ^ 15 * ∏ i ∈ Finset.range 15, (15 * j + i + 1)) *
    (3 ^ 5 * ((10 * j + 1) * (10 * j + 3) * (10 * j + 5) * (10 * j + 7) * (10 * j + 9))) *
    (5 ^ 2 * ((6 * j + 1) * (6 * j + 5)))
  calc (j + 1) * (∏ i ∈ Finset.range 30, (30 * j + i + 1))
      = A * ((30 * j + 1) * (30 * j + 7) * (30 * j + 11) * (30 * j + 13) *
          (30 * j + 17) * (30 * j + 19) * (30 * j + 23) * (30 * j + 29)) := by
          rw [hP30]; dsimp [A]; ring
    _ ≤ A * (3 ^ 5 * 5 ^ 3 * ((10 * j + 2) * (10 * j + 4) * (10 * j + 6) * (10 * j + 8) * (10 * j + 10)) *
          ((6 * j + 2) * (6 * j + 3) * (6 * j + 4))) := Nat.mul_le_mul_left A (M30_step_poly j)
    _ = C30 * (∏ i ∈ Finset.range 15, (15 * j + i + 1)) *
          (∏ i ∈ Finset.range 10, (10 * j + i + 1)) *
          (∏ i ∈ Finset.range 6, (6 * j + i + 1)) := by
          rw [hP10, hP6]; dsimp [A, C30]; ring

lemma M30_le_C_pow : ∀ j : ℕ, M30 j ≤ C30 ^ j := by
  intro j
  induction j with
  | zero => simp [M30]
  | succ j ih =>
    have hmul_j := Nat.div_mul_cancel (M30_dvd j)
    have hmul_j1 := Nat.div_mul_cancel (M30_dvd (j + 1))
    set D := (15 * j).factorial * (10 * j).factorial * (6 * j).factorial
    set P30 := ∏ i ∈ Finset.range 30, (30 * j + i + 1)
    set P15 := ∏ i ∈ Finset.range 15, (15 * j + i + 1)
    set P10 := ∏ i ∈ Finset.range 10, (10 * j + i + 1)
    set P6 := ∏ i ∈ Finset.range 6, (6 * j + i + 1)
    have hD_pos : 0 < D :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    have hden_pos : 0 < D * (P15 * P10 * P6) := by
      have h1 : 0 < P15 := Finset.prod_pos fun _ _ => by omega
      have h2 : 0 < P10 := Finset.prod_pos fun _ _ => by omega
      have h3 : 0 < P6 := Finset.prod_pos fun _ _ => by omega
      exact Nat.mul_pos hD_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3)
    have h30 : (30 * (j + 1)).factorial = (30 * j).factorial * P30 := by
      rw [show 30 * (j + 1) = 30 * j + 30 by ring]; exact prod_range_factorial (30 * j) 30
    have h15 : (15 * (j + 1)).factorial = (15 * j).factorial * P15 := by
      rw [show 15 * (j + 1) = 15 * j + 15 by ring]; exact prod_range_factorial (15 * j) 15
    have h10 : (10 * (j + 1)).factorial = (10 * j).factorial * P10 := by
      rw [show 10 * (j + 1) = 10 * j + 10 by ring]; exact prod_range_factorial (10 * j) 10
    have h6 : (6 * (j + 1)).factorial = (6 * j).factorial * P6 := by
      rw [show 6 * (j + 1) = 6 * j + 6 by ring]; exact prod_range_factorial (6 * j) 6
    have hnum_eq : (30 * (j + 1)).factorial * (j + 1).factorial =
        ((30 * j).factorial * j.factorial) * ((j + 1) * P30) := by
      rw [h30, Nat.factorial_succ]; ring
    have hden_eq : (15 * (j + 1)).factorial * (10 * (j + 1)).factorial * (6 * (j + 1)).factorial =
        D * (P15 * P10 * P6) := by
      rw [h15, h10, h6]; dsimp only [D]; ring
    have hfinal : M30 (j + 1) * (D * (P15 * P10 * P6)) ≤ C30 ^ (j + 1) * (D * (P15 * P10 * P6)) := by
      calc M30 (j + 1) * (D * (P15 * P10 * P6))
          = (30 * (j + 1)).factorial * (j + 1).factorial := by rw [← hden_eq]; exact hmul_j1
        _ = (M30 j * D) * ((j + 1) * P30) := by rw [hnum_eq, ← hmul_j]; rfl
        _ ≤ (C30 ^ j * D) * (C30 * P15 * P10 * P6) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right D ih) (M30_prod_step_ineq j)
        _ = C30 ^ (j + 1) * (D * (P15 * P10 * P6)) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right hfinal hden_pos

def primorial (m : ℕ) : ℕ := ∏ q ∈ (Finset.Icc 2 m).filter Nat.Prime, q

lemma primorial_mono {a b : ℕ} (hab : a ≤ b) : primorial a ≤ primorial b := by
  refine Finset.prod_le_prod_of_subset_of_one_le' ?_ fun q hq _ => (Finset.mem_filter.mp hq).2.one_le
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
  exact ⟨⟨hq.1.1, le_trans hq.1.2 hab⟩, hq.2⟩

lemma primorial_30_step (j : ℕ) : primorial (30 * j) ≤ primorial (5 * j) * C30 ^ j := by
  let S1 := (Finset.Icc 2 (5 * j)).filter Nat.Prime
  let S2 := (Finset.Ioc (5 * j) (30 * j)).filter Nat.Prime
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hunion : S1 ∪ S2 = (Finset.Icc 2 (30 * j)).filter Nat.Prime := by
    ext q; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨hp.two_le, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : q ≤ 5 * j
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have hS2_dvd : ∏ q ∈ S2, q ∣ M30 j := by
    refine Finset.prod_primes_dvd (M30 j) ?_ ?_
    · intro q hq; exact (Finset.mem_filter.mp hq).2.prime
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hI := Finset.mem_Ioc.mp hq'.1
      exact M30_prime_dvd hq'.2 hI.1 hI.2
  have hS2_le : ∏ q ∈ S2, q ≤ C30 ^ j := le_trans (Nat.le_of_dvd (M30_pos j) hS2_dvd) (M30_le_C_pow j)
  calc primorial (30 * j)
      = ∏ q ∈ S1 ∪ S2, q := by rw [hunion]; rfl
    _ = (∏ q ∈ S1, q) * (∏ q ∈ S2, q) := Finset.prod_union hdisj
    _ ≤ primorial (5 * j) * C30 ^ j := Nat.mul_le_mul_left _ hS2_le

lemma primorial_base_le {m B T : ℕ} (hm : m ≤ B) (hB1 : 1 ≤ B) (hB : B ≤ 10 ^ 4)
    (hB49 : 4 * B * 49 ≤ 12 * T) : (primorial m) ^ 49 ≤ C30 ^ (2 * m + T) := by
  have hpm : primorial m ≤ B ^ B := by
    calc primorial m
        = ∏ q ∈ (Finset.Icc 2 m).filter Nat.Prime, q := rfl
      _ ≤ ∏ _q ∈ (Finset.Icc 2 m).filter Nat.Prime, B :=
          Finset.prod_le_prod' fun q hq => le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2 hm
      _ = B ^ ((Finset.Icc 2 m).filter Nat.Prime).card := Finset.prod_const _
      _ ≤ B ^ B := Nat.pow_le_pow_right hB1 (by
          calc ((Finset.Icc 2 m).filter Nat.Prime).card
              ≤ (Finset.Icc 2 m).card := Finset.card_filter_le _ _
            _ ≤ B := by rw [Nat.card_Icc]; omega)
  have hC30 : 10 ^ 12 ≤ C30 := by dsimp [C30]; norm_num
  have hC30_pos : 1 ≤ C30 := by dsimp [C30]; norm_num
  calc (primorial m) ^ 49
      ≤ (B ^ B) ^ 49 := Nat.pow_le_pow_left hpm 49
    _ ≤ ((10 ^ 4) ^ B) ^ 49 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hB B) 49
    _ = 10 ^ (4 * B * 49) := by rw [← pow_mul, ← pow_mul, mul_assoc]
    _ ≤ 10 ^ (12 * T) := Nat.pow_le_pow_right (by norm_num) hB49
    _ = (10 ^ 12) ^ T := by rw [pow_mul]
    _ ≤ C30 ^ T := Nat.pow_le_pow_left hC30 T
    _ ≤ C30 ^ (2 * m + T) := Nat.pow_le_pow_right hC30_pos (by omega)

lemma primorial_pow49_le : ∀ m : ℕ, (primorial m) ^ 49 ≤ C30 ^ (2 * m + 30000) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 1770
    · exact primorial_base_le (B := 1770) (T := 30000) hm (by norm_num) (by norm_num) (by norm_num)
    · let j := m / 30 + 1
      have hm_le : m ≤ 30 * j := by dsimp [j]; omega
      have h5j_lt : 5 * j < m := by dsimp [j]; omega
      have h59j : 59 * j ≤ 2 * m := by dsimp [j]; omega
      have hih := ih (5 * j) h5j_lt
      have hC30_pos : 1 ≤ C30 := by dsimp [C30]; norm_num
      calc (primorial m) ^ 49
          ≤ (primorial (30 * j)) ^ 49 := Nat.pow_le_pow_left (primorial_mono hm_le) 49
        _ ≤ (primorial (5 * j) * C30 ^ j) ^ 49 := Nat.pow_le_pow_left (primorial_30_step j) 49
        _ = (primorial (5 * j)) ^ 49 * C30 ^ (49 * j) := by rw [mul_pow, ← pow_mul, mul_comm j 49]
        _ ≤ C30 ^ (2 * (5 * j) + 30000) * C30 ^ (49 * j) := Nat.mul_le_mul_right _ hih
        _ = C30 ^ (59 * j + 30000) := by
            rw [← pow_add]; exact congrArg (C30 ^ ·) (by omega)
        _ ≤ C30 ^ (2 * m + 30000) := Nat.pow_le_pow_right hC30_pos (by omega)

lemma ratio_C30_exp : (16 : ℝ) * (C30 : ℝ) ^ 80 ≤ (4 * Real.exp 1) ^ 931 := by
  have h1 : (C30 : ℝ) ≤ (2513 / 1000 : ℝ) ^ 30 := by
    have hN : (1000 : ℕ) ^ 30 * C30 ≤ 2513 ^ 30 := by dsimp [C30]; norm_num
    have hR : ((1000 : ℝ) ^ 30) * (C30 : ℝ) ≤ (2513 : ℝ) ^ 30 := by exact_mod_cast hN
    rw [div_pow, le_div_iff₀ (pow_pos (by norm_num) 30)]
    linarith
  have h2 : (119 / 100 : ℝ) * (2513 / 1000 : ℝ) ^ 49 ≤ (10872 / 1000 : ℝ) ^ 19 := by
    have hN : 119 * 2513 ^ 49 ≤ 10872 ^ 19 * 100 * 1000 ^ 30 := by norm_num
    have hR : (119 : ℝ) * (2513 : ℝ) ^ 49 ≤ (10872 : ℝ) ^ 19 * 100 * (1000 : ℝ) ^ 30 := by exact_mod_cast hN
    rw [div_pow, div_pow]
    have hden1 : (0 : ℝ) < 100 * (1000 : ℝ) ^ 49 := mul_pos (by norm_num) (pow_pos (by norm_num) 49)
    have hden2 : (0 : ℝ) < (1000 : ℝ) ^ 19 := pow_pos (by norm_num) 19
    rw [← mul_div_mul_comm, div_le_div_iff₀ hden1 hden2]
    calc (119 : ℝ) * (2513 : ℝ) ^ 49 * (1000 : ℝ) ^ 19
        ≤ ((10872 : ℝ) ^ 19 * 100 * (1000 : ℝ) ^ 30) * (1000 : ℝ) ^ 19 :=
          mul_le_mul_of_nonneg_right hR hden2.le
      _ = (10872 : ℝ) ^ 19 * (100 * (1000 : ℝ) ^ 49) := by ring
  have h3 : (16 : ℝ) ≤ (119 / 100 : ℝ) ^ 49 := by
    have hN : 16 * 100 ^ 49 ≤ 119 ^ 49 := by norm_num
    have hR : (16 : ℝ) * (100 : ℝ) ^ 49 ≤ (119 : ℝ) ^ 49 := by exact_mod_cast hN
    rw [div_pow, le_div_iff₀ (pow_pos (by norm_num) 49)]
    linarith
  have he : (10872 / 1000 : ℝ) ≤ 4 * Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hC80 : (C30 : ℝ) ^ 80 ≤ (2513 / 1000 : ℝ) ^ 2401 := by
    calc (C30 : ℝ) ^ 80
        ≤ ((2513 / 1000 : ℝ) ^ 30) ^ 80 := pow_le_pow_left₀ (Nat.cast_nonneg C30) h1 80
      _ = (2513 / 1000 : ℝ) ^ 2400 := by rw [← pow_mul]
      _ ≤ (2513 / 1000 : ℝ) ^ 2401 := by
          rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by norm_num) 2400) (by norm_num)
  calc (16 : ℝ) * (C30 : ℝ) ^ 80
      ≤ (119 / 100 : ℝ) ^ 49 * (2513 / 1000 : ℝ) ^ 2401 :=
        mul_le_mul h3 hC80 (pow_nonneg (Nat.cast_nonneg C30) 80) (pow_nonneg (by norm_num) 49)
    _ = ((119 / 100 : ℝ) * (2513 / 1000 : ℝ) ^ 49) ^ 49 := by rw [mul_pow, ← pow_mul]
    _ ≤ ((10872 / 1000 : ℝ) ^ 19) ^ 49 :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 49)) h2 49
    _ = (10872 / 1000 : ℝ) ^ 931 := by rw [← pow_mul]
    _ ≤ (4 * Real.exp 1) ^ 931 := pow_le_pow_left₀ (by norm_num) he 931

lemma linear_le_two_pow_div40 (d : ℕ) (hd : 1000 ≤ d) : d + 1 ≤ 2 ^ (d / 40) := by
  have hq : ∀ q : ℕ, 25 ≤ q → 40 * (q + 1) + 1 ≤ 2 ^ q := by
    intro q hq25
    induction q, hq25 using Nat.le_induction with
    | base => norm_num
    | succ r hr ihr => rw [pow_succ]; omega
  have h1 := hq (d / 40) (by omega)
  omega

/-- Log-threshold helpers, kept as definitions to avoid evaluating large literal powers. -/
def D0Half : ℕ := 1299
def D0 : ℕ := D0Half + 1
def P0Half : ℕ := 2 ^ D0Half
def P0 : ℕ := 2 * P0Half
def E12 : ℕ := 2793
def E30 : ℕ := 1200000

lemma P0_eq_two_mul_P0Half : P0 = 2 * P0Half := rfl

lemma P0_eq_two_pow : P0 = 2 ^ D0 := by
  rw [P0, P0Half, D0, pow_succ']

lemma P0_ge_eleven : 11 ≤ P0 := by
  rw [P0_eq_two_pow]
  exact le_trans (by norm_num : 11 ≤ 2 ^ 4)
    (Nat.pow_le_pow_right (by norm_num) (by dsimp [D0, D0Half]; norm_num : 4 ≤ D0))

lemma large_p_master_bound {p m : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hpm : p < m)
    (hall : ∀ a : ℕ, 1 ≤ a → a < p → a % 2 = 1 → smooth p (2 * m - a)) :
    (4 * Real.exp 1) ^ ((p - 1) / 2) ≤
      4 * Real.exp 1 * (p : ℝ) ^ 2 * (p : ℝ) ^ (oddPrimes p).card := by
  let k := (p - 1) / 2
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hk1 : 1 ≤ k := by omega
  have hbound_nat := erdos_sylvester_bound hp hp11 hpm hall
  have hbound_p : p ^ (k - (oddPrimes p).card) * 2 ^ padicValNat 2 (k - 1).factorial ≤ (k - 1).factorial :=
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)) hbound_nat
  have hodd_le : (oddPrimes p).card ≤ k := le_of_lt (oddPrimes_card_lt hp hp11)
  have hv2 : (2 : ℝ) ^ k ≤ 4 * (k : ℝ) * (2 : ℝ) ^ padicValNat 2 (k - 1).factorial := by
    exact_mod_cast two_pow_le_four_mul_v2_factorial hk1
  have hfac_le : ((k - 1).factorial : ℝ) * Real.exp k ≤ Real.exp 1 * (k : ℝ) * (k : ℝ) ^ k := by
    calc ((k - 1).factorial : ℝ) * Real.exp k
        ≤ (k.factorial : ℝ) * Real.exp k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le (by omega : k - 1 ≤ k))
            (Real.exp_pos _).le
      _ ≤ Real.exp 1 * (k : ℝ) * (k : ℝ) ^ k := factorial_mul_exp_le k hk1
  have hbp : (p : ℝ) ^ (k - (oddPrimes p).card) * (2 : ℝ) ^ padicValNat 2 (k - 1).factorial ≤
      ((k - 1).factorial : ℝ) := by exact_mod_cast hbound_p
  have hk_le_p : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : k ≤ p)
  have h2k_le_p : 2 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ p)
  have h4e_pow : (4 * Real.exp 1) ^ k = (2 : ℝ) ^ k * ((2 : ℝ) ^ k * Real.exp k) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_one, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  have hmul : (p : ℝ) ^ (k - (oddPrimes p).card) * (4 * Real.exp 1) ^ k ≤
      (p : ℝ) ^ (k - (oddPrimes p).card) * (4 * Real.exp 1 * (p : ℝ) ^ 2 * (p : ℝ) ^ (oddPrimes p).card) := by
    calc (p : ℝ) ^ (k - (oddPrimes p).card) * (4 * Real.exp 1) ^ k
        = (p : ℝ) ^ (k - (oddPrimes p).card) * (2 : ℝ) ^ k * ((2 : ℝ) ^ k * Real.exp k) := by
          rw [h4e_pow]; ring
      _ ≤ (p : ℝ) ^ (k - (oddPrimes p).card) * (4 * (k : ℝ) * (2 : ℝ) ^ padicValNat 2 (k - 1).factorial) *
            ((2 : ℝ) ^ k * Real.exp k) := by gcongr
      _ = 4 * (k : ℝ) * ((p : ℝ) ^ (k - (oddPrimes p).card) * (2 : ℝ) ^ padicValNat 2 (k - 1).factorial) *
            ((2 : ℝ) ^ k * Real.exp k) := by ring
      _ ≤ 4 * (k : ℝ) * ((k - 1).factorial : ℝ) * ((2 : ℝ) ^ k * Real.exp k) := by gcongr
      _ = 4 * (k : ℝ) * (2 : ℝ) ^ k * (((k - 1).factorial : ℝ) * Real.exp k) := by ring
      _ ≤ 4 * (k : ℝ) * (2 : ℝ) ^ k * (Real.exp 1 * (k : ℝ) * (k : ℝ) ^ k) := by gcongr
      _ = 4 * Real.exp 1 * (k : ℝ) ^ 2 * (2 * (k : ℝ)) ^ k := by rw [mul_pow]; ring
      _ ≤ 4 * Real.exp 1 * (p : ℝ) ^ 2 * (p : ℝ) ^ k := by gcongr
      _ = (p : ℝ) ^ (k - (oddPrimes p).card) * (4 * Real.exp 1 * (p : ℝ) ^ 2 * (p : ℝ) ^ (oddPrimes p).card) := by
          rw [show (p : ℝ) ^ k = (p : ℝ) ^ (k - (oddPrimes p).card) * (p : ℝ) ^ (oddPrimes p).card by
            rw [← pow_add, Nat.sub_add_cancel hodd_le]]
          ring
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (k - (oddPrimes p).card) :=
    pow_pos (by exact_mod_cast (by omega : 0 < p)) _
  exact le_of_mul_le_mul_left hmul hp_pos

lemma large_p_bigP_bound {p d L : ℕ} (hp_lt_2d1 : p < 2 ^ (d + 1)) (hL : L = 2 ^ (19 * (d / 20 + 1))) :
    let bigP : Finset ℕ := (Finset.Ioc L p).filter Nat.Prime
    (oddPrimes p).card ≤ L + bigP.card ∧ p ^ (931 * bigP.card) ≤ C30 ^ (40 * p + 600000) := by
  intro bigP
  constructor
  · have hsub : oddPrimes p ⊆ Finset.Icc 1 L ∪ bigP := by
      intro q hq
      simp only [oddPrimes, bigP, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hq ⊢
      by_cases hqL : q ≤ L
      · exact Or.inl ⟨by omega, hqL⟩
      · exact Or.inr ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    calc (oddPrimes p).card
        ≤ (Finset.Icc 1 L ∪ bigP).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 L).card + bigP.card := Finset.card_union_le _ _
      _ = L + bigP.card := by rw [Nat.card_Icc]; omega
  · have hq_ge : ∀ q ∈ bigP, p ^ 19 ≤ q ^ 20 := by
      intro q hq
      have hqL : L < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      calc p ^ 19
          ≤ (2 ^ (d + 1)) ^ 19 := Nat.pow_le_pow_left (le_of_lt hp_lt_2d1) 19
        _ = 2 ^ (19 * (d + 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (19 * (20 * (d / 20 + 1))) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = L ^ 20 := by rw [hL, ← pow_mul]; exact congrArg (2 ^ ·) (by ring)
        _ ≤ q ^ 20 := Nat.pow_le_pow_left (le_of_lt hqL) 20
    have hprod_le : ∏ q ∈ bigP, q ≤ primorial p := by
      refine Finset.prod_le_prod_of_subset_of_one_le' ?_ fun q hq _ => (Finset.mem_filter.mp hq).2.one_le
      intro q hq
      simp only [bigP, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨hq.2.two_le, hq.1.2⟩, hq.2⟩
    have h19 : p ^ (19 * bigP.card) ≤ (primorial p) ^ 20 := by
      calc p ^ (19 * bigP.card)
          = (p ^ 19) ^ bigP.card := by rw [pow_mul]
        _ = ∏ _q ∈ bigP, p ^ 19 := (Finset.prod_const _).symm
        _ ≤ ∏ q ∈ bigP, q ^ 20 := Finset.prod_le_prod' hq_ge
        _ = (∏ q ∈ bigP, q) ^ 20 := Finset.prod_pow _ _ _
        _ ≤ (primorial p) ^ 20 := Nat.pow_le_pow_left hprod_le 20
    calc p ^ (931 * bigP.card)
        = (p ^ (19 * bigP.card)) ^ 49 := by rw [← pow_mul]; exact congrArg (p ^ ·) (by ring)
      _ ≤ ((primorial p) ^ 20) ^ 49 := Nat.pow_le_pow_left h19 49
      _ = ((primorial p) ^ 49) ^ 20 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (C30 ^ (2 * p + 30000)) ^ 20 := Nat.pow_le_pow_left (primorial_pow49_le p) 20
      _ = C30 ^ (40 * p + 600000) := by rw [← pow_mul]; exact congrArg (C30 ^ ·) (by ring)

lemma large_p_16_pow_bound {p k L B : ℕ} (hp1 : 1 ≤ p) (h2k : 2 * k + 1 = p)
    (hmaster : (4 * Real.exp 1) ^ k ≤ 4 * Real.exp 1 * (p : ℝ) ^ 2 * (p : ℝ) ^ (oddPrimes p).card)
    (hodd_split : (oddPrimes p).card ≤ L + B)
    (hbigP_pow : p ^ (931 * B) ≤ C30 ^ (40 * p + 600000)) :
    16 ^ p ≤ 12 ^ E12 * C30 ^ E30 * p ^ (3724 + 1862 * L) := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h4e_nonneg : (0 : ℝ) ≤ 4 * Real.exp 1 := by linarith
  have he_lt3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h4e12 : 4 * Real.exp 1 ≤ 12 := by linarith
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hleft : (16 : ℝ) ^ p * ((C30 : ℝ) ^ 80) ^ p ≤ ((4 * Real.exp 1) ^ 931) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg C30) 80)) ratio_C30_exp p
  have hp_eq : 931 * p = 931 + 1862 * k := by omega
  have hmid : ((4 * Real.exp 1) ^ 931) ^ p = (4 * Real.exp 1) ^ 931 * ((4 * Real.exp 1) ^ k) ^ 1862 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, hp_eq, mul_comm k 1862]
  have hp_split : (p : ℝ) ^ (1862 * (oddPrimes p).card) ≤
      (p : ℝ) ^ (1862 * L) * ((C30 : ℝ) ^ (40 * p + 600000)) ^ 2 := by
    have hbigR : (p : ℝ) ^ (931 * B) ≤ (C30 : ℝ) ^ (40 * p + 600000) := by exact_mod_cast hbigP_pow
    calc (p : ℝ) ^ (1862 * (oddPrimes p).card)
        ≤ (p : ℝ) ^ (1862 * (L + B)) :=
          pow_le_pow_right₀ (by exact_mod_cast hp1) (Nat.mul_le_mul_left 1862 hodd_split)
      _ = (p : ℝ) ^ (1862 * L) * ((p : ℝ) ^ (931 * B)) ^ 2 := by
          rw [mul_add, pow_add, ← pow_mul]
          exact congrArg (fun t => (p : ℝ) ^ (1862 * L) * (p : ℝ) ^ t) (by ring)
      _ ≤ (p : ℝ) ^ (1862 * L) * ((C30 : ℝ) ^ (40 * p + 600000)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hp_nonneg _) hbigR 2) (pow_nonneg hp_nonneg _)
  have hpow_comb : (4 * Real.exp 1) ^ 931 * (4 * Real.exp 1 * (p : ℝ) ^ 2 * (p : ℝ) ^ (oddPrimes p).card) ^ 1862 =
      (4 * Real.exp 1) ^ E12 * (p : ℝ) ^ 3724 * (p : ℝ) ^ (1862 * (oddPrimes p).card) := by
    rw [mul_pow (4 * Real.exp 1 * (p : ℝ) ^ 2), mul_pow (4 * Real.exp 1),
      ← pow_mul (p : ℝ) 2 1862, ← pow_mul (p : ℝ) (oddPrimes p).card 1862,
      mul_comm (oddPrimes p).card 1862]
    have h1 : (4 * Real.exp 1) ^ 931 * (4 * Real.exp 1) ^ 1862 = (4 * Real.exp 1) ^ E12 :=
      (pow_add (4 * Real.exp 1) 931 1862).symm
    calc (4 * Real.exp 1) ^ 931 * ((4 * Real.exp 1) ^ 1862 * (p : ℝ) ^ (2 * 1862) *
            (p : ℝ) ^ (1862 * (oddPrimes p).card))
        = ((4 * Real.exp 1) ^ 931 * (4 * Real.exp 1) ^ 1862) * (p : ℝ) ^ 3724 *
            (p : ℝ) ^ (1862 * (oddPrimes p).card) := by
          rw [show (2 : ℕ) * 1862 = 3724 by norm_num]
          simp only [← mul_assoc]
      _ = _ := by rw [h1]
  have hrhs_rearr : (12 : ℝ) ^ E12 * (p : ℝ) ^ 3724 *
      ((p : ℝ) ^ (1862 * L) * ((C30 : ℝ) ^ (40 * p + 600000)) ^ 2) =
      (12 : ℝ) ^ E12 * (C30 : ℝ) ^ E30 * (p : ℝ) ^ (3724 + 1862 * L) * ((C30 : ℝ) ^ 80) ^ p := by
    rw [pow_add (p : ℝ) 3724 (1862 * L), pow_add (C30 : ℝ) (40 * p) 600000, mul_pow,
      ← pow_mul (C30 : ℝ) (40 * p) 2, ← pow_mul (C30 : ℝ) 600000 2, ← pow_mul (C30 : ℝ) 80 p,
      show 40 * p * 2 = 80 * p by ring, show 600000 * 2 = E30 by rfl]
    ring
  have hpow_1862 : (16 : ℝ) ^ p * ((C30 : ℝ) ^ 80) ^ p ≤
      (12 : ℝ) ^ E12 * (C30 : ℝ) ^ E30 * (p : ℝ) ^ (3724 + 1862 * L) * ((C30 : ℝ) ^ 80) ^ p := by
    calc (16 : ℝ) ^ p * ((C30 : ℝ) ^ 80) ^ p
        ≤ (4 * Real.exp 1) ^ 931 * ((4 * Real.exp 1) ^ k) ^ 1862 := by rw [← hmid]; exact hleft
      _ ≤ (4 * Real.exp 1) ^ 931 * (4 * Real.exp 1 * (p : ℝ) ^ 2 * (p : ℝ) ^ (oddPrimes p).card) ^ 1862 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg h4e_nonneg k) hmaster 1862)
            (pow_nonneg h4e_nonneg 931)
      _ = (4 * Real.exp 1) ^ E12 * (p : ℝ) ^ 3724 * (p : ℝ) ^ (1862 * (oddPrimes p).card) := hpow_comb
      _ ≤ (12 : ℝ) ^ E12 * (p : ℝ) ^ 3724 * ((p : ℝ) ^ (1862 * L) * ((C30 : ℝ) ^ (40 * p + 600000)) ^ 2) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h4e_nonneg h4e12 E12) (pow_nonneg hp_nonneg 3724))
            hp_split
            (pow_nonneg hp_nonneg _)
            (mul_nonneg (pow_nonneg (by norm_num) E12) (pow_nonneg hp_nonneg 3724))
      _ = (12 : ℝ) ^ E12 * (C30 : ℝ) ^ E30 * (p : ℝ) ^ (3724 + 1862 * L) * ((C30 : ℝ) ^ 80) ^ p :=
          hrhs_rearr
  have hC30_posR : (0 : ℝ) < ((C30 : ℝ) ^ 80) ^ p :=
    pow_pos (pow_pos (by exact_mod_cast (by dsimp [C30]; norm_num : 0 < C30)) 80) p
  have h16_le : (16 : ℝ) ^ p ≤ (12 : ℝ) ^ E12 * (C30 : ℝ) ^ E30 * (p : ℝ) ^ (3724 + 1862 * L) :=
    le_of_mul_le_mul_right hpow_1862 hC30_posR
  exact_mod_cast h16_le

lemma log2_ge_1300_of_P0_le {p : ℕ} (hp_big : P0 ≤ p) : 1300 ≤ Nat.log 2 p := by
  have h1 : 2 ^ D0 ≤ p := by rw [← P0_eq_two_pow]; exact hp_big
  have h2 : Nat.log 2 (2 ^ D0) ≤ Nat.log 2 p := Nat.log_mono_right h1
  rw [Nat.log_pow (by norm_num : 1 < 2)] at h2
  exact h2

lemma two_pow_rhs_le {p d L e1 e2 : ℕ} (hp_lt : p < 2 ^ (d + 1)) :
    12 ^ e1 * C30 ^ e2 * p ^ (3724 + 1862 * L) ≤
      2 ^ (4 * e1 + 40 * e2 + (d + 1) * (3724 + 1862 * L)) := by
  have hC30_lt : C30 ≤ 2 ^ 40 := by dsimp [C30]; norm_num
  have h12_le : 12 ≤ 2 ^ 4 := by norm_num
  calc 12 ^ e1 * C30 ^ e2 * p ^ (3724 + 1862 * L)
      ≤ (2 ^ 4) ^ e1 * (2 ^ 40) ^ e2 * (2 ^ (d + 1)) ^ (3724 + 1862 * L) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h12_le e1) (Nat.pow_le_pow_left hC30_lt e2))
          (Nat.pow_le_pow_left (le_of_lt hp_lt) _)
    _ = 2 ^ (4 * e1 + 40 * e2 + (d + 1) * (3724 + 1862 * L)) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]

lemma large_p_contradiction {p m : ℕ} (hp : p.Prime) (hp_big : P0 ≤ p) (hpm : p < m)
    (hall : ∀ a : ℕ, 1 ≤ a → a < p → a % 2 = 1 → smooth p (2 * m - a)) : False := by
  have hp11 : 11 ≤ p := le_trans P0_ge_eleven hp_big
  have hd_ge : 1300 ≤ Nat.log 2 p := log2_ge_1300_of_P0_le hp_big
  clear hp_big
  let k := (p - 1) / 2
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2k : 2 * k + 1 = p := by omega
  have hmaster := large_p_master_bound hp hp11 hpm hall
  let d := Nat.log 2 p
  have h2d_le : 2 ^ d ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hp_lt_2d1 : p < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  let L := 2 ^ (19 * (d / 20 + 1))
  have ⟨hodd_split, hbigP_pow⟩ := large_p_bigP_bound (L := L) hp_lt_2d1 rfl
  have h16_nat := large_p_16_pow_bound (by omega) h2k hmaster hodd_split hbigP_pow
  have hrhs_le := two_pow_rhs_le (L := L) (e1 := E12) (e2 := E30) hp_lt_2d1
  have h16_eq : 16 ^ p = 2 ^ (4 * p) := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
  have hexp_le : 4 * p ≤ 4 * E12 + 40 * E30 + (d + 1) * (3724 + 1862 * L) := by
    have hpow := le_trans h16_nat hrhs_le
    rw [h16_eq] at hpow
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  clear hmaster hodd_split hbigP_pow h16_nat hrhs_le h16_eq
  have ht1 : 4 * E12 + 40 * E30 < 2 ^ d :=
    lt_of_lt_of_le (by dsimp [E12, E30]; norm_num : 4 * E12 + 40 * E30 < 2 ^ 30)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hd_lin : d + 1 ≤ 2 ^ (d / 40) := linear_le_two_pow_div40 d (by omega)
  have ht2 : (d + 1) * 3724 < 2 ^ d := by
    calc (d + 1) * 3724
        ≤ 2 ^ (d / 40) * 2 ^ 12 := Nat.mul_le_mul hd_lin (by norm_num)
      _ = 2 ^ (d / 40 + 12) := (pow_add 2 _ _).symm
      _ < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have ht3 : (d + 1) * (1862 * L) < 2 ^ d := by
    calc (d + 1) * (1862 * L)
        ≤ 2 ^ (d / 40) * (2 ^ 11 * 2 ^ (19 * (d / 20 + 1))) :=
          Nat.mul_le_mul hd_lin (Nat.mul_le_mul_right L (by norm_num))
      _ = 2 ^ (d / 40 + 11 + 19 * (d / 20 + 1)) := by rw [← pow_add, ← pow_add, add_assoc]
      _ < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmul_dist : (d + 1) * (3724 + 1862 * L) = (d + 1) * 3724 + (d + 1) * (1862 * L) := mul_add _ _ _
  omega

theorem central_smooth_block_exclusion :
    OMA.R_Erdos699_erdos_szekeres_strengthening_R2_H3_R1.H1 := by
  refine ⟨max 30 (P0 + P0Half.factorial), ?_⟩
  intro p m hp hp5 hpm hN
  by_cases hp5_eq : p = 5
  · subst hp5_eq
    exact case_p_eq_five (lt_of_le_of_lt (le_max_left _ _) hN)
  · by_cases hp7_eq : p = 7
    · subst hp7_eq
      exact case_p_eq_seven (lt_of_le_of_lt (le_max_left _ _) hN)
    · have hp11 : 11 ≤ p := by
        have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        by_contra hlt
        have : p = 9 := by omega
        rw [this] at hp; norm_num at hp
      by_contra hall
      push Not at hall
      by_cases hp_big : P0 ≤ p
      · exact large_p_contradiction hp hp_big hpm hall
      · have hbd := erdos_sylvester_bound hp hp11 hpm hall
        have hpos_exp : 1 ≤ (p - 1) / 2 - (oddPrimes p).card := by
          have := oddPrimes_card_lt hp hp11; omega
        have h2m_le : 2 * m - p ≤ ((p - 1) / 2 - 1).factorial := by
          calc 2 * m - p
              = (2 * m - p) ^ 1 := (pow_one _).symm
            _ ≤ (2 * m - p) ^ ((p - 1) / 2 - (oddPrimes p).card) :=
                Nat.pow_le_pow_right (by omega) hpos_exp
            _ ≤ (2 * m - p) ^ ((p - 1) / 2 - (oddPrimes p).card) *
                  2 ^ padicValNat 2 (((p - 1) / 2) - 1).factorial :=
                Nat.le_mul_of_pos_right _ (by positivity)
            _ ≤ (((p - 1) / 2) - 1).factorial := hbd
        have hfac_le : (((p - 1) / 2) - 1).factorial ≤ P0Half.factorial := by
          apply Nat.factorial_le
          have h2 := P0_eq_two_mul_P0Half
          omega
        have hN_big : P0 + P0Half.factorial < 2 * m :=
          lt_of_le_of_lt (le_max_right _ _) hN
        omega

end OMA.P_Erdos699_R2_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos699_erdos_szekeres_strengthening_R2_H3_R1.H1 :=
  OMA.P_Erdos699_R2_H3_R1_H1.central_smooth_block_exclusion
