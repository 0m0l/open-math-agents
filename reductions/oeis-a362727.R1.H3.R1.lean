import OMAReductions.R_oeis_a362727_R1

/-!
# OEIS A362727, step R1.H3 (the deep levels), reduction R1

A(k) = the alternating binomial sum of the statement (= A208675(k)), g(i) = 2 A(i) for odd i and 0
for even i, and the odd log L = Sum_i g(i) x^i / i, so a(n) = [x^n] exp(L)^n. For q = p^r put
T_q = q L - L(x^q) and D = L - L(x^p)/p (both p-integral), so T_(p^(r+1)) = p (T_(p^r) + D(x^(p^r))).
Tower moments: mu_d(r)_j = [x^(p^r j)] T_(p^r)^d - [x^(p^(r-1) j)] T_(p^(r-1))^d.
Then a(n p^r) - a(n p^(r-1)) = Sum_j [x^(n-j)] exp(L)^n * Sum_d n^d/d! mu_d(r)_j, and
* d = 1 has valuation >= 3r by the seed congruence (H1);
* d = 2 at r = 1 follows from the residue sum (H2); at r >= 2 it is the new hypothesis H3;
* d >= 3 has valuation >= 3r + d - 3 by induction on r from the moment recursion
  mu_d(r+1) = p^d Cartier_p(Sum_i C(d,i) D^(d-i) mu_i(r));
* 6 v_p(d!) <= d for p >= 7 absorbs the factorials.
So the parent H3 holds for every n and every r >= 1. The engine below is the one of the step
oeis-a362726.R1.H3.R1, written for a general integer sequence g. The tower-moment idea follows the
merged a333091 proof on open-math-agents. H1 and H2 are the parent's H1 and H2, restated.
-/

namespace A727H3B

open PowerSeries Finset

variable {g : ℕ → ℤ}

section Val
variable {p : ℕ} [Fact p.Prime]

theorem vdiv_nat {x : ℚ} {k : ℤ} (hx : x = 0 ∨ k ≤ padicValRat p x) (j : ℕ) (hj : j ≠ 0) :
    x / (j : ℚ) = 0 ∨ k - (padicValNat p j : ℤ) ≤ padicValRat p (x / (j : ℚ)) := by
  by_cases hx0 : x = 0
  · left; rw [hx0, zero_div]
  · right
    have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj
    rw [padicValRat.div hx0 hj', padicValRat.of_nat]
    rcases hx with h | h
    · exact absurd h hx0
    · linarith

theorem valGE_of_pdiv {x : ℚ} {k : ℕ} (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    x = 0 ∨ (k : ℤ) ≤ padicValRat p x := by
  obtain ⟨u, v, hv, rfl⟩ := hx
  by_cases hu : (u : ℚ) = 0
  · left; rw [hu]; simp
  have hv0 : (v : ℚ) ≠ 0 := by
    intro h0; apply hv; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  right
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ hp0) hu) hv0, padicValRat.mul (pow_ne_zero _ hp0) hu,
    ← Nat.cast_pow, padicValRat.of_nat, padicValNat.prime_pow, padicValRat.of_int, padicValRat.of_int]
  have : padicValInt p v = 0 := padicValInt.eq_zero_of_not_dvd hv
  rw [this]
  push_cast
  have : (0 : ℤ) ≤ (padicValInt p u : ℤ) := Int.natCast_nonneg _
  linarith

theorem pdiv_of_valGE {x : ℚ} {k : ℕ} (hx : x = 0 ∨ (k : ℤ) ≤ padicValRat p x) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases hx0 : x = 0
  · exact ⟨0, 1, (Nat.prime_iff_prime_int.mp hp).not_dvd_one, by simp [hx0]⟩
  set y := x / (p : ℚ) ^ k with hy
  have hyv : y = 0 ∨ (0 : ℤ) ≤ padicValRat p y := by
    right
    rw [hy, padicValRat.div hx0 (pow_ne_zero _ hp0), ← Nat.cast_pow, padicValRat.of_nat, padicValNat.prime_pow]
    rcases hx with h | h
    · exact absurd h hx0
    · linarith
  have hd := A727A.local_den hyv
  refine ⟨y.num, y.den, ?_, ?_⟩
  · intro h; exact hd (Int.natCast_dvd_natCast.mp h)
  · rw [mul_div_assoc, Int.cast_natCast, Rat.num_div_den, hy]
    field_simp

end Val

section Engine
variable {p : ℕ} [Fact p.Prime]

theorem engine (μ : ℕ → ℕ → ℕ → ℚ) (Dc : ℕ → ℕ → ℚ)
    (hD : ∀ e k, Dc e k = 0 ∨ (0 : ℤ) ≤ padicValRat p (Dc e k))
    (hrec : ∀ r, 1 ≤ r → ∀ d j, μ (r + 1) d j = (p : ℚ) ^ d * ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k)
    (h0 : ∀ r j, 1 ≤ r → μ r 0 j = 0)
    (h1 : ∀ r j, 1 ≤ r → μ r 1 j = 0 ∨ 3 * (r : ℤ) ≤ padicValRat p (μ r 1 j))
    (h2 : ∀ r j, 1 ≤ r → μ r 2 j = 0 ∨ 3 * (r : ℤ) ≤ padicValRat p (μ r 2 j))
    (hb : ∀ d j, 3 ≤ d → μ 1 d j = 0 ∨ (d : ℤ) ≤ padicValRat p (μ 1 d j)) :
    ∀ r, 1 ≤ r → ∀ d j, 3 ≤ d → μ r d j = 0 ∨ 3 * (r : ℤ) + d - 3 ≤ padicValRat p (μ r d j) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro d j hd
    exact A727A.valGE_mono (by push_cast; omega) (hb d j hd)
  | succ r hr ih =>
    intro d j hd
    rw [hrec r hr d j]
    have hsum : (∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) = 0 ∨
        3 * (r : ℤ) ≤ padicValRat p (∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) := by
      apply A727A.valGE_sum
      intro i _
      have hin : (∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) = 0 ∨
          3 * (r : ℤ) ≤ padicValRat p (∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) := by
        apply A727A.valGE_sum
        intro k _
        have hm : μ r i k = 0 ∨ 3 * (r : ℤ) ≤ padicValRat p (μ r i k) := by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h | h
          · left; subst h; exact h0 r k hr
          · subst h; exact h1 r k hr
          · subst h; exact h2 r k hr
          · exact A727A.valGE_mono (by omega) (ih i k h)
        exact A727A.valGE_mono (by simp) (A727A.valGE_mul (hD _ _) hm)
      exact A727A.valGE_mono (by simp) (A727A.valGE_mul (A727A.valGE_nat (p := p) (d.choose i)) hin)
    exact A727A.valGE_mono (by push_cast; omega) (A727A.valGE_mul (A727A.valGE_p_pow (p := p) d) hsum)

end Engine

section Series
variable {p : ℕ} [Fact p.Prime]

theorem T_one (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) : T 1 = 0 := by
  ext i
  rw [hT]
  simp

theorem T_rec (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ))
    (r : ℕ) (hne : p ^ r ≠ 0) :
    T (p ^ (r + 1)) = C (p : ℚ) * (T (p ^ r) + PowerSeries.expand (p ^ r) hne D) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  ext i
  rw [coeff_C_mul, map_add, hT, hT, coeff_expand]
  by_cases h1 : p ^ r ∣ i
  · obtain ⟨k, rfl⟩ := h1
    rw [if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left k hpr, hD k]
    by_cases h2 : p ∣ k
    · obtain ⟨m, rfl⟩ := h2
      have e1 : p ^ r * (p * m) = p ^ (r + 1) * m := by ring
      rw [if_pos (show p ^ (r + 1) ∣ p ^ r * (p * m) from ⟨m, e1⟩), if_pos (dvd_mul_right _ _), e1,
        Nat.mul_div_cancel_left m (pow_pos hp.pos (r + 1)), Nat.mul_div_cancel_left m hp.pos]
      generalize ((g (p ^ (r + 1) * m) : ℚ) / ((p ^ (r + 1) * m : ℕ) : ℚ)) = A
      generalize ((g (p * m) : ℚ) / ((p * m : ℕ) : ℚ)) = B
      generalize ((g m : ℚ) / ((m : ℕ) : ℚ)) = Cm
      push_cast
      field_simp
      ring
    · have h3 : ¬ p ^ (r + 1) ∣ p ^ r * k := by
        intro h; apply h2; rw [pow_succ] at h; exact (Nat.mul_dvd_mul_iff_left hpr).mp h
      rw [if_neg h3, if_neg h2]
      push_cast
      ring
  · have h3 : ¬ p ^ (r + 1) ∣ i := fun h => h1 (dvd_trans (pow_dvd_pow p (Nat.le_succ r)) h)
    rw [if_neg h1, if_neg h3, if_neg h1]
    push_cast
    ring

theorem R_rec (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ))
    (r d j : ℕ) :
    coeff (p ^ (r + 1) * j) (T (p ^ (r + 1)) ^ d) = (p : ℚ) ^ d * ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
      ∑ k ∈ range (p * j + 1), coeff (p * j - k) (D ^ (d - i)) * coeff (p ^ r * k) (T (p ^ r) ^ i) := by
  have hp := Fact.out (p := p.Prime)
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  rw [T_rec T hT D hD r hpr.ne', mul_pow, ← map_pow, coeff_C_mul, add_pow, map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  have e : T (p ^ r) ^ i * (PowerSeries.expand (p ^ r) hpr.ne' D) ^ (d - i) * ((d.choose i : ℕ) : PowerSeries ℚ) =
      C ((d.choose i : ℕ) : ℚ) * (PowerSeries.expand (p ^ r) hpr.ne' (D ^ (d - i)) * T (p ^ r) ^ i) := by
    rw [map_pow, map_natCast]; ring
  rw [e, coeff_C_mul, show p ^ (r + 1) * j = p ^ r * (p * j) by ring, A727C1.coeff_expand_mul_conv _ _ hpr (p * j)]

theorem mu_rec (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ))
    (r : ℕ) (hr : 1 ≤ r) (d j : ℕ) :
    coeff (p ^ (r + 1) * j) (T (p ^ (r + 1)) ^ d) - coeff (p ^ (r + 1 - 1) * j) (T (p ^ (r + 1 - 1)) ^ d) =
      (p : ℚ) ^ d * ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
      ∑ k ∈ range (p * j + 1), coeff (p * j - k) (D ^ (d - i)) *
        (coeff (p ^ r * k) (T (p ^ r) ^ i) - coeff (p ^ (r - 1) * k) (T (p ^ (r - 1)) ^ i)) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [R_rec T hT D hD (s + 1), R_rec T hT D hD s, ← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

end Series

section Bounds
variable {p : ℕ} [Fact p.Prime]

theorem seed1 (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (m : ℕ) (hm : m ≠ 0) :
    ((g (p * m) : ℚ) - (g m : ℚ)) = 0 ∨
      3 * ((padicValNat p m : ℤ) + 1) ≤ padicValRat p ((g (p * m) : ℚ) - (g m : ℚ)) := by
  obtain ⟨m0, hm0⟩ : p ^ (padicValNat p m) ∣ m := pow_padicValNat_dvd
  have hm0pos : 0 < m0 := by
    rcases Nat.eq_zero_or_pos m0 with h | h
    · rw [h, mul_zero] at hm0; exact absurd hm0 hm
    · exact h
  have h := hs m0 (padicValNat p m + 1) hm0pos (by omega)
  have e1 : m0 * p ^ (padicValNat p m + 1) = p * m := by conv_rhs => rw [hm0]
                                                         ring
  have e2 : m0 * p ^ (padicValNat p m + 1 - 1) = m := by
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [hm0]
    ring
  rw [e1, e2] at h
  obtain ⟨w, hw⟩ := h
  have hwq := congrArg (Int.cast : ℤ → ℚ) hw
  push_cast at hwq
  rw [hwq]
  have ht := A727A.valGE_mul (A727A.valGE_p_pow (p := p) (3 * (padicValNat p m + 1))) (A727A.valGE_int (p := p) w)
  exact A727A.valGE_mono (by push_cast; omega) ht

theorem vp_mul_p (m : ℕ) (hm : m ≠ 0) : padicValNat p (p * m) = padicValNat p m + 1 := by
  have hp := Fact.out (p := p.Prime)
  rw [padicValNat.mul hp.ne_zero hm, padicValNat_self]; ring

theorem D_int (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ))
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (i : ℕ) : coeff i D = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff i D) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hD]
  by_cases h : p ∣ i
  · rw [if_pos h]
    obtain ⟨m, rfl⟩ := h
    rcases eq_or_ne m 0 with rfl | hm
    · left; simp
    rw [Nat.mul_div_cancel_left m hp.pos]
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    have e : (g (p * m) : ℚ) / ((p * m : ℕ) : ℚ) - (g m : ℚ) / (m : ℚ) / (p : ℚ) =
        ((g (p * m) : ℚ) - (g m : ℚ)) / ((p * m : ℕ) : ℚ) := by
      push_cast; field_simp
    rw [e]
    have := vdiv_nat (seed1 hs m hm) (p * m) (Nat.mul_ne_zero hp.ne_zero hm)
    rw [vp_mul_p m hm] at this
    exact A727A.valGE_mono (by omega) this
  · rw [if_neg h]
    have hi : i ≠ 0 := by rintro rfl; exact h (dvd_zero p)
    have := vdiv_nat (A727A.valGE_int (p := p) (g i)) i hi
    rw [padicValNat.eq_zero_of_not_dvd h] at this
    simpa using this

theorem Tp_dvd (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (i : ℕ) (hi : p ∣ i) : coeff i (T p) = 0 ∨ (3 : ℤ) ≤ padicValRat p (coeff i (T p)) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hT, if_pos hi]
  obtain ⟨m, rfl⟩ := hi
  rcases eq_or_ne m 0 with rfl | hm
  · left; simp
  rw [Nat.mul_div_cancel_left m hp.pos]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have e : (p : ℚ) * ((g (p * m) : ℚ) / ((p * m : ℕ) : ℚ)) - (g m : ℚ) / (m : ℚ) =
      ((g (p * m) : ℚ) - (g m : ℚ)) / (m : ℚ) := by
    push_cast; field_simp
  rw [e]
  have := vdiv_nat (seed1 hs m hm) m hm
  exact A727A.valGE_mono (by omega) this

theorem Tp_all (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (i : ℕ) : coeff i (T p) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff i (T p)) := by
  by_cases h : p ∣ i
  · exact A727A.valGE_mono (by norm_num) (Tp_dvd T hT hs i h)
  · rw [hT, if_neg h, sub_zero]
    have hi : i ≠ 0 := by rintro rfl; exact h (dvd_zero p)
    have h2 := vdiv_nat (A727A.valGE_int (p := p) (g i)) i hi
    rw [padicValNat.eq_zero_of_not_dvd h] at h2
    have h3 := A727A.valGE_mul (A727A.valGE_p_pow (p := p) 1) h2
    rw [pow_one] at h3
    exact A727A.valGE_mono (by norm_num) h3

theorem mu_zero (T : ℕ → PowerSeries ℚ) (r j : ℕ) :
    coeff (p ^ r * j) (T (p ^ r) ^ 0) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 0) = 0 := by
  have hp := Fact.out (p := p.Prime)
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [coeff_one, hj, hp.ne_zero]

theorem mu_one (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (r j : ℕ) (hr : 1 ≤ r) :
    (coeff (p ^ r * j) (T (p ^ r) ^ 1) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 1)) = 0 ∨
      3 * (r : ℤ) ≤ padicValRat p (coeff (p ^ r * j) (T (p ^ r) ^ 1) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 1)) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_one]
  rcases eq_or_ne j 0 with rfl | hj
  · left; simp [hT]
  rw [hT, hT, if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left j (pow_pos hp.pos _), Nat.mul_div_cancel_left j (pow_pos hp.pos _)]
  have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  have e : ((p ^ (s + 1) : ℕ) : ℚ) * ((g (p ^ (s + 1) * j) : ℚ) / ((p ^ (s + 1) * j : ℕ) : ℚ)) -
      (g j : ℚ) / (j : ℚ) -
      (((p ^ s : ℕ) : ℚ) * ((g (p ^ s * j) : ℚ) / ((p ^ s * j : ℕ) : ℚ)) - (g j : ℚ) / (j : ℚ)) =
      ((g (p * (p ^ s * j)) : ℚ) - (g (p ^ s * j) : ℚ)) / (j : ℚ) := by
    rw [show p * (p ^ s * j) = p ^ (s + 1) * j by ring]
    push_cast; field_simp; ring
  rw [e]
  have hm : p ^ s * j ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hj
  have := vdiv_nat (seed1 hs (p ^ s * j) hm) j hj
  rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hj, padicValNat.prime_pow] at this
  exact A727A.valGE_mono (by omega) this

omit [Fact p.Prime] in
theorem mu_base (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (d j : ℕ) (hd : d ≠ 0) :
    coeff (p ^ 1 * j) (T (p ^ 1) ^ d) - coeff (p ^ (1 - 1) * j) (T (p ^ (1 - 1)) ^ d) =
      coeff (p * j) (T p ^ d) := by
  simp [T_one T hT, zero_pow hd]

theorem mu_high1 (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (d j : ℕ) : coeff (p * j) (T p ^ d) = 0 ∨ (d : ℤ) ≤ padicValRat p (coeff (p * j) (T p ^ d)) := by
  have := A727A.coeff_pow_valGE (n := p * j) (fun i _ => Tp_all T hT hs i) d
  simpa using this

theorem mu_two1 (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (j : ℕ)
    (hq : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (∑ i ∈ (Finset.range (p * j + 1)).filter (fun i => ¬ p ∣ i),
        (g i : ℚ) / (i : ℚ) * ((g (p * j - i) : ℚ) / ((p * j - i : ℕ) : ℚ))) = (p : ℚ) * u / v) :
    coeff (p * j) (T p ^ 2) = 0 ∨ (3 : ℤ) ≤ padicValRat p (coeff (p * j) (T p ^ 2)) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_filter_add_sum_filter_not _ (fun i => p ∣ i)]
  apply A727A.valGE_add
  · apply A727A.valGE_sum
    intro i hi
    rw [mem_filter, mem_range] at hi
    have h2 : p ∣ p * j - i := Nat.dvd_sub (dvd_mul_right p j) hi.2
    exact A727A.valGE_mono (by norm_num) (A727A.valGE_mul (Tp_dvd T hT hs i hi.2) (Tp_dvd T hT hs _ h2))
  · have e : ∑ i ∈ (range (p * j + 1)).filter (fun i => ¬ p ∣ i), coeff i (T p) * coeff (p * j - i) (T p) =
        (p : ℚ) ^ 2 * ∑ i ∈ (Finset.range (p * j + 1)).filter (fun i => ¬ p ∣ i),
          (g i : ℚ) / (i : ℚ) * ((g (p * j - i) : ℚ) / ((p * j - i : ℕ) : ℚ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [mem_filter, mem_range] at hi
      have h2 : ¬ p ∣ p * j - i := by
        intro hd
        apply hi.2
        have e : i = p * j - (p * j - i) := by omega
        rw [e]
        exact Nat.dvd_sub (dvd_mul_right p j) hd
      rw [hT, hT, if_neg hi.2, if_neg h2]
      ring
    rw [e]
    have hq' := valGE_of_pdiv (p := p) (k := 1) (by simpa only [pow_one] using hq)
    exact A727A.valGE_mono (by norm_num) (A727A.valGE_mul (A727A.valGE_p_pow (p := p) 2) hq')

end Bounds

section Assembly
variable {p : ℕ} [Fact p.Prime]

theorem T_const (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) (q : ℕ) :
    constantCoeff (T q) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, hT]; simp

theorem split_T (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (q n : ℕ) (hq : 0 < q) :
    coeff (q * n) (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ (q * n)) -
      coeff n (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ n) =
    ∑ j ∈ Finset.Icc 1 n, coeff (n - j) (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ n) *
      ∑ d ∈ range (q * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * coeff (q * j) (T q ^ d)) := by
  have hL0 : constantCoeff (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [A727C1.split _ hL0 q n hq]
  apply sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  congr 1
  have hCT : C ((q * n : ℕ) : ℚ) * PowerSeries.mk (fun i => if q ∣ i then
      coeff i (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ)) -
        coeff (i / q) (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ)) / (q : ℚ)
      else coeff i (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) = C (n : ℚ) * T q := by
    ext i
    rw [coeff_C_mul, coeff_C_mul, coeff_mk, hT]
    simp only [coeff_mk]
    split_ifs with h
    · push_cast; field_simp
    · push_cast; ring
  have hc : constantCoeff (C (n : ℚ) * T q) = 0 := by simp [T_const T hT q]
  have hqj : q * j ≠ 0 := Nat.mul_ne_zero hq.ne' (by omega)
  rw [hCT, map_sub, coeff_one, if_neg hqj, sub_zero, A727A.exp_coeff_sum hc]
  apply sum_congr rfl
  intro d _
  rw [mul_pow, ← map_pow, coeff_C_mul]

theorem term_bound (hp7 : 7 ≤ p) (x : ℚ) (d n r : ℕ) (h0 : d = 0 → x = 0)
    (h12 : 1 ≤ d → d ≤ 2 → x = 0 ∨ 3 * (r : ℤ) ≤ padicValRat p x)
    (h3 : 3 ≤ d → x = 0 ∨ 3 * (r : ℤ) + d - 3 ≤ padicValRat p x) :
    1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * x) = 0 ∨
      3 * (r : ℤ) ≤ padicValRat p (1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * x)) := by
  rcases eq_or_ne d 0 with hd | hd
  · left; rw [h0 hd]; simp
  have hfact : (1 / (d.factorial : ℚ) = 0 ∨ -(padicValNat p (d.factorial) : ℤ) ≤ padicValRat p (1 / (d.factorial : ℚ))) := by
    right
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  have hn : ((n : ℚ) ^ d = 0 ∨ (0 : ℤ) ≤ padicValRat p ((n : ℚ) ^ d)) := by
    rw [← Nat.cast_pow]; exact A727A.valGE_nat _
  have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := p) hd
  have h6 : 6 * padicValNat p d.factorial ≤ (p - 1) * padicValNat p d.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  rcases (show d ≤ 2 ∨ 3 ≤ d by omega) with hd2 | hd3
  · have hv : padicValNat p d.factorial = 0 := by omega
    have := A727A.valGE_mul hfact (A727A.valGE_mul hn (h12 (by omega) hd2))
    rw [hv] at this
    exact A727A.valGE_mono (by simp) this
  · have := A727A.valGE_mul hfact (A727A.valGE_mul hn (h3 hd3))
    exact A727A.valGE_mono (by omega) this

theorem deep (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ))
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (g (m * p ^ s) : ℤ) - (g (m * p ^ (s - 1)) : ℤ))
    (hint : ∀ n k : ℕ, ∃ z : ℤ, coeff k (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ n) = (z : ℚ))
    (hquad : ∀ h : ℕ, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (∑ i ∈ (Finset.range (p * h + 1)).filter (fun i => ¬ p ∣ i),
        (g i : ℚ) / (i : ℚ) * ((g (p * h - i) : ℚ) / ((p * h - i : ℕ) : ℚ))) = (p : ℚ) * u / v)
    (hHQ : ∀ r j : ℕ, 2 ≤ r → 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p ^ r * j) (T (p ^ r) ^ 2) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 2) = (p : ℚ) ^ (3 * r) * u / v)
    (n r : ℕ) (hr : 1 ≤ r) :
    ∃ z : ℤ, coeff (n * p ^ r) (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ (n * p ^ r)) -
      coeff (n * p ^ (r - 1)) (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ (n * p ^ (r - 1))) =
      (p : ℚ) ^ (3 * r) * z := by
  have hp := Fact.out (p := p.Prime)
  set F := (exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ)) with hF
  -- moment bounds
  have h0 : ∀ r j : ℕ, 1 ≤ r → coeff (p ^ r * j) (T (p ^ r) ^ 0) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 0) = 0 :=
    fun r j _ => mu_zero T r j
  have h1 := fun (r j : ℕ) (hr : 1 ≤ r) => mu_one T hT hs r j hr
  have h2 : ∀ r j : ℕ, 1 ≤ r → (coeff (p ^ r * j) (T (p ^ r) ^ 2) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 2)) = 0 ∨
      3 * (r : ℤ) ≤ padicValRat p (coeff (p ^ r * j) (T (p ^ r) ^ 2) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 2)) := by
    intro r j hr
    rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
    · rw [mu_base T hT 2 j two_ne_zero]
      exact A727A.valGE_mono (by norm_num) (mu_two1 T hT hs j (hquad j))
    · rcases eq_or_ne j 0 with rfl | hj
      · left
        simp only [mul_zero, coeff_zero_eq_constantCoeff, map_pow, T_const T hT]
        ring
      · exact valGE_of_pdiv (hHQ r j hr2 (Nat.pos_of_ne_zero hj))
  have hb : ∀ d j : ℕ, 3 ≤ d → (coeff (p ^ 1 * j) (T (p ^ 1) ^ d) - coeff (p ^ (1 - 1) * j) (T (p ^ (1 - 1)) ^ d)) = 0 ∨
      (d : ℤ) ≤ padicValRat p (coeff (p ^ 1 * j) (T (p ^ 1) ^ d) - coeff (p ^ (1 - 1) * j) (T (p ^ (1 - 1)) ^ d)) := by
    intro d j hd
    rw [mu_base T hT d j (by omega)]
    exact mu_high1 T hT hs d j
  have hDc : ∀ e k, coeff k (D ^ e) = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff k (D ^ e)) := by
    intro e k
    have := A727A.coeff_pow_valGE (n := k) (fun i _ => D_int D hD hs i) e
    simpa using this
  have hhigh := engine (p := p) (fun r d j => coeff (p ^ r * j) (T (p ^ r) ^ d) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d))
    (fun e k => coeff k (D ^ e)) hDc (fun r hr d j => mu_rec T hT D hD r hr d j) h0 h1 h2 hb
  -- assembly
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  have hpr1 : 0 < p ^ (r - 1) := pow_pos hp.pos (r - 1)
  have hX : coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1))) =
      ∑ j ∈ Finset.Icc 1 n, coeff (n - j) (F ^ n) *
        ∑ d ∈ range (p ^ r * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d *
          (coeff (p ^ r * j) (T (p ^ r) ^ d) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d))) := by
    have e1 := split_T T hT (p ^ r) n hpr
    have e2 := split_T T hT (p ^ (r - 1)) n hpr1
    rw [mul_comm n (p ^ r), mul_comm n (p ^ (r - 1)),
      show coeff (p ^ r * n) (F ^ (p ^ r * n)) - coeff (p ^ (r - 1) * n) (F ^ (p ^ (r - 1) * n)) =
        (coeff (p ^ r * n) (F ^ (p ^ r * n)) - coeff n (F ^ n)) -
        (coeff (p ^ (r - 1) * n) (F ^ (p ^ (r - 1) * n)) - coeff n (F ^ n)) by ring, e1, e2, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have hsub : ∑ d ∈ range (p ^ (r - 1) * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d)) =
        ∑ d ∈ range (p ^ r * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d)) := by
      apply sum_subset
      · intro d hd
        have hle : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
        have := mem_range.mp hd
        exact mem_range.mpr (by nlinarith)
      · intro d _ hd
        have hlt : p ^ (r - 1) * j < d := by have := mem_range.mpr.mt hd; omega
        have hz : coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d) = 0 := by
          apply PowerSeries.coeff_of_lt_order
          exact lt_of_lt_of_le (by exact_mod_cast hlt)
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d (T_const T hT _))
        rw [hz]; simp
    rw [hsub, ← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro d _
    ring
  have hval : (coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1)))) = 0 ∨
      ((3 * r : ℕ) : ℤ) ≤ padicValRat p (coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1)))) := by
    rw [hX]
    apply A727A.valGE_sum
    intro j _
    obtain ⟨z, hz⟩ := hint n (n - j)
    rw [hz]
    refine A727A.valGE_mono (l := 0 + 3 * (r : ℤ)) (by push_cast; omega) (A727A.valGE_mul (A727A.valGE_int (p := p) z) ?_)
    apply A727A.valGE_sum
    intro d _
    apply term_bound hp7 _ d n r
    · intro hd; subst hd; exact h0 r j hr
    · intro hd1 hd2
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · exact h1 r j hr
      · exact h2 r j hr
    · intro hd3
      exact hhigh r hr d j hd3
  obtain ⟨z1, hz1⟩ := hint (n * p ^ r) (n * p ^ r)
  obtain ⟨z2, hz2⟩ := hint (n * p ^ (r - 1)) (n * p ^ (r - 1))
  have hzz : coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1))) = ((z1 - z2 : ℤ) : ℚ) := by
    rw [hz1, hz2]; push_cast; ring
  exact A727C3.int_of_pdiv hp (z1 - z2) hzz (pdiv_of_valGE hval)

end Assembly

end A727H3B

namespace OMA.R_oeis_a362727_R1_H3_R1

/-- (The parent's H1, restated.) Seed congruence for c = A208675 (alternating form of the statement): mod p^(3s) for p >= 7,
and the Gauss congruence mod p^s for p = 3, 5. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      (∑ i ∈ Finset.range (m * p ^ s), (-1 : ℤ) ^ i * (((m * p ^ s) - 1).choose i : ℤ) * ((2 * (m * p ^ s) - i - 1).choose ((m * p ^ s) - i) : ℤ) ^ 2) - (∑ i ∈ Finset.range (m * p ^ (s - 1)), (-1 : ℤ) ^ i * (((m * p ^ (s - 1)) - 1).choose i : ℤ) * ((2 * (m * p ^ (s - 1)) - i - 1).choose ((m * p ^ (s - 1)) - i) : ℤ) ^ 2)

/-- (The parent's H2, restated.) The residue S_p = Sum_{s=1}^{p-1} c(s) c(p-s) / s^2 vanishes mod p for p >= 7. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    (∑ s ∈ Finset.Ico 1 p, (((∑ i ∈ Finset.range s, (-1 : ℤ) ^ i * (((s) - 1).choose i : ℤ) * ((2 * (s) - i - 1).choose ((s) - i) : ℤ) ^ 2) * (∑ i ∈ Finset.range (p - s), (-1 : ℤ) ^ i * (((p - s) - 1).choose i : ℤ) * ((2 * (p - s) - i - 1).choose ((p - s) - i) : ℤ) ^ 2) : ℤ) : ZMod p) * ((s : ZMod p) ^ 2)⁻¹) = 0

/-- The quadratic moment at deep levels for the odd log: with A the alternating sum of the statement,
l(i) = 2 A(i)/i for odd i (0 for even i) and T_q = Sum_i (q l(i) - [q | i] l(i/q)) x^i, the coefficient
of x^(q j) in T_q^2 moves by p^(3r) (up to a p-adic unit) from q = p^(r-1) to q = p^r.
(For odd j both coefficients vanish, T_q being odd.) -/
def H3 : Prop :=
  ∀ A : ℕ → ℤ, (∀ k, A k = (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (((k) - 1).choose i : ℤ) * ((2 * (k) - i - 1).choose ((k) - i) : ℤ) ^ 2)) →
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ r j : ℕ, 2 ≤ r → 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
    PowerSeries.coeff (p ^ r * j) ((PowerSeries.mk fun i : ℕ => ((p ^ r : ℕ) : ℚ) *
        (if i % 2 = 1 then 2 * (A i : ℚ) / (i : ℚ) else 0) - if p ^ r ∣ i then
        (if (i / p ^ r) % 2 = 1 then 2 * (A (i / p ^ r) : ℚ) / ((i / p ^ r : ℕ) : ℚ) else 0) else 0) ^ 2) -
      PowerSeries.coeff (p ^ (r - 1) * j) ((PowerSeries.mk fun i : ℕ => ((p ^ (r - 1) : ℕ) : ℚ) *
        (if i % 2 = 1 then 2 * (A i : ℚ) / (i : ℚ) else 0) - if p ^ (r - 1) ∣ i then
        (if (i / p ^ (r - 1)) % 2 = 1 then 2 * (A (i / p ^ (r - 1)) : ℚ) / ((i / p ^ (r - 1) : ℕ) : ℚ) else 0) else 0) ^ 2) =
      (p : ℚ) ^ (3 * r) * u / v

theorem main : H1 → H2 → H3 → OMA.R_oeis_a362727_R1.H3 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold OMA.R_oeis_a362727_R1.H3
  intro p n r hp hp7 hn hr
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ, ∀ k, A k = (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (((k) - 1).choose i : ℤ) * ((2 * (k) - i - 1).choose ((k) - i) : ℤ) ^ 2) := ⟨_, fun k => rfl⟩
  have h1A : ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣ A (m * p ^ s) - A (m * p ^ (s - 1)) := by
    intro p hp hp3 m s hm hs
    rw [hA, hA]
    exact h1 p hp hp3 m s hm hs
  have : Fact p.Prime := ⟨hp⟩
  have h2A : (∑ s ∈ Finset.Ico 1 p, ((A s * A (p - s) : ℤ) : ZMod p) * ((s : ZMod p) ^ 2)⁻¹) = 0 := by
    simp only [hA]
    exact h2 p hp hp7
  have hS := A727D.S_of_H2 p h2A
  have hLuc := A727E.lucas_alt hp7 A hA
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ i, g i = if i % 2 = 1 then 2 * A i else 0 := ⟨_, fun _ => rfl⟩
  have hgq : ∀ i : ℕ, (g i : ℚ) / (i : ℚ) = if i % 2 = 1 then 2 * (A i : ℚ) / (i : ℚ) else 0 := by
    intro i
    rw [hg i]
    split_ifs <;> push_cast <;> simp
  have hgq' : ∀ i : ℕ, (g i : ℚ) / (i : ℚ) = if i % 2 = 1 then 2 * ((A (i - 1 + 1) : ℤ) : ℚ) / (i : ℚ) else 0 := by
    intro i
    rw [hgq i]
    split_ifs with h
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
    · rfl
  have hL : (PowerSeries.mk fun i : ℕ => (g i : ℚ) / (i : ℚ)) =
      PowerSeries.mk (fun i => if i % 2 = 1 then 2 * ((A (i - 1 + 1) : ℤ) : ℚ) / (i : ℚ) else 0) := by
    ext i
    simp only [PowerSeries.coeff_mk, hgq']
  have ha : ∀ m, OMA.S_oeis_a362727.a m = PowerSeries.coeff m (((PowerSeries.exp ℚ).subst
      (PowerSeries.mk fun i : ℕ => (g i : ℚ) / (i : ℚ))) ^ m) := by
    intro m
    rw [A727F.bridge A hA m, hL]
  have hp2 : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hseed := A727D.seed_of_H1 h1A p hp hp7
  have hs : ∀ m s : ℕ, 0 < m → 0 < s → (p : ℤ) ^ (3 * s) ∣ g (m * p ^ s) - g (m * p ^ (s - 1)) := by
    intro m s hm hs
    have hpar : (m * p ^ s) % 2 = (m * p ^ (s - 1)) % 2 := by
      have e : m * p ^ s = m * p ^ (s - 1) * p := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hs]
      rw [e, Nat.mul_mod, hp2, mul_one, Nat.mod_mod]
    have hpos : 0 < p ^ (s - 1) := pow_pos hp.pos _
    have hpos' : 0 < p ^ s := pow_pos hp.pos _
    have e1 : m * p ^ s - 1 + 1 = m * p ^ s := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have e2 : m * p ^ (s - 1) - 1 + 1 = m * p ^ (s - 1) := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have hsd := hseed m s hm hs
    rw [e1, e2] at hsd
    rw [hg, hg, hpar]
    split_ifs
    · rw [← mul_sub]
      exact dvd_mul_of_dvd_right hsd _
    · simp
  rw [ha, ha]
  exact A727H3B.deep (p := p) hp7
    (fun q => PowerSeries.mk fun i : ℕ => (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (fun q i => PowerSeries.coeff_mk _ _)
    (PowerSeries.mk fun i : ℕ => if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (g i : ℚ) / (i : ℚ))
    (fun i => PowerSeries.coeff_mk _ _)
    hs
    (by
      intro n' k
      rw [hL]
      exact A727A.integral (c := fun k => A (k + 1)) (A727D.gauss_of_H1 h1A) n' k)
    (by
      intro h
      simp only [hgq']
      exact A727B.quad (c := fun k => A (k + 1)) p hp hp7 hS hLuc h)
    (by
      intro r' j hr' hj
      simp only [hgq]
      exact h3 A hA p hp hp7 r' j hr' hj)
    n r (by omega)

end OMA.R_oeis_a362727_R1_H3_R1
