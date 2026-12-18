import OMAReductions.R_OeisA217703_conjecture_1_R2
import Mathlib

-- Reduction OeisA217703.conjecture_1.R2.H2.R2 of step OeisA217703.conjecture_1.R2.H2
-- Credit: @Genovia35

/-!
A root `1 - d` of `S_n` is confined to a thin set of pairs `(n, d)`.

New here:
* `no_root_of_big_prime_power`: if a prime power `p ^ e > n` divides `d > 0`, every term `k ≥ 1`
  of the closed form has `p`-adic valuation above that of `(n!)^2`, so `S_n (1 - d) ≠ 0`.
* `no_root_far_left`: for `x ≤ -(2n-1)^2` the values `(-1)^m S_m(x)` are positive for `m ≤ n`.

Taken from reductions/OeisA217703.conjecture_1.R2.H2.R1.lean (Source:
https://github.com/lefttosolve2/open-math-agents/pull/188955), where they are private: the closed form (`eval_S0` to `closed_form`) and the
2-adic and mod 3 facts (`P_odd` to `root_shape`), which force `n` odd, `4 ∣ 1 - d`,
`v_2(1 - d) > v_2(n - 1)` and `d % 3 ≠ 2` at a root.

H1 and H2 below are the two ranges of `d` left once all of these are combined; unlike that
file's hypotheses they are statements about integers only, with `d < (2n-1)^2`.
-/

namespace OMA.R_OeisA217703_conjecture_1_R2_H2_R2

open Polynomial OeisA217703 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/188955 (reductions/OeisA217703.conjecture_1.R2.H2.R1.lean), closed form
private lemma eval_S0 (x : ℤ) : (polyS 0).eval x = 1 := by simp [polyS]

private lemma eval_S1 (x : ℤ) : (polyS 1).eval x = x := by simp [polyS]

private lemma eval_rec (k : ℕ) (x : ℤ) :
    (polyS (k + 2)).eval x =
      (x + 2 * ((k : ℤ) + 1) * ((k : ℤ) + 1 + 1)) * (polyS (k + 1)).eval x -
        ((k : ℤ) + 1) ^ 4 * (polyS k).eval x := by
  rw [polyS]; simp

private lemma coeff_eq_zero {n k : ℕ} (h : n < k) :
    (-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 3 * ((n - k).factorial : ℤ) ^ 2 = 0 := by
  simp [Nat.choose_eq_zero_of_lt h]

private lemma key_coeff (n k : ℕ) :
    ((-1 : ℤ) ^ (k + 1) * ((n + 2).choose (k + 1) : ℤ) ^ 3 * ((n + 2 - (k + 1)).factorial : ℤ) ^ 2) -
      (1 + ((k : ℤ) + 1) + ((k : ℤ) + 1) ^ 2 + 2 * ((n : ℤ) + 1) * ((n : ℤ) + 2)) *
        ((-1 : ℤ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℤ) ^ 3 * ((n + 1 - (k + 1)).factorial : ℤ) ^ 2) +
      ((n : ℤ) + 1) ^ 4 *
        ((-1 : ℤ) ^ (k + 1) * (n.choose (k + 1) : ℤ) ^ 3 * ((n - (k + 1)).factorial : ℤ) ^ 2) +
      ((-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) ^ 3 * ((n + 1 - k).factorial : ℤ) ^ 2) = 0 := by
  rcases lt_trichotomy (k + 1) (n + 1) with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
    rw [show k + 1 + m + 2 - (k + 1) = m + 2 by omega,
      show k + 1 + m + 1 - (k + 1) = m + 1 by omega,
      show k + 1 + m - (k + 1) = m by omega,
      show k + 1 + m + 1 - k = m + 2 by omega]
    have h1 : ((k + 1 + m + 2).choose (k + 1) : ℚ) =
        (k + m + 3) * (k + m + 2) * (k + m + 1).factorial /
          ((k + 1) * k.factorial * ((m + 2) * (m + 1) * m.factorial)) := by
      rw [Nat.cast_choose ℚ (by omega), show k + 1 + m + 2 - (k + 1) = m + 2 by omega,
        show k + 1 + m + 2 = (k + m + 1) + 1 + 1 by omega]
      simp only [Nat.factorial_succ]; push_cast; ring
    have h2 : ((k + 1 + m + 1).choose (k + 1) : ℚ) =
        (k + m + 2) * (k + m + 1).factorial /
          ((k + 1) * k.factorial * ((m + 1) * m.factorial)) := by
      rw [Nat.cast_choose ℚ (by omega), show k + 1 + m + 1 - (k + 1) = m + 1 by omega,
        show k + 1 + m + 1 = (k + m + 1) + 1 by omega]
      simp only [Nat.factorial_succ]; push_cast; ring
    have h3 : ((k + 1 + m).choose (k + 1) : ℚ) =
        (k + m + 1).factorial / ((k + 1) * k.factorial * m.factorial) := by
      rw [Nat.cast_choose ℚ (by omega), show k + 1 + m - (k + 1) = m by omega,
        show k + 1 + m = k + m + 1 by omega]
      simp only [Nat.factorial_succ]; push_cast; ring
    have h4 : ((k + 1 + m + 1).choose k : ℚ) =
        (k + m + 2) * (k + m + 1).factorial /
          (k.factorial * ((m + 2) * (m + 1) * m.factorial)) := by
      rw [Nat.cast_choose ℚ (by omega), show k + 1 + m + 1 - k = m + 2 by omega,
        show k + 1 + m + 1 = (k + m + 1) + 1 by omega]
      simp only [Nat.factorial_succ]; push_cast; ring
    have hq : ((-1 : ℤ) ^ (k + 1) * ((k + 1 + m + 2).choose (k + 1) : ℤ) ^ 3 * ((m + 2).factorial : ℤ) ^ 2 -
        (1 + ((k : ℤ) + 1) + ((k : ℤ) + 1) ^ 2 +
            2 * (((k + 1 + m : ℕ) : ℤ) + 1) * (((k + 1 + m : ℕ) : ℤ) + 2)) *
          ((-1) ^ (k + 1) * ((k + 1 + m + 1).choose (k + 1) : ℤ) ^ 3 * ((m + 1).factorial : ℤ) ^ 2) +
        (((k + 1 + m : ℕ) : ℤ) + 1) ^ 4 *
          ((-1) ^ (k + 1) * ((k + 1 + m).choose (k + 1) : ℤ) ^ 3 * (m.factorial : ℤ) ^ 2) +
        (-1) ^ k * ((k + 1 + m + 1).choose k : ℤ) ^ 3 * ((m + 2).factorial : ℤ) ^ 2 : ℚ) = 0 := by
      push_cast
      rw [h1, h2, h3, h4]
      simp only [Nat.factorial_succ]
      push_cast
      have hk : (k.factorial : ℚ) ≠ 0 := by positivity
      have hm : (m.factorial : ℚ) ≠ 0 := by positivity
      field_simp
      ring
    exact_mod_cast hq
  · obtain rfl : k = n := by omega
    rw [coeff_eq_zero (show k < k + 1 by omega)]
    simp only [mul_zero, add_zero]
    rw [show k + 2 - (k + 1) = 1 by omega, show k + 1 - (k + 1) = 0 by omega,
      show k + 1 - k = 1 by omega, Nat.choose_self, Nat.choose_succ_self_right,
      show k + 2 = (k + 1) + 1 by omega, Nat.choose_succ_self_right]
    push_cast; ring
  · rcases Nat.lt_or_ge k (n + 2) with h' | h'
    · obtain rfl : k = n + 1 := by omega
      rw [coeff_eq_zero (show n + 1 < n + 1 + 1 by omega),
        coeff_eq_zero (show n < n + 1 + 1 by omega)]
      simp only [mul_zero, add_zero, Nat.choose_self, Nat.sub_self]
      push_cast; ring
    · rw [coeff_eq_zero (show n + 2 < k + 1 by omega),
        coeff_eq_zero (show n + 1 < k + 1 by omega),
        coeff_eq_zero (show n < k + 1 by omega),
        coeff_eq_zero (show n + 1 < k by omega)]
      ring

private lemma closed_form (n : ℕ) (d : ℤ) :
    (polyS n).eval (1 - d) =
      ∑ k ∈ range (n + 1),
        ((-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 3 * ((n - k).factorial : ℤ) ^ 2) *
          ∏ j ∈ range k, ((j : ℤ) ^ 2 + j + d) := by
  let c : ℕ → ℕ → ℤ := fun r k => (-1 : ℤ) ^ k * (r.choose k : ℤ) ^ 3 * ((r - k).factorial : ℤ) ^ 2
  let P : ℕ → ℤ := fun k => ∏ j ∈ range k, ((j : ℤ) ^ 2 + j + d)
  let CF : ℕ → ℤ := fun r => ∑ k ∈ range (r + 1), c r k * P k
  have hP_succ : ∀ k : ℕ, P (k + 1) = P k * ((k : ℤ) ^ 2 + k + d) := fun k => by
    simp [P, prod_range_succ]
  have hCF_ext : ∀ (r N : ℕ), r + 1 ≤ N → ∑ k ∈ range N, c r k * P k = CF r := by
    intro r N h
    symm
    apply sum_subset (range_subset_range.mpr h)
    intro k _ hk
    rw [mem_range, not_lt] at hk
    rw [show c r k = 0 from coeff_eq_zero (by omega), zero_mul]
  have hCF_rec : ∀ m : ℕ,
      CF (m + 2) = ((1 - d) + 2 * ((m : ℤ) + 1) * ((m : ℤ) + 1 + 1)) * CF (m + 1) -
        ((m : ℤ) + 1) ^ 4 * CF m := by
    intro m
    let g : ℕ → ℤ := fun k =>
      c (m + 2) k - (1 + (k : ℤ) + (k : ℤ) ^ 2 + 2 * ((m : ℤ) + 1) * ((m : ℤ) + 2)) * c (m + 1) k +
        ((m : ℤ) + 1) ^ 4 * c m k
    have hg0 : g 0 = 0 := by
      simp only [g, c, pow_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.factorial_succ]
      push_cast; ring
    rw [← hCF_ext (m + 1) (m + 3) (by omega), ← hCF_ext m (m + 3) (by omega)]
    change ∑ k ∈ range (m + 2 + 1), c (m + 2) k * P k =
      ((1 - d) + 2 * ((m : ℤ) + 1) * ((m : ℤ) + 1 + 1)) * (∑ k ∈ range (m + 3), c (m + 1) k * P k) -
        ((m : ℤ) + 1) ^ 4 * (∑ k ∈ range (m + 3), c m k * P k)
    rw [mul_sum, mul_sum, ← sub_eq_zero, ← sum_sub_distrib, ← sum_sub_distrib]
    have hterm : ∀ k ∈ range (m + 2 + 1), c (m + 2) k * P k -
        ((1 - d) + 2 * ((m : ℤ) + 1) * ((m : ℤ) + 1 + 1)) * (c (m + 1) k * P k) +
        ((m : ℤ) + 1) ^ 4 * (c m k * P k) = g k * P k + c (m + 1) k * P (k + 1) := by
      intro k _
      rw [hP_succ]; simp only [g]; ring
    have hs : ∑ k ∈ range (m + 2 + 1), (c (m + 2) k * P k -
        ((1 - d) + 2 * ((m : ℤ) + 1) * ((m : ℤ) + 1 + 1)) * (c (m + 1) k * P k) +
        ((m : ℤ) + 1) ^ 4 * (c m k * P k)) = 0 := by
      rw [sum_congr rfl hterm, sum_add_distrib, sum_range_succ',
        sum_range_succ (fun k => c (m + 1) k * P (k + 1)),
        show c (m + 1) (m + 2) = 0 from coeff_eq_zero (by omega), hg0, zero_mul, zero_mul,
        add_zero, add_zero, ← sum_add_distrib]
      apply sum_eq_zero
      intro k _
      have hk := key_coeff m k
      have hgk : g (k + 1) = -c (m + 1) k := by
        simp only [g, c]
        rw [Nat.cast_add, Nat.cast_one]
        linear_combination hk
      rw [hgk]; ring
    rw [← hs]
    apply sum_congr rfl
    intro k _
    ring
  change (polyS n).eval (1 - d) = CF n
  induction n using Nat.twoStepInduction with
  | zero => simp [eval_S0, CF, c, P]
  | one => simp [eval_S1, CF, c, P, sum_range_succ]; ring
  | more k ih₀ ih₁ => rw [eval_rec, ih₀, ih₁, hCF_rec]

/-! ### New: a prime power dividing `d` and exceeding `n` forbids a root at `1 - d` -/

private lemma val_lt_of_lt {p e x : ℕ} (hp : p.Prime) (hx : 0 < x) (hlt : x < p ^ e) :
    padicValNat p x < e := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hcon
  have hdvd : p ^ e ∣ x := (pow_dvd_pow p (not_lt.mp hcon)).trans pow_padicValNat_dvd
  exact absurd (Nat.le_of_dvd hx hdvd) (by omega)

private lemma val_step {p e D k : ℕ} (hp : p.Prime) (hD : 0 < D) (hdvd : p ^ e ∣ D)
    (hk : 1 ≤ k) (hk1 : k + 1 < p ^ e) :
    padicValNat p k + padicValNat p (k + 1) ≤ padicValNat p (k ^ 2 + k + D) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : padicValNat p (k * (k + 1)) = padicValNat p k + padicValNat p (k + 1) :=
    padicValNat.mul (by omega) (by omega)
  rw [← hmul]
  have hlt : padicValNat p (k * (k + 1)) < e := by
    rw [hmul]
    by_cases h1 : p ∣ k
    · have h2 : ¬ p ∣ k + 1 := by
        intro h
        have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h
        exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
      rw [padicValNat.eq_zero_of_not_dvd h2, add_zero]
      exact val_lt_of_lt hp (by omega) (by omega)
    · rw [padicValNat.eq_zero_of_not_dvd h1, zero_add]
      exact val_lt_of_lt hp (by omega) hk1
  have hd1 : p ^ padicValNat p (k * (k + 1)) ∣ k * (k + 1) := pow_padicValNat_dvd
  have hd2 : p ^ padicValNat p (k * (k + 1)) ∣ D := (pow_dvd_pow p hlt.le).trans hdvd
  have hsum : p ^ padicValNat p (k * (k + 1)) ∣ k ^ 2 + k + D := by
    have he : k ^ 2 + k + D = k * (k + 1) + D := by ring
    rw [he]
    exact dvd_add hd1 hd2
  exact (padicValNat_dvd_iff_le (Nat.add_pos_right _ hD).ne').mp hsum

private lemma prod_ne {D : ℕ} (hD : 0 < D) (k : ℕ) :
    (∏ j ∈ range k, (j ^ 2 + j + D)) ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => (Nat.add_pos_right _ hD).ne')

private lemma prod_val {p e D : ℕ} (hp : p.Prime) (hD : 0 < D) (hdvd : p ^ e ∣ D) :
    ∀ k : ℕ, 1 ≤ k → k < p ^ e →
      e + 2 * padicValNat p k.factorial ≤
        padicValNat p (∏ j ∈ range k, (j ^ 2 + j + D)) + padicValNat p k := by
  have : Fact p.Prime := ⟨hp⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    have h0 : e ≤ padicValNat p D := (padicValNat_dvd_iff_le hD.ne').mp hdvd
    simpa using h0
  | succ k hk ih =>
    intro hlt
    have ih' := ih (by omega)
    have hstep := val_step hp hD hdvd hk hlt
    rw [prod_range_succ, padicValNat.mul (prod_ne hD k) (Nat.add_pos_right _ hD).ne',
      Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero k)]
    omega

private lemma term_dvd {p e D n k : ℕ} (hp : p.Prime) (hD : 0 < D) (hdvd : p ^ e ∣ D)
    (hn : n < p ^ e) (hk : 1 ≤ k) (hkn : k ≤ n) :
    p ^ (padicValNat p (n.factorial ^ 2) + 1) ∣
      n.choose k ^ 3 * (n - k).factorial ^ 2 * ∏ j ∈ range k, (j ^ 2 + j + D) := by
  have : Fact p.Prime := ⟨hp⟩
  have hC : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have hF : (n - k).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hP := prod_ne hD k
  have hCF : n.choose k ^ 3 * (n - k).factorial ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hC) (pow_ne_zero _ hF)
  rw [padicValNat_dvd_iff_le (mul_ne_zero hCF hP)]
  rw [padicValNat.mul hCF hP, padicValNat.mul (pow_ne_zero _ hC) (pow_ne_zero _ hF),
    padicValNat.pow (n.choose k) 3, padicValNat.pow (n - k).factorial 2,
    padicValNat.pow n.factorial 2]
  have hv : padicValNat p n.factorial =
      padicValNat p (n.choose k) + padicValNat p k.factorial + padicValNat p (n - k).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hkn,
      padicValNat.mul (mul_ne_zero hC (Nat.factorial_ne_zero k)) hF,
      padicValNat.mul hC (Nat.factorial_ne_zero k)]
  have h1 := prod_val hp hD hdvd k hk (by omega)
  have hvk : padicValNat p k < e := val_lt_of_lt hp (by omega) (by omega)
  omega

/-- If a prime power `p ^ e > n` divides `d > 0`, then `S_n (1 - d) ≡ (n!)^2` modulo one more
power of `p` than divides `(n!)^2`, so `1 - d` is not a root. -/
theorem no_root_of_big_prime_power (n : ℕ) (d : ℤ) (hd : 0 < d) {p e : ℕ} (hp : p.Prime)
    (hpe : ((p : ℤ) ^ e) ∣ d) (hn : n < p ^ e) : (polyS n).eval (1 - d) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨D, rfl⟩ : ∃ D : ℕ, d = D := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hD : 0 < D := by exact_mod_cast hd
  have hdvd : p ^ e ∣ D := by exact_mod_cast hpe
  rw [closed_form]
  intro h0
  rw [sum_range_succ'] at h0
  set a := padicValNat p (n.factorial ^ 2) with ha
  have hmain : ((p ^ (a + 1) : ℕ) : ℤ) ∣ ∑ k ∈ range n,
      ((-1 : ℤ) ^ (k + 1) * (n.choose (k + 1) : ℤ) ^ 3 * ((n - (k + 1)).factorial : ℤ) ^ 2) *
        ∏ j ∈ range (k + 1), ((j : ℤ) ^ 2 + j + (D : ℤ)) := by
    apply dvd_sum
    intro k hk
    rw [mem_range] at hk
    have ht := term_dvd hp hD hdvd hn (show 1 ≤ k + 1 by omega) (show k + 1 ≤ n by omega)
    have hcast : ((-1 : ℤ) ^ (k + 1) * (n.choose (k + 1) : ℤ) ^ 3 *
        ((n - (k + 1)).factorial : ℤ) ^ 2) * ∏ j ∈ range (k + 1), ((j : ℤ) ^ 2 + j + (D : ℤ)) =
        (-1 : ℤ) ^ (k + 1) * ((n.choose (k + 1) ^ 3 * (n - (k + 1)).factorial ^ 2 *
          ∏ j ∈ range (k + 1), (j ^ 2 + j + D) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hcast]
    exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr ht) _
  have hzero : ((-1 : ℤ) ^ 0 * (n.choose 0 : ℤ) ^ 3 * ((n - 0).factorial : ℤ) ^ 2) *
      ∏ j ∈ range 0, ((j : ℤ) ^ 2 + j + (D : ℤ)) = ((n.factorial ^ 2 : ℕ) : ℤ) := by
    simp
  rw [hzero] at h0
  have hdv : ((p ^ (a + 1) : ℕ) : ℤ) ∣ ((n.factorial ^ 2 : ℕ) : ℤ) := by
    have he : ((n.factorial ^ 2 : ℕ) : ℤ) = -(∑ k ∈ range n,
        ((-1 : ℤ) ^ (k + 1) * (n.choose (k + 1) : ℤ) ^ 3 * ((n - (k + 1)).factorial : ℤ) ^ 2) *
          ∏ j ∈ range (k + 1), ((j : ℤ) ^ 2 + j + (D : ℤ))) := by linarith
    rw [he]
    exact (dvd_neg).mpr hmain
  have hnat : p ^ (a + 1) ∣ n.factorial ^ 2 := Int.natCast_dvd_natCast.mp hdv
  exact pow_succ_padicValNat_not_dvd (pow_ne_zero 2 (Nat.factorial_ne_zero n)) hnat

/-! ### New: no root at or to the left of `-(2n-1)^2` -/

/-- For `x ≤ -(2n-1)^2` the values `(-1)^m S_m(x)`, `m ≤ n`, are positive and grow by a factor
at least `m^2`, so `S_n(x) ≠ 0`. -/
theorem no_root_far_left (n : ℕ) (hn : 1 ≤ n) (x : ℤ) (hx : x ≤ -((2 * (n : ℤ) - 1) ^ 2)) :
    (polyS n).eval x ≠ 0 := by
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have key : ∀ m : ℕ, m + 1 ≤ n →
      0 < (-1 : ℤ) ^ m * (polyS m).eval x ∧
      0 < (-1 : ℤ) ^ (m + 1) * (polyS (m + 1)).eval x ∧
      ((m : ℤ) + 1) ^ 2 * ((-1 : ℤ) ^ m * (polyS m).eval x) ≤
        (-1 : ℤ) ^ (m + 1) * (polyS (m + 1)).eval x := by
    intro m
    induction m with
    | zero =>
      intro _
      have h1 : (1 : ℤ) ≤ (2 * (n : ℤ) - 1) ^ 2 := by nlinarith
      simp only [eval_S0, eval_S1, pow_zero, zero_add, pow_one, Nat.cast_zero]
      refine ⟨by norm_num, by linarith, by linarith⟩
    | succ m ih =>
      intro hm
      obtain ⟨h0, h1, h2⟩ := ih (by omega)
      have hmn : (m : ℤ) + 2 ≤ n := by exact_mod_cast hm
      have hm0 : (0 : ℤ) ≤ m := by positivity
      have hrec : (-1 : ℤ) ^ (m + 1 + 1) * (polyS (m + 1 + 1)).eval x =
          (-x - 2 * ((m : ℤ) + 1) * ((m : ℤ) + 2)) * ((-1 : ℤ) ^ (m + 1) * (polyS (m + 1)).eval x) -
            ((m : ℤ) + 1) ^ 4 * ((-1 : ℤ) ^ m * (polyS m).eval x) := by
        rw [eval_rec]; ring
      generalize (-1 : ℤ) ^ m * (polyS m).eval x = s0 at h0 h1 h2 hrec
      generalize (-1 : ℤ) ^ (m + 1) * (polyS (m + 1)).eval x = s1 at h1 h2 hrec
      have hxm : (2 * (m : ℤ) + 3) ^ 2 ≤ -x := by
        have h3 : 2 * (m : ℤ) + 3 ≤ 2 * (n : ℤ) - 1 := by linarith
        have h4 : (2 * (m : ℤ) + 3) ^ 2 ≤ (2 * (n : ℤ) - 1) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h3 2
        linarith
      have ha : ((m : ℤ) + 1) ^ 4 * s0 ≤ ((m : ℤ) + 1) ^ 2 * s1 := by
        have h5 : ((m : ℤ) + 1) ^ 2 * (((m : ℤ) + 1) ^ 2 * s0) ≤ ((m : ℤ) + 1) ^ 2 * s1 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      have hb : ((2 * (m : ℤ) + 3) ^ 2 - 2 * ((m : ℤ) + 1) * ((m : ℤ) + 2)) * s1 ≤
          (-x - 2 * ((m : ℤ) + 1) * ((m : ℤ) + 2)) * s1 :=
        mul_le_mul_of_nonneg_right (by linarith) h1.le
      have hge : ((m : ℤ) + 2) ^ 2 * s1 ≤ (-1 : ℤ) ^ (m + 1 + 1) * (polyS (m + 1 + 1)).eval x := by
        rw [hrec]; linarith
      have hpos : 0 < ((m : ℤ) + 2) ^ 2 * s1 := by positivity
      refine ⟨h1, by linarith, ?_⟩
      have hc : (((m + 1 : ℕ) : ℤ) + 1) ^ 2 = ((m : ℤ) + 2) ^ 2 := by push_cast; ring
      rw [hc]
      exact hge
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpos := (key m le_rfl).2.1
  intro h
  rw [h, mul_zero] at hpos
  exact lt_irrefl _ hpos

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/188955 (reductions/OeisA217703.conjecture_1.R2.H2.R1.lean)
/-! ### From reduction R2.H2.R1: 2-adic and mod 3 shape of a root -/

private lemma P_odd (d : ℤ) (hd : Odd d) (k : ℕ) :
    Odd (∏ j ∈ range k, ((j : ℤ) ^ 2 + j + d)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    apply ih.mul
    have : Even ((k : ℤ) ^ 2 + k) := by
      have := Int.even_mul_succ_self (k : ℤ)
      rw [show (k : ℤ) * (k + 1) = (k : ℤ) ^ 2 + k by ring] at this; exact this
    exact this.add_odd hd

private lemma padicValInt_two_pow_mul_odd (e : ℕ) (w : ℤ) (hw : Odd w) :
    (2 : ℤ) ^ e * w ≠ 0 ∧ padicValInt 2 ((2 : ℤ) ^ e * w) = e := by
  have hw0 : w ≠ 0 := by rintro rfl; exact absurd hw (by decide)
  have h2 : (2 : ℤ) ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨mul_ne_zero h2 hw0, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValInt.mul h2 hw0, show (2 : ℤ) ^ e = ((2 ^ e : ℕ) : ℤ) by push_cast; rfl,
    padicValInt.of_nat, padicValNat.prime_pow, padicValInt.eq_zero_of_not_dvd, add_zero]
  rintro ⟨t, ht⟩
  exact (Int.not_even_iff_odd.mpr hw) ⟨t, by push_cast at ht; omega⟩

private lemma eq_two_pow_mul_odd (x : ℤ) (hx : x ≠ 0) :
    ∃ u : ℤ, Odd u ∧ x = (2 : ℤ) ^ padicValInt 2 x * u := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := 2) x
  refine ⟨u, ?_, by simpa using hu⟩
  rcases Int.even_or_odd u with ⟨t, ht⟩ | h
  · exfalso
    have hd : ((2 : ℕ) : ℤ) ^ (padicValInt 2 x + 1) ∣ x := ⟨t, by
      push_cast at hu ⊢; linear_combination hu + (2 : ℤ) ^ padicValInt 2 x * ht⟩
    rcases (padicValInt_dvd_iff (p := 2) _ x).mp hd with h | h
    · exact hx h
    · omega
  · exact h

private lemma sq_dvd_coeff (m k : ℕ) (hk : k ≤ m) :
    ((m : ℤ) + 1) ^ 2 ∣
      ((-1 : ℤ) ^ k * ((m + 2).choose k : ℤ) ^ 3 * ((m + 2 - k).factorial : ℤ) ^ 2) := by
  have hfac : (m + 1) ∣ (m + 2).choose k * (m + 2 - k).factorial := by
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hk
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ m + 2 by omega)
    rw [Nat.factorial_succ, Nat.factorial_succ, hq] at h1
    have hpos : 0 < k.factorial := Nat.factorial_pos k
    refine ⟨(m + 2) * q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (m + 2).choose k * (m + 2 - k).factorial * k.factorial
        = (m + 2).choose k * k.factorial * (m + 2 - k).factorial := by ring
      _ = _ := by rw [h1]; ring
  obtain ⟨r, hr⟩ := hfac
  refine ⟨(-1) ^ k * ((m + 2).choose k : ℤ) * (r : ℤ) ^ 2, ?_⟩
  have : ((m + 2).choose k : ℤ) * ((m + 2 - k).factorial : ℤ) = ((m : ℤ) + 1) * r := by
    exact_mod_cast hr
  linear_combination ((-1) ^ k * ((m + 2).choose k : ℤ) *
    (((m + 2).choose k : ℤ) * ((m + 2 - k).factorial : ℤ) + ((m : ℤ) + 1) * r)) * this

private lemma theoremB (x₀ : ℤ) (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (hx : Even x₀) (hx0 : x₀ ≠ 0)
    (hv : padicValInt 2 x₀ ≤ padicValNat 2 (n - 1)) :
    (polyS n).eval x₀ ≠ 0 ∧ padicValInt 2 ((polyS n).eval x₀) = padicValInt 2 x₀ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set e := padicValInt 2 x₀ with he
  set j := padicValNat 2 (m + 2 - 1) with hj
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have h2j : (2 : ℤ) ^ j ∣ (m : ℤ) + 1 := by
    have := pow_padicValNat_dvd (p := 2) (n := m + 2 - 1)
    rw [← hj, hm1] at this; exact_mod_cast this
  have hj1 : 1 ≤ j := by
    rw [hj, hm1]; apply one_le_padicValNat_of_dvd (by omega)
    obtain ⟨r, hr⟩ := hn; exact ⟨r, by omega⟩
  have hmodd : Odd m := by
    obtain ⟨r, hr⟩ := hn; exact ⟨r - 1, by omega⟩
  have hd : Odd (1 - x₀) := by
    obtain ⟨t, ht⟩ := hx; exact ⟨-t, by omega⟩
  obtain ⟨u, hu, hxu⟩ := eq_two_pow_mul_odd x₀ hx0
  rw [← he] at hxu
  let c : ℕ → ℕ → ℤ := fun r k => (-1 : ℤ) ^ k * (r.choose k : ℤ) ^ 3 * ((r - k).factorial : ℤ) ^ 2
  let P : ℕ → ℤ := fun k => ∏ i ∈ range k, ((i : ℤ) ^ 2 + i + (1 - x₀))
  have hdiv : (2 : ℤ) ^ (e + 1) ∣ ((m : ℤ) + 1) ^ 2 := by
    calc (2 : ℤ) ^ (e + 1) ∣ (2 : ℤ) ^ (2 * j) := pow_dvd_pow _ (by omega)
      _ = ((2 : ℤ) ^ j) ^ 2 := by ring
      _ ∣ ((m : ℤ) + 1) ^ 2 := pow_dvd_pow_of_dvd h2j 2
  have hfront : (2 : ℤ) ^ (e + 1) ∣ ∑ k ∈ range (m + 1), c (m + 2) k * P k := by
    apply dvd_sum
    intro k hk
    rw [mem_range] at hk
    exact (hdiv.trans (sq_dvd_coeff m k (by omega))).mul_right _
  have hback : (2 : ℤ) ^ (e + 1) ∣ ((m : ℤ) + 1) * (((m : ℤ) + 2) ^ 2 + 1) := by
    have h2 : (2 : ℤ) ∣ ((m : ℤ) + 2) ^ 2 + 1 := by
      obtain ⟨r, hr⟩ := hmodd; exact ⟨2 * r ^ 2 + 6 * r + 5, by rw [hr]; push_cast; ring⟩
    calc (2 : ℤ) ^ (e + 1) ∣ (2 : ℤ) ^ (j + 1) := pow_dvd_pow _ (by omega)
      _ = (2 : ℤ) ^ j * 2 := pow_succ _ _
      _ ∣ _ := mul_dvd_mul h2j h2
  have hlast : c (m + 2) (m + 1) * P (m + 1) + c (m + 2) (m + 1 + 1) * P (m + 1 + 1) =
      P (m + 1) * (((m : ℤ) + 1) * (((m : ℤ) + 2) ^ 2 + 1) + x₀) := by
    have hs1 : (-1 : ℤ) ^ (m + 1) = 1 := (hmodd.add_one).neg_one_pow
    have hs2 : (-1 : ℤ) ^ (m + 1 + 1) = -1 := (hmodd.add_one.add_one).neg_one_pow
    have hPs : P (m + 1 + 1) = P (m + 1) * (((m + 1 : ℕ) : ℤ) ^ 2 + (m + 1 : ℕ) + (1 - x₀)) := by
      simp [P, prod_range_succ]
    simp only [c, hPs, hs1, hs2, Nat.choose_self,
      show m + 2 - (m + 1) = 1 by omega, show m + 2 - (m + 1 + 1) = 0 by omega,
      show m + 1 + 1 = m + 2 by omega, Nat.choose_succ_self_right]
    push_cast; ring
  obtain ⟨A, hA⟩ := hfront
  obtain ⟨B, hB⟩ := hback
  have hS : (polyS (m + 2)).eval x₀ = 2 ^ e * (P (m + 1) * u + 2 * (A + P (m + 1) * B)) := by
    have hcf := closed_form (m + 2) (1 - x₀)
    rw [show (1 : ℤ) - (1 - x₀) = x₀ by ring] at hcf
    change (polyS (m + 2)).eval x₀ = ∑ k ∈ range (m + 2 + 1), c (m + 2) k * P k at hcf
    rw [hcf, show m + 2 + 1 = m + 1 + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      add_assoc, hlast, hA, hB, hxu]
    ring
  rw [hS]
  apply padicValInt_two_pow_mul_odd
  exact ((P_odd _ hd _).mul hu).add_even (even_two_mul _)

private lemma hensel (a : ℤ) (ha : Even a) (N : ℕ) :
    ∃ w : ℕ, (2 : ℤ) ^ (N + 1) ∣ (w : ℤ) * (w + 1) - a := by
  induction N with
  | zero =>
    obtain ⟨t, ht⟩ := ha
    exact ⟨0, -t, by rw [ht]; ring⟩
  | succ N ih =>
    obtain ⟨w, t, ht⟩ := ih
    rcases Int.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨w, r, by rw [ht, hr, pow_succ]; ring⟩
    · refine ⟨w + 2 ^ (N + 1), r + w + 1 + 2 ^ N, ?_⟩
      push_cast
      have h := ht
      rw [hr] at h
      have e : ((w : ℤ) + 2 ^ (N + 1)) * ((w : ℤ) + 2 ^ (N + 1) + 1) - a =
          ((w : ℤ) * (w + 1) - a) + 2 ^ (N + 1) * (2 * w + 1) + 2 ^ (N + 1) * 2 ^ (N + 1) := by ring
      rw [e, h]; ring

private lemma descFactorial_cast (w k : ℕ) :
    ((w + k).descFactorial (2 * k) : ℤ) = ∏ j ∈ range k, (((w : ℤ) - j) * ((w : ℤ) + 1 + j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show w + (k + 1) = (w + k) + 1 by ring, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.succ_descFactorial_succ, Nat.descFactorial_succ, prod_range_succ]
    push_cast
    rw [ih]
    rcases Nat.lt_or_ge w k with h | h
    · have hz : ∏ j ∈ range k, (((w : ℤ) - j) * ((w : ℤ) + 1 + j)) = 0 :=
        prod_eq_zero (mem_range.mpr h) (by ring)
      rw [hz]; ring
    · rw [Nat.cast_sub (by omega)]; push_cast; ring

private lemma term_dvd_two (n k w : ℕ) (hk : 1 ≤ k) :
    2 * (n.factorial : ℤ) ^ 2 ∣
      ((-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 3 * ((n - k).factorial : ℤ) ^ 2) *
        ∏ j ∈ range k, ((j : ℤ) ^ 2 + j + -((w : ℤ) * (w + 1))) := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [coeff_eq_zero h, zero_mul]; exact dvd_zero _
  have hP : (∏ j ∈ range k, ((j : ℤ) ^ 2 + j + -((w : ℤ) * (w + 1)))) =
      (-1) ^ k * ((w + k).descFactorial (2 * k) : ℤ) := by
    rw [descFactorial_cast, show ((-1 : ℤ)) ^ k = ∏ _j ∈ range k, (-1 : ℤ) by simp, ← prod_mul_distrib]
    apply prod_congr rfl; intro j _; ring
  obtain ⟨E, hE⟩ := Nat.factorial_dvd_descFactorial (w + k) (2 * k)
  have h2k := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at h2k
  have hnk := Nat.choose_mul_factorial_mul_factorial h
  obtain ⟨t, ht⟩ := Nat.two_dvd_centralBinom_of_one_le (n := k) (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose] at ht
  refine ⟨(n.choose k : ℤ) * t * E, ?_⟩
  rw [hP, hE, ← h2k, ← hnk, ht]
  push_cast
  have hs : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  linear_combination
    ((n.choose k : ℤ) ^ 3 * ((n - k).factorial : ℤ) ^ 2 *
      (2 * t * (k.factorial : ℤ) * k.factorial) * E) * hs

private lemma theoremA (x₀ : ℤ) (hx : Odd x₀) (n : ℕ) :
    (polyS n).eval x₀ ≠ 0 ∧ padicValInt 2 ((polyS n).eval x₀) = 2 * padicValNat 2 n.factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 n.factorial with hv
  obtain ⟨w, hw⟩ := hensel (x₀ - 1) (by obtain ⟨t, ht⟩ := hx; exact ⟨t, by omega⟩) (2 * v)
  set y : ℤ := 1 + (w : ℤ) * (w + 1)
  obtain ⟨T, hT⟩ : ∃ T, (polyS n).eval y = (n.factorial : ℤ) ^ 2 * (1 + 2 * T) := by
    have hcf := closed_form n (-((w : ℤ) * (w + 1)))
    rw [show (1 : ℤ) - -((w : ℤ) * (w + 1)) = y by ring] at hcf
    rw [hcf, sum_range_succ']
    obtain ⟨T, hT⟩ := dvd_sum (fun k (_ : k ∈ range n) => term_dvd_two n (k + 1) w (by omega))
    refine ⟨T, ?_⟩
    rw [hT]; simp; ring
  have hxy : x₀ - y = -((w : ℤ) * (w + 1) - (x₀ - 1)) := by ring
  have h2 : (2 : ℤ) ^ (2 * v + 1) ∣ x₀ - y := by rw [hxy]; exact dvd_neg.mpr hw
  obtain ⟨s, hs⟩ := h2.trans (sub_dvd_eval_sub x₀ y (polyS n))
  obtain ⟨o, ho, hno⟩ := eq_two_pow_mul_odd (n.factorial : ℤ) (by positivity)
  rw [padicValInt.of_nat, ← hv] at hno
  have hS : (polyS n).eval x₀ = 2 ^ (2 * v) * (o ^ 2 * (1 + 2 * T) + 2 * s) := by
    linear_combination hs + hT + (1 + 2 * T) * ((n.factorial : ℤ) + 2 ^ v * o) * hno
  rw [hS]
  apply padicValInt_two_pow_mul_odd
  have h1 : Odd (1 + 2 * T) := by rw [add_comm]; exact odd_two_mul_add_one T
  exact (ho.pow.mul h1).add_even (even_two_mul _)

private lemma odd_eval_even (x : ℤ) (hx : Even x) (m : ℕ) : Odd ((polyS (2 * m)).eval x) := by
  induction m with
  | zero => simp [eval_S0]
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [h, eval_rec]
    apply Even.sub_odd
    · apply Even.mul_right
      exact hx.add ((even_two_mul _).mul_right _)
    · apply Odd.mul _ ih
      apply Odd.pow
      exact ⟨m, by push_cast; ring⟩

private lemma eval_zero_ne_zero (n : ℕ) (hn : 2 ≤ n) : (polyS n).eval 0 ≠ 0 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hodd := odd_eval_even 0 ⟨0, rfl⟩ m
    rw [← two_mul]
    intro h0
    rw [h0] at hodd
    exact absurd hodd (by decide)
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have heq : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
    rw [heq, eval_rec]
    obtain ⟨u, hu, hmu⟩ := eq_two_pow_mul_odd ((r : ℤ) + 1) (by omega)
    set k : ℕ := padicValInt 2 ((r : ℤ) + 1)
    have hodd_even : Odd ((polyS (2 * (r + 1))).eval 0) := odd_eval_even 0 ⟨0, rfl⟩ (r + 1)
    have hidx : (2 * r + 1) + 1 = 2 * (r + 1) := by omega
    rw [hidx]
    have hodd_2m1 : Odd (2 * ((r : ℤ) + 1) + 1) := odd_two_mul_add_one ((r : ℤ) + 1)
    have hrew : (0 + 2 * (((2 * r + 1 : ℕ) : ℤ) + 1) * (((2 * r + 1 : ℕ) : ℤ) + 1 + 1)) *
        (polyS (2 * (r + 1))).eval 0 -
        (((2 * r + 1 : ℕ) : ℤ) + 1) ^ 4 * (polyS (2 * r + 1)).eval 0 =
        (2 : ℤ) ^ (k + 2) *
          (u * (2 * ((r : ℤ) + 1) + 1) * (polyS (2 * (r + 1))).eval 0 -
            2 * ((2 : ℤ) ^ (3 * k + 1) * u ^ 4 * (polyS (2 * r + 1)).eval 0)) := by
      have h1 : (((2 * r + 1 : ℕ) : ℤ) + 1) = 2 * ((r : ℤ) + 1) := by push_cast; ring
      rw [h1]
      have hpow : (2 : ℤ) ^ (k + 2) * (2 * (2 : ℤ) ^ (3 * k + 1)) = 16 * ((2 : ℤ) ^ k) ^ 4 := by
        calc (2 : ℤ) ^ (k + 2) * (2 * (2 : ℤ) ^ (3 * k + 1))
            = (2 : ℤ) ^ (k + 2) * (2 : ℤ) ^ (3 * k + 2) := by rw [pow_succ]; ring
          _ = (2 : ℤ) ^ (4 * k + 4) := by rw [← pow_add]; congr 1; omega
          _ = ((2 : ℤ) ^ k) ^ 4 * (2 : ℤ) ^ 4 := by rw [pow_add, mul_comm 4 k, pow_mul]
          _ = 16 * ((2 : ℤ) ^ k) ^ 4 := by ring
      have hpow2 : (2 : ℤ) ^ (k + 2) = 4 * (2 : ℤ) ^ k := by
        rw [pow_add]; ring
      calc (0 + 2 * (2 * ((r : ℤ) + 1)) * (2 * ((r : ℤ) + 1) + 1)) * (polyS (2 * (r + 1))).eval 0 -
            (2 * ((r : ℤ) + 1)) ^ 4 * (polyS (2 * r + 1)).eval 0
          = 4 * ((r : ℤ) + 1) * (2 * ((r : ℤ) + 1) + 1) * (polyS (2 * (r + 1))).eval 0 -
            16 * ((r : ℤ) + 1) ^ 4 * (polyS (2 * r + 1)).eval 0 := by ring
        _ = 4 * ((2 : ℤ) ^ k * u) * (2 * ((r : ℤ) + 1) + 1) * (polyS (2 * (r + 1))).eval 0 -
            16 * ((2 : ℤ) ^ k * u) ^ 4 * (polyS (2 * r + 1)).eval 0 := by
              linear_combination (4 * (2 * ((r : ℤ) + 1) + 1) * (polyS (2 * (r + 1))).eval 0 -
                16 * (((r : ℤ) + 1) ^ 3 + ((r : ℤ) + 1) ^ 2 * ((2 : ℤ) ^ k * u) +
                  ((r : ℤ) + 1) * ((2 : ℤ) ^ k * u) ^ 2 + ((2 : ℤ) ^ k * u) ^ 3) *
                  (polyS (2 * r + 1)).eval 0) * hmu
        _ = (2 : ℤ) ^ (k + 2) *
              (u * (2 * ((r : ℤ) + 1) + 1) * (polyS (2 * (r + 1))).eval 0 -
                2 * ((2 : ℤ) ^ (3 * k + 1) * u ^ 4 * (polyS (2 * r + 1)).eval 0)) := by
              rw [mul_sub, ← mul_assoc, hpow2]
              linear_combination -(u ^ 4 * (polyS (2 * r + 1)).eval 0) * hpow
    rw [hrew]
    refine (padicValInt_two_pow_mul_odd (k + 2) _ ?_).1
    exact ((hu.mul hodd_2m1).mul hodd_even).sub_even (even_two_mul _)

private lemma eval_ne_zero_mod_three (x : ℤ) (hx : (x : ZMod 3) = 2) (n : ℕ) :
    ((((polyS n).eval x : ℤ)) : ZMod 3) ≠ 0 := by
  set s : ℕ → ZMod 3 := fun k => (((polyS k).eval x : ℤ) : ZMod 3) with hs
  have hrec : ∀ k : ℕ, s (k + 2) =
      (2 + 2 * ((k : ZMod 3) + 1) * ((k : ZMod 3) + 1 + 1)) * s (k + 1) -
        ((k : ZMod 3) + 1) ^ 4 * s k := by
    intro k; simp only [hs]; rw [eval_rec]; push_cast; rw [hx]
  have h30 : (3 : ZMod 3) = 0 := rfl
  have key : ∀ m : ℕ, s (3 * m) = 2 ^ m ∧ s (3 * m + 1) = 2 * 2 ^ m ∧
      s (3 * m + 2) = 2 * 2 ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [hs, eval_S0], by simp [hs, eval_S1, hx], ?_⟩
      rw [hrec]; simp [hs, eval_S0, eval_S1, hx]; decide
    | succ m ih =>
      obtain ⟨e0, e1, e2⟩ := ih
      have e3 : s (3 * m + 3) = 2 * 2 ^ m := by
        rw [hrec (3 * m + 1), e2, e1]; push_cast; rw [h30]
        have hc1 : (2 + 2 * (0 * (m : ZMod 3) + 1 + 1) * (0 * (m : ZMod 3) + 1 + 1 + 1) : ZMod 3) = 2 := by
          simp; decide
        have hc2 : ((0 * (m : ZMod 3) + 1 + 1 : ZMod 3) ^ 4) = 1 := by simp; decide
        rw [hc1, hc2]; ring
      have e4 : s (3 * m + 4) = 2 ^ m := by
        rw [hrec (3 * m + 2), e3, e2]; push_cast; rw [h30]
        have hc1 : (2 + 2 * (0 * (m : ZMod 3) + 2 + 1) * (0 * (m : ZMod 3) + 2 + 1 + 1) : ZMod 3) = 2 := by
          simp [show (2 + 1 : ZMod 3) = 0 from rfl]
        have hc2 : ((0 * (m : ZMod 3) + 2 + 1 : ZMod 3) ^ 4) = 0 := by
          simp [show (2 + 1 : ZMod 3) = 0 from rfl]
        rw [hc1, hc2]
        have h22 : (2 : ZMod 3) * 2 = 1 := by decide
        calc 2 * (2 * (2 : ZMod 3) ^ m) - 0 * (2 * (2 : ZMod 3) ^ m)
            = (2 * 2) * (2 : ZMod 3) ^ m := by ring
          _ = (2 : ZMod 3) ^ m := by rw [h22, one_mul]
      have e5 : s (3 * m + 5) = 2 ^ m := by
        rw [hrec (3 * m + 3), e4, e3]; push_cast; rw [h30]
        have hc1 : (2 + 2 * (0 * (m : ZMod 3) + 0 + 1) * (0 * (m : ZMod 3) + 0 + 1 + 1) : ZMod 3) = 0 := by
          simp; decide
        have hc2 : ((0 * (m : ZMod 3) + 0 + 1 : ZMod 3) ^ 4) = 1 := by simp
        rw [hc1, hc2]
        have hneg2 : -(2 : ZMod 3) = 1 := by decide
        calc 0 * (2 : ZMod 3) ^ m - 1 * (2 * (2 : ZMod 3) ^ m)
            = (-(2 : ZMod 3)) * (2 : ZMod 3) ^ m := by ring
          _ = (2 : ZMod 3) ^ m := by rw [hneg2, one_mul]
      have h22 : (2 : ZMod 3) * 2 = 1 := by decide
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (m + 1) = 3 * m + 3 by ring, e3, pow_succ]; ring
      · rw [show 3 * (m + 1) + 1 = 3 * m + 4 by ring, e4, pow_succ]
        calc (2 : ZMod 3) ^ m = 1 * (2 : ZMod 3) ^ m := (one_mul _).symm
          _ = (2 * 2) * (2 : ZMod 3) ^ m := by rw [h22]
          _ = 2 * ((2 : ZMod 3) ^ m * 2) := by ring
      · rw [show 3 * (m + 1) + 2 = 3 * m + 5 by ring, e5, pow_succ]
        calc (2 : ZMod 3) ^ m = 1 * (2 : ZMod 3) ^ m := (one_mul _).symm
          _ = (2 * 2) * (2 : ZMod 3) ^ m := by rw [h22]
          _ = 2 * ((2 : ZMod 3) ^ m * 2) := by ring
  have hpow : ∀ m : ℕ, (2 : ZMod 3) ^ m ≠ 0 := fun m => pow_ne_zero _ (by decide)
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  change s n ≠ 0
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  interval_cases r
  · rw [Nat.add_zero, (key m).1]; exact hpow m
  · rw [(key m).2.1]; exact mul_ne_zero h2 (hpow m)
  · rw [(key m).2.2]; exact mul_ne_zero h2 (hpow m)

private lemma root_shape (x₀ : ℤ) (n : ℕ) (h : (polyS n).eval x₀ = 0) : Odd n ∧ 4 ∣ x₀ := by
  rcases Int.even_or_odd x₀ with hx | hx
  swap
  · exact absurd h (theoremA x₀ hx n).1
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨m, rfl⟩ := hn
    have := odd_eval_even x₀ hx m
    rw [← two_mul] at h; rw [h] at this
    exact absurd this (by decide)
  refine ⟨hn, ?_⟩
  by_contra h4
  have hx0 : x₀ ≠ 0 := by rintro rfl; exact h4 (dvd_zero _)
  by_cases h1 : n = 1
  · subst h1; rw [eval_S1] at h; exact hx0 h
  have h3 : 3 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  have hv : padicValInt 2 x₀ ≤ 1 := by
    by_contra hv
    exact h4 (by
      have := (padicValInt_dvd_iff (p := 2) 2 x₀).mpr (Or.inr (by omega))
      simpa using this)
  have hv' : 1 ≤ padicValNat 2 (n - 1) := by
    apply one_le_padicValNat_of_dvd (by omega)
    obtain ⟨k, rfl⟩ := hn; exact ⟨k, by omega⟩
  exact (theoremB x₀ n hn h3 hx hx0 (by omega)).1 h

/-- No root in the window `1 - n ≤ x < 0`, for the pairs `(n, d)` that survive the 2-adic and
mod 3 tests. -/
def H1 : Prop :=
  ∀ (n : ℕ) (d : ℤ), 3 ≤ n → Odd n → 1 < d → d ≤ n → 4 ∣ d - 1 → d % 3 ≠ 2 →
    padicValNat 2 (n - 1) < padicValInt 2 (1 - d) →
    (polyS n).eval (1 - d) ≠ 0

/-- No root at `1 - d` for `n < d ≤ (2n-1)^2`, for the pairs `(n, d)` that survive the 2-adic and
mod 3 tests, when every prime power dividing `d` is at most `n` (so `d` divides `lcm(1..n)` and
has at least two prime factors). -/
def H2 : Prop :=
  ∀ (n : ℕ) (d : ℤ), 3 ≤ n → Odd n → (n : ℤ) < d → d ≤ (2 * (n : ℤ) - 1) ^ 2 →
    d ∣ (n.factorial : ℤ) ^ 2 → 4 ∣ d - 1 → d % 3 ≠ 2 →
    padicValNat 2 (n - 1) < padicValInt 2 (1 - d) →
    (∀ p e : ℕ, p.Prime → ((p : ℤ) ^ e ∣ d) → p ^ e ≤ n) →
    (polyS n).eval (1 - d) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA217703_conjecture_1_R2.H2 := by
  intro h1 h2 n d hn hd hdvd hroot
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℤ, x₀ = 1 - d := ⟨1 - d, rfl⟩
  rw [← hx₀] at hroot
  by_cases hx0 : x₀ = 0
  · rw [hx0] at hroot
    exact eval_zero_ne_zero n hn hroot
  obtain ⟨hodd, h4x⟩ := root_shape x₀ n hroot
  have h3 : 3 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
  have hx3 : x₀ % 3 ≠ 2 := by
    intro hx3
    have hx3z : (x₀ : ZMod 3) = 2 := by
      have hdecomp : x₀ = 3 * (x₀ / 3) + 2 := by omega
      rw [hdecomp]; push_cast
      simp [show (3 : ZMod 3) = 0 from rfl]
    have hne3 := eval_ne_zero_mod_three x₀ hx3z n
    rw [hroot] at hne3
    exact hne3 (by simp)
  have heven : Even x₀ := by
    obtain ⟨t, ht⟩ := h4x
    exact ⟨2 * t, by omega⟩
  have hval : padicValNat 2 (n - 1) < padicValInt 2 x₀ := by
    by_contra hcon
    exact (theoremB x₀ n hodd h3 heven hx0 (not_lt.mp hcon)).1 hroot
  have hd4 : (4 : ℤ) ∣ d - 1 := by omega
  have hd3 : d % 3 ≠ 2 := by omega
  have hd1 : 1 < d := by omega
  subst hx₀
  by_cases hsmall : d ≤ n
  · exact h1 n d h3 hodd hd1 hsmall hd4 hd3 hval hroot
  by_cases hbig : (2 * (n : ℤ) - 1) ^ 2 < d
  · exact no_root_far_left n (by omega) (1 - d) (by linarith) hroot
  by_cases hpp : ∀ p e : ℕ, p.Prime → ((p : ℤ) ^ e ∣ d) → p ^ e ≤ n
  · exact h2 n d h3 hodd (not_le.mp hsmall) (not_lt.mp hbig) hdvd hd4 hd3 hval hpp hroot
  · obtain ⟨p, hp1⟩ := not_forall.mp hpp
    obtain ⟨e, hp2⟩ := not_forall.mp hp1
    obtain ⟨hp, hp3⟩ := Classical.not_imp.mp hp2
    obtain ⟨hpe, hle⟩ := Classical.not_imp.mp hp3
    exact no_root_of_big_prime_power n d hd hp hpe (not_le.mp hle) hroot

end OMA.R_OeisA217703_conjecture_1_R2_H2_R2
