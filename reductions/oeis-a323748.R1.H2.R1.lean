import OMAReductions.R_oeis_a323748_R1
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

/-!
# The quartic and Gaussian-prime cases of the Zsigmondy equation

For the target x² + 1 = 2 y^m, reduce m to either four or an odd prime divisor.
In the odd case the normalized Gaussian factors are coprime, and their unit can
be absorbed into the odd power. The exponents three, five and seven are then settled
by explicit factorizations of the imaginary coefficient. This leaves the
quartic equation and a Gaussian coefficient theorem for primes at least eleven.

The Gaussian representation follows the approach of Liqun Tao, *A note on two
Diophantine equations* (2012), Theorem 5. We check the coprimality, unit absorption,
and low-exponent coefficient arguments here rather than assuming them.
-/

namespace OMA.R_oeis_a323748_R1_H2_R1

private theorem four_or_odd_prime_dvd (m : ℕ) (hm : 3 ≤ m) :
    4 ∣ m ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ m := by
  by_cases h4 : 4 ∣ m
  · exact Or.inl h4
  right
  by_cases h2 : 2 ∣ m
  · obtain ⟨n, hn⟩ := h2
    have hn2 : n ≠ 1 := by omega
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn2
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      obtain ⟨k, hk⟩ := hd
      exact h4 ⟨k, by omega⟩
    exact ⟨p, hp, hp.odd_of_ne_two hp2, hn ▸ dvd_mul_of_dvd_right hd 2⟩
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      exact h2 hd
    exact ⟨p, hp, hp.odd_of_ne_two hp2, hd⟩

private theorem raise_base_for_divisor (x y m n : ℕ) (hn : n ∣ m)
    (heq : x ^ 2 + 1 = 2 * y ^ m) :
    ∃ z : ℕ, x ^ 2 + 1 = 2 * z ^ n := by
  obtain ⟨q, rfl⟩ := hn
  exact ⟨y ^ q, by simpa only [← pow_mul, Nat.mul_comm q n] using heq⟩

private theorem gauss_rep (x y p : ℕ) (hp : Odd p)
    (h : x ^ 2 + 1 = 2 * y ^ p) :
    ∃ w : GaussianInt, (⟨1, 1⟩ : GaussianInt) * w ^ p = ⟨x, 1⟩ := by
  let D : GaussianInt := ⟨1, 1⟩
  let I : GaussianInt := ⟨0, 1⟩
  let C : GaussianInt := ⟨1, -1⟩
  have dc : D * C = 2 := by decide
  change ∃ w : GaussianInt, D * w ^ p = ⟨x, 1⟩
  have hxo : x % 2 = 1 := by
    have hrem := congrArg (· % 2) h
    rw [Nat.add_mod, Nat.pow_mod] at hrem
    have h0 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h0 with h0 | h0
    · simp [h0] at hrem
    · exact h0
  let a : ℤ := ((x : ℤ) + 1) / 2
  let b : ℤ := 1 - a
  let z : GaussianInt := ⟨a, b⟩
  have hs : a + b = 1 := by dsimp [b]; ring
  have hd : a - b = x := by dsimp [a, b]; omega
  have hz : D * z = ⟨x, 1⟩ := by
    apply Zsqrtd.ext
    · simpa [D, z, Zsqrtd.re_mul, sub_eq_add_neg, mul_comm] using hd
    · simpa [D, z, Zsqrtd.im_mul, add_comm] using hs
  have hnorm : z.norm = (y : ℤ) ^ p := by
    have hh : (x : ℤ) ^ 2 + 1 = 2 * (y : ℤ) ^ p := by exact_mod_cast h
    change a * a - (-1 : ℤ) * b * b = _
    have hd2 := congrArg (fun t : ℤ => t ^ 2) hd
    have hs2 := congrArg (fun t : ℤ => t ^ 2) hs
    nlinarith
  have hconj : z * star z = (y : GaussianInt) ^ p := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnorm]
    push_cast
    rfl
  have hbez : z + I * star z = D := by
    ext <;> simpa [z, I, D, Zsqrtd.re_mul, Zsqrtd.im_mul, add_comm] using hs
  have hk : 2 ∣ z.norm - 1 := by
    refine ⟨a * (a - 1), ?_⟩
    change a * a - (-1 : ℤ) * b * b - 1 = _
    dsimp [b]
    ring
  obtain ⟨k, hk⟩ := hk
  have htwo : C * z + (C * I) * star z = 2 := by
    rw [mul_assoc, ← mul_add, hbez, mul_comm C D, dc]
  have hcop : IsCoprime z (star z) := by
    refine ⟨star z - (k : GaussianInt) * C, -((k : GaussianInt) * (C * I)), ?_⟩
    calc
      _ = z * star z - (k : GaussianInt) * (C * z + (C * I) * star z) := by ring
      _ = 1 := by
        rw [htwo, ← Zsqrtd.norm_eq_mul_conj]
        have hk' : (z.norm : GaussianInt) - 1 = 2 * (k : GaussianInt) := by exact_mod_cast hk
        linear_combination hk'
  obtain ⟨v, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hconj
  have hu4 : (u : GaussianInt) ^ 4 = 1 := by
    have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) (u : GaussianInt)).2 u.isUnit
    generalize hv : (u : GaussianInt) = r at hn ⊢
    obtain ⟨c,d⟩ := r
    change c * c - (-1 : ℤ) * d * d = 1 at hn
    have hcL : -1 ≤ c := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hcU : c ≤ 1 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hdL : -1 ≤ d := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hdU : d ≤ 1 := by nlinarith [sq_nonneg c, sq_nonneg d]
    interval_cases c <;> interval_cases d <;> first | decide | norm_num at hn
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨q,hq⟩ := hp; omega
  have up : ((u : GaussianInt) ^ p) ^ p = u := by
    rw [← pow_mul]
    have hmod : (p * p) % 4 = 1 := by
      rw [Nat.mul_mod]
      rcases hp4 with h1 | h3
      · simp [h1]
      · simp [h3]
    have hpq := Nat.mod_add_div (p * p) 4
    rw [hmod] at hpq
    conv_lhs => rw [← hpq]
    simp [pow_add, pow_mul, hu4]
  refine ⟨v * (u : GaussianInt) ^ p, ?_⟩
  rw [mul_pow, up, hu, hz]

private theorem x_eq_one_of_gauss_norm_one (x p : ℕ) (w : GaussianInt)
    (hw : (⟨1, 1⟩ : GaussianInt) * w ^ p = ⟨x, 1⟩) (hn : w.norm = 1) : x = 1 := by
  have hh := congrArg Zsqrtd.norm hw
  have hpow : (w ^ p).norm = w.norm ^ p :=
    map_pow (Zsqrtd.normMonoidHom (d := -1)) w p
  rw [Zsqrtd.norm_mul, hpow, hn, one_pow, mul_one] at hh
  change (2 : ℤ) = (x : ℤ) * (x : ℤ) - -1 * 1 * 1 at hh
  have hcast : (x : ℤ) = 1 := by
    have hx : (0 : ℤ) ≤ x := by positivity
    nlinarith
  exact_mod_cast hcast

private theorem cubic (x : ℕ) (w : GaussianInt) (h : (⟨1, 1⟩ : GaussianInt) * w ^ 3 = ⟨x, 1⟩) : x = 1 := by
  apply x_eq_one_of_gauss_norm_one x 3 w h
  obtain ⟨a,b⟩ := w
  have hi := congrArg Zsqrtd.im h
  have hprod : (a - b) * (a ^ 2 + 4 * a * b + b ^ 2) = 1 := by
    have ht : ((⟨1, 1⟩ : GaussianInt) * (⟨a,b⟩ : GaussianInt) ^ 3).im = (a - b) * (a ^ 2 + 4 * a * b + b ^ 2) := by
      simp [pow_succ, Zsqrtd.im_mul, Zsqrtd.re_mul]
      ring
    rw [← ht]
    exact hi
  have hadd : a ^ 2 + 4 * a * b + b ^ 2 = (a - b) ^ 2 + 6 * (a * b) := by ring
  rw [hadd] at hprod
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with ⟨hab,hq⟩ | ⟨hab,hq⟩
  · rw [hab] at hq
    norm_num at hq
    change a * a - -1 * b * b = 1
    have hsq := congrArg (fun t : ℤ => t ^ 2) hab
    nlinarith
  · rw [hab] at hq
    norm_num at hq
    omega

private theorem fifth_norm (w : GaussianInt)
    (hi : ((⟨1, 1⟩ : GaussianInt) * w ^ 5).im = 1) : w.norm = 1 := by
  obtain ⟨a, b⟩ := w
  have hf : ((⟨1, 1⟩ : GaussianInt) * (⟨a,b⟩ : GaussianInt) ^ 5).im =
      (a + b) * ((a + b) ^ 4 - 20 * (a * b) ^ 2) := by
    simp [pow_succ, Zsqrtd.im_mul, Zsqrtd.re_mul]
    ring
  rw [hf] at hi
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hi with ⟨hab, hq⟩ | ⟨hab, hq⟩
  · rw [hab] at hq
    norm_num at hq
    change a * a - (-1 : ℤ) * b * b = 1
    rcases hq with ha | hb
    · have hb : b = 1 := by omega
      norm_num [ha, hb]
    · have ha : a = 1 := by omega
      norm_num [ha, hb]
  · rw [hab] at hq
    norm_num at hq
    omega

private theorem seventh_norm (w : GaussianInt)
    (hi : ((⟨1, 1⟩ : GaussianInt) * w ^ 7).im = 1) : w.norm = 1 := by
  obtain ⟨a, b⟩ := w
  let t := a * b
  have hf : ((⟨1, 1⟩ : GaussianInt) * (⟨a,b⟩ : GaussianInt) ^ 7).im =
      (a - b) * ((a - b) ^ 6 + (a - b) ^ 4 * (14 * t) +
        (a - b) ^ 2 * (28 * t ^ 2) - 56 * t ^ 3) := by
    simp [pow_succ, Zsqrtd.im_mul, Zsqrtd.re_mul, t]
    ring
  rw [hf] at hi
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hi with ⟨hab, hq⟩ | ⟨hab, hq⟩
  · rw [hab] at hq
    norm_num only [one_pow, one_mul] at hq
    have hprod : t * (1 + 2 * t - 4 * t ^ 2) = 0 := by linarith only [hq,
      (show t * (1 + 2 * t - 4 * t ^ 2) = t + 2 * t ^ 2 - 4 * t ^ 3 by ring)]
    have ht : t = 0 := by
      rcases mul_eq_zero.mp hprod with ht | ht
      · exact ht
      · omega
    have ht' : a * b = 0 := ht
    have hsq := congrArg (fun x : ℤ => x ^ 2) hab
    change a * a - (-1 : ℤ) * b * b = 1
    nlinarith
  · rw [hab] at hq
    norm_num at hq
    omega

/-- Ljunggren's quartic case. -/
def H1 : Prop :=
  ∀ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 4 → x = 1 ∨ x = 239

/-- The remaining odd-prime case is a coefficient equation in the Gaussian integers.
The difficult hypothesis asserts that every such power has a unit base. -/
def H2 : Prop :=
  ∀ (p : ℕ) (w : GaussianInt), p.Prime → 11 ≤ p →
    ((⟨1, 1⟩ : GaussianInt) * w ^ p).im = 1 → w.norm = 1

theorem main : H1 → H2 → OMA.R_oeis_a323748_R1.H2 := by
  intro hquartic hgaussian x y m hm heq
  rcases four_or_odd_prime_dvd m hm with hfour | ⟨p, hp, hodd, hpdvd⟩
  · obtain ⟨z, hz⟩ := raise_base_for_divisor x y m 4 hfour heq
    exact hquartic x z hz
  · obtain ⟨z, hz⟩ := raise_base_for_divisor x y m p hpdvd heq
    obtain ⟨w, hw⟩ := gauss_rep x z p hodd hz
    refine Or.inl ?_
    by_cases hp3 : p = 3
    · subst p
      exact cubic x w hw
    · by_cases hp5 : p = 5
      · subst p
        apply x_eq_one_of_gauss_norm_one x 5 w hw
        exact fifth_norm w (congrArg Zsqrtd.im hw)
      · by_cases hp7 : p = 7
        · subst p
          apply x_eq_one_of_gauss_norm_one x 7 w hw
          exact seventh_norm w (congrArg Zsqrtd.im hw)
        · have hp11 : 11 ≤ p := by
            have h2 := hp.two_le
            have hmod := Nat.odd_iff.mp hodd
            by_contra! hlt
            interval_cases p <;> norm_num at *
          apply x_eq_one_of_gauss_norm_one x p w hw
          exact hgaussian p w hp hp11 (congrArg Zsqrtd.im hw)

end OMA.R_oeis_a323748_R1_H2_R1
