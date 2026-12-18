import FormalConjectures.Wikipedia.AgohGiuga

-- Problem: Agoh-Giuga conjecture — equivalence
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/AgohGiuga.lean:75 (declaration AgohGiuga.agoh_giuga.variants.equivalence)
-- First accepted proof by @ZenimXD.
-- Reference: Bernd C. Kellner, The Equivalence of Giuga’s and Agoh’s Conjectures (2004).

/-!
# Equivalence of Agoh's and Giuga's conjectures

We compare the two congruences for each natural number at least two.
-/

open Finset

namespace AgohGiuga

/-- By von Staudt–Clausen, the reduced denominator divides a primorial. -/
lemma squarefree_bernoulli_den (j : ℕ) : Squarefree (bernoulli j).den := by
  rcases eq_or_ne j 1 with rfl | hj
  · norm_num [bernoulli_one]
    exact Nat.squarefree_two
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | h
  · rw [show j = 2 * k by omega]
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    apply (squarefree_primorial (2 * k + 1)).squarefree_of_dvd
    rw [← sub_eq_of_eq_add hz, Rat.intCast_sub_den]
    refine (Rat.den_sum_dvd_lcm_den _ _).trans (lcm_dvd fun p hp => ?_)
    obtain ⟨hlt, hprime, _⟩ := mem_filter.mp hp
    simpa [hprime.ne_zero] using
      hprime.dvd_primorial_iff.mpr (Nat.le_of_lt_succ (mem_range.mp hlt))
  · simp [bernoulli_eq_zero_of_odd h (by have := h.pos; omega)]

lemma coprime_den_natCast_mul {n : ℕ} (hn : n ≠ 0) (q : ℚ) (hq : Squarefree q.den) :
    n.Coprime ((n : ℚ) * q).den := by
  simpa [Rat.mul_den, Int.natAbs_mul, q.reduced.gcd_mul_right_cancel, Nat.gcd_comm n q.den] using
    (Nat.coprime_div_gcd_of_squarefree (n := n) hq hn).symm

lemma dvd_of_coprime_fraction_den {a : ℤ} {n d : ℕ} (hd : d ≠ 0)
    (hnd : n ∣ d) (hc : n.Coprime ((a : ℚ) / d).den) : (n : ℤ) ∣ a := by
  obtain ⟨c, ha, he⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den a
    (Int.natCast_ne_zero.mpr hd)
  have h := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.cast_natCast] at h
  rw [h] at hnd
  rw [ha]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (hc.dvd_mul_right.mp hnd)) _

lemma giuga_fraction_iff {n a : ℕ} (hn : n ≠ 0) :
    n ∣ a ↔ n.Coprime ((a : ℚ) / n).den := by
  rw [← Rat.den_div_natCast_eq_one_iff a n hn, Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_eq_right (Int.natCast_dvd_natCast.mp (by
      simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd a n))]

/-- Write the shifted Bernoulli number over the common denominator n * q.den. -/
lemma agoh_fraction_iff {n : ℕ} (hn : n ≠ 0) (q : ℚ) (hq : Squarefree q.den) :
    ((n : ℤ) ^ 2 ∣ (n : ℤ) * q.num + q.den) ↔ n.Coprime (q + 1 / (n : ℚ)).den := by
  let a : ℤ := (n : ℤ) * q.num + q.den
  have he : q + 1 / (n : ℚ) = (a : ℚ) / ((n * q.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast [a]
    field_simp
  constructor
  · intro h
    have hnd : (n : ℤ) ∣ (q.den : ℤ) := (dvd_add_right (dvd_mul_right _ _)).mp
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h)
    obtain ⟨d, hd⟩ := Int.natCast_dvd_natCast.mp hnd
    obtain ⟨k, hk⟩ := h
    have hk' : a = _ := hk
    rw [he, hk']
    have heq : ((↑((n : ℤ) ^ 2 * k) : ℚ) / ↑(n * q.den)) = (k : ℚ) / d := by
      push_cast [hd]
      field_simp [hn]
    rw [heq]
    exact (Nat.coprime_of_squarefree_mul (hd ▸ hq)).of_dvd_right
      (Int.natCast_dvd_natCast.mp (by simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd k d))
  · intro h
    have hd : n ∣ q.den := h.dvd_mul_left.mp (by
      simpa [hn] using Rat.sub_den_dvd (q + 1 / (n : ℚ)) q)
    rw [he] at h
    exact_mod_cast dvd_of_coprime_fraction_den (a := a) (mul_ne_zero hn q.den_nz)
      (by simpa [pow_two] using mul_dvd_mul (dvd_refl n) hd) (h.pow_left 2)

abbrev powerSum (n : ℕ) : ℕ :=
  ∑ j ∈ Ioo 0 n, j ^ (n - 1)

/-- Reflecting j to n − j negates the power sum when n − 1 is odd. -/
lemma even_power_sum_exclusion {n : ℕ} (hn : 2 < n) (hk : Odd (n - 1)) :
    ¬ n ∣ 1 + powerSum n := by
  let f (j : ℕ) := (j : ZMod n) ^ (n - 1)
  have hf (j) (hj : j ∈ Ico 1 n) : f (n - j) = -f j := by
    simp [f, Nat.cast_sub (mem_Ico.mp hj).2.le, hk.neg_pow]
  have h : -(∑ j ∈ Ico 1 n, f j) = ∑ j ∈ Ico 1 n, f j := by
    simpa [sum_congr rfl hf] using sum_Ico_reflect f 1 (m := n) (n := n) (by omega)
  intro hd
  have hz : 1 + ∑ j ∈ Ico 1 n, f j = 0 := by
    simpa [f, powerSum, ← Ico_succ_left_eq_Ioo] using
      (ZMod.natCast_eq_zero_iff _ n).mpr hd
  exact Nat.not_dvd_of_pos_of_lt (by decide) hn ((ZMod.natCast_eq_zero_iff 2 n).mp
    (by linear_combination 2 * hz + h))

/-- When k is even, every lower term in the Faulhaber expansion has denominator coprime to k + 1. -/
lemma odd_power_sum_difference {k : ℕ} (hk : 0 < k) (he : Even k) :
    (k + 1).Coprime (((powerSum (k + 1) : ℚ) / (k + 1) - bernoulli k).den) := by
  have hcast : (powerSum (k + 1) : ℚ) = ∑ j ∈ range (k + 1), (j : ℚ) ^ k := by
    simp [powerSum, ← Ico_succ_left_eq_Ioo, sum_range_eq_add_Ico, hk.ne']
  have hq : (k + 1 : ℚ) ≠ 0 := by positivity
  rw [hcast, sum_range_pow, sum_div, sum_range_succ]
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one,
    Nat.cast_add, Nat.cast_one, mul_div_cancel_right₀ _ hq, add_sub_cancel_right]
  apply Nat.Coprime.of_dvd_right (Rat.den_sum_dvd_prod_den _ _)
  refine Nat.Coprime.prod_right fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show k + 1 - i = k - 1 - i + 1 + 1 by omega, pow_succ, pow_succ]
  simp only [← mul_assoc, mul_div_cancel_right₀ _ hq]
  cases h : k - 1 - i with
  | zero =>
    by_cases h1 : i = 1
    · have h2 : k = 2 := by omega
      subst k
      subst i
      norm_num [bernoulli_one, one_div, Rat.inv_ofNat_den, Nat.coprime_iff_gcd_eq_one]
    · have ho : Odd i := by
        obtain ⟨a, ha⟩ := he
        exact ⟨a - 1, by omega⟩
      simp [bernoulli_eq_zero_of_odd ho (by have := ho.pos; omega)]
  | succ j =>
    have hc := coprime_den_natCast_mul (by omega : k + 1 ≠ 0) _ (squarefree_bernoulli_den i)
    apply hc.of_dvd_right
    have hm (q : ℚ) (a : ℕ) : (q * a).den ∣ q.den := by simpa using Rat.mul_den_dvd q (a : ℚ)
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      hm (((k + 1 : ℕ) : ℚ) * bernoulli i)
        ((k + 1).choose i * (k + 1) ^ j)

lemma coprime_add_den_iff {n : ℕ} {a b : ℚ} (hb : n.Coprime b.den) :
    n.Coprime (a + b).den ↔ n.Coprime a.den := by
  constructor
  · intro h
    have hd := Rat.sub_den_dvd (a + b) b
    rw [add_sub_cancel_right] at hd
    exact (h.mul_right hb).of_dvd_right hd
  · intro h
    exact (h.mul_right hb).of_dvd_right (Rat.add_den_dvd a b)

lemma pointwise_equivalence (n : ℕ) (hn : 2 ≤ n) :
    (∃ k : ℤ, (n : ℤ) * (bernoulli' (n - 1)).num + (bernoulli' (n - 1)).den =
      k * (n : ℤ) ^ 2) ↔ n ∣ 1 + powerSum n := by
  rcases eq_or_ne n 2 with rfl | hn2
  · refine iff_of_true ⟨1, ?_⟩ ?_
    · rw [show (2 : ℕ) - 1 = 1 by decide, bernoulli'_one]
      norm_num [one_div, Rat.inv_ofNat_den, Rat.inv_ofNat_num]
    · have hs : Ioo (0 : ℕ) 2 = {1} := by decide
      simp [powerSum, hs]
  have hn0 : n ≠ 0 := by omega
  rw [← dvd_iff_exists_eq_mul_left, ← bernoulli_eq_bernoulli'_of_ne_one (by omega),
    agoh_fraction_iff hn0 _ (squarefree_bernoulli_den _)]
  rcases Nat.even_or_odd (n - 1) with he | ho
  · rw [giuga_fraction_iff hn0]
    have hR : n.Coprime (((powerSum n : ℚ) / n - bernoulli (n - 1)).den) := by
      have hs : n - 1 + 1 = n := by omega
      simpa only [← Nat.cast_add_one, hs] using
        (odd_power_sum_difference (by omega : 0 < n - 1) he)
    have hEq : ((1 + powerSum n : ℕ) : ℚ) / n =
        (bernoulli (n - 1) + 1 / (n : ℚ)) + ((powerSum n : ℚ) / n - bernoulli (n - 1)) := by
      push_cast
      ring
    rw [hEq, coprime_add_den_iff hR]
  · rw [bernoulli_eq_zero_of_odd ho (by omega), zero_add]
    have he : ((1 : ℚ) / n).den = n := by simp [hn0]
    rw [he]
    exact iff_of_false (by simp; omega) (even_power_sum_exclusion (by omega) ho)

end AgohGiuga

theorem OMA.solution : type_of% @AgohGiuga.agoh_giuga.variants.equivalence :=
  forall₂_congr fun n hn => iff_congr .rfl (AgohGiuga.pointwise_equivalence n hn)
