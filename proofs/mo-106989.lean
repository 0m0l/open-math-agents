import OMAStatements.S_mo_106989
import Mathlib

namespace OMA.P106989
open OMA.S_mo_106989

lemma sorted (p q r : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : q * r + p * r + p * q < p * q * r) : 42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  have hqr' : p * q * r = p * (q * r) := by ring
  rcases (show p = 1 ∨ p = 2 ∨ p = 3 ∨ 4 ≤ p by omega) with rfl | rfl | rfl | hp4
  · nlinarith
  · rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q by omega) with rfl | rfl | rfl | hq5
    · nlinarith
    · nlinarith
    · nlinarith
    · have := Nat.mul_le_mul_right r hq5
      nlinarith
  · rcases (show q = 3 ∨ 4 ≤ q by omega) with rfl | hq4
    · nlinarith
    · have := Nat.mul_le_mul_right r hq4
      nlinarith
  · have h1 := Nat.mul_le_mul_right r hpq
    have h2 : p * q ≤ q * r := by
      have := Nat.mul_le_mul_right q (hpq.trans hqr); linarith [mul_comm r q]
    have h3 := Nat.mul_le_mul_right (q * r) hp4
    rw [hqr']
    linarith

lemma key (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : q * r + p * r + p * q < p * q * r) : 42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  wlog hpq : p ≤ q generalizing p q
  · have e1 : q * p * r = p * q * r := by ring
    have e2 : p * r + q * r + q * p = q * r + p * r + p * q := by ring
    have := this q p hq hp (by linarith) (by omega)
    linarith
  rcases le_total q r with hqr | hrq
  · exact sorted p q r hp hpq hqr h
  rcases le_total p r with hpr | hrp
  · have e1 : p * r * q = p * q * r := by ring
    have e2 : r * q + p * q + p * r = q * r + p * r + p * q := by ring
    have := sorted p r q hp hpr hrq (by linarith)
    linarith
  · have e1 : r * p * q = p * q * r := by ring
    have e2 : p * q + r * q + r * p = q * r + p * r + p * q := by ring
    have := sorted r p q hr hrp hpq (by linarith)
    linarith

lemma rad_pow_le (x p : ℕ) (hx : 0 < x) (hp : 0 < p) : rad (x ^ p) ≤ x := by
  unfold rad
  rw [Nat.primeFactors_pow _ hp.ne']
  exact Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x)

lemma root_le (x p : ℕ) (Z : ℝ) (hp : 0 < p) (h : ((x ^ p : ℕ) : ℝ) ≤ Z) :
    (x : ℝ) ≤ Z ^ (1 / (p : ℝ)) := by
  have hx : (x : ℝ) = (((x : ℝ) ^ p) ^ (1 / (p : ℝ))) := by
    rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hp.ne']
  rw [hx]
  apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)

end OMA.P106989

open OMA.S_mo_106989 OMA.P106989 in
theorem OMA.solution : type_of% @OMA.S_mo_106989.main := by
  intro habc
  obtain ⟨K, hK, hKb⟩ := habc (1 / 84) (by norm_num)
  set b : ℝ := 43 / 3528 with hb
  refine ⟨⌈K ^ b⁻¹⌉₊, ?_⟩
  intro x y z p q r hx hy hz hp hq hr hcop heq hs
  -- the exponent bound
  have hs' : 1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) ≤ 41 / 42 := by
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hrr : (0 : ℝ) < r := by exact_mod_cast hr
    have hform : 1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) =
        ((q * r + p * r + p * q : ℕ) : ℝ) / ((p * q * r : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [hform] at hs ⊢
    have hpos : (0 : ℝ) < ((p * q * r : ℕ) : ℝ) := by positivity
    rw [div_lt_one hpos] at hs
    have hn : q * r + p * r + p * q < p * q * r := by exact_mod_cast hs
    have := key p q r hp hq hr hn
    rw [div_le_iff₀ hpos]
    have : (42 : ℝ) * ((q * r + p * r + p * q : ℕ) : ℝ) ≤ 41 * ((p * q * r : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  set Z : ℝ := ((z ^ r : ℕ) : ℝ) with hZ
  have hZ1 : 1 ≤ Z := by
    rw [hZ]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hZ0 : 0 < Z := by linarith
  have habc' := hKb (x ^ p) (y ^ q) (z ^ r) (by positivity) (by positivity) hcop heq
  have hrad : rad (x ^ p) * rad (y ^ q) * rad (z ^ r) ≤ x * y * z :=
    Nat.mul_le_mul (Nat.mul_le_mul (rad_pow_le x p (by omega) hp) (rad_pow_le y q (by omega) hq))
      (rad_pow_le z r (by omega) hr)
  have hxZ : (x : ℝ) ≤ Z ^ (1 / (p : ℝ)) := root_le x p Z hp (by
    rw [hZ]; exact_mod_cast (show x ^ p ≤ z ^ r by omega))
  have hyZ : (y : ℝ) ≤ Z ^ (1 / (q : ℝ)) := root_le y q Z hq (by
    rw [hZ]; exact_mod_cast (show y ^ q ≤ z ^ r by omega))
  have hzZ : (z : ℝ) ≤ Z ^ (1 / (r : ℝ)) := root_le z r Z hr le_rfl
  have hxyz : ((x * y * z : ℕ) : ℝ) ≤ Z ^ (41 / 42 : ℝ) := by
    push_cast
    calc (x : ℝ) * y * z ≤ Z ^ (1 / (p : ℝ)) * Z ^ (1 / (q : ℝ)) * Z ^ (1 / (r : ℝ)) := by
          gcongr
      _ = Z ^ (1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ)) := by
          rw [Real.rpow_add hZ0, Real.rpow_add hZ0]
      _ ≤ Z ^ (41 / 42 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 hs'
  have hmain : Z ≤ K * Z ^ ((41 / 42 : ℝ) * (1 + 1 / 84)) := by
    refine habc'.trans ?_
    gcongr
    calc (((rad (x ^ p) * rad (y ^ q) * rad (z ^ r) : ℕ) : ℝ)) ^ (1 + 1 / 84 : ℝ)
        ≤ ((x * y * z : ℕ) : ℝ) ^ (1 + 1 / 84 : ℝ) := by
          gcongr <;> exact_mod_cast hrad
      _ ≤ (Z ^ (41 / 42 : ℝ)) ^ (1 + 1 / 84 : ℝ) := by gcongr
      _ = Z ^ ((41 / 42 : ℝ) * (1 + 1 / 84)) := by rw [← Real.rpow_mul hZ0.le]
  have hsplit : Z = Z ^ ((41 / 42 : ℝ) * (1 + 1 / 84)) * Z ^ b := by
    rw [← Real.rpow_add hZ0, hb]; norm_num
  have hZb : Z ^ b ≤ K := by
    have hpos : 0 < Z ^ ((41 / 42 : ℝ) * (1 + 1 / 84)) := Real.rpow_pos_of_pos hZ0 _
    nth_rewrite 1 [hsplit] at hmain
    nlinarith
  have hZK : Z ≤ K ^ b⁻¹ := by
    have := Real.rpow_le_rpow (z := b⁻¹) (Real.rpow_nonneg hZ0.le b) hZb (by rw [hb]; norm_num)
    rwa [Real.rpow_rpow_inv hZ0.le (by rw [hb]; norm_num)] at this
  have hN : z ^ r ≤ ⌈K ^ b⁻¹⌉₊ := by
    have := hZK.trans (Nat.le_ceil _)
    rw [hZ] at this
    exact_mod_cast this
  have hzr : z ≤ z ^ r := Nat.le_self_pow hr.ne' z
  have hr2 : r < z ^ r :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) r)
  have hxp : x ≤ x ^ p := Nat.le_self_pow hp.ne' x
  have hp2 : p < x ^ p :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) p)
  have hyq : y ≤ y ^ q := Nat.le_self_pow hq.ne' y
  have hq2 : q < y ^ q :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) q)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
