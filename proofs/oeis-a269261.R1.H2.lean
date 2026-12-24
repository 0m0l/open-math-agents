import OMAReductions.R_oeis_a269261_R1

-- Step oeis-a269261.R1.H2. Credit: @Cameron-Lyons
-- Source: A. Kourbatov, https://oeis.org/A269261.
-- Adapted from our own local estimate for A268984.
-- We use P_spec and P_strictMono from the merged reduction. The prime
-- number theorem in progressions would give P k ~ 4 k log k. Instead
-- we give an elementary explicit estimate for every positive k, using
-- a shifted factorial and Mathlib's primorial bound.

namespace DecimalProgression
open Nat Finset OMA.S_oeis_a269261 OMA.R_oeis_a269261_R1

/-- The powers that can be missing from the progression product. -/
def loss (n : ℕ) := 2^n * 5^(n/4)

def progression (n : ℕ) := ∏ i ∈ range n, (10*i+9)

/-- At each prime away from 10 we may shift a block of consecutive
integers by nine times an inverse of 10 modulo the entire prime power. -/
theorem factorial_cleared (n : ℕ) : n.factorial ∣ loss n * progression n := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p e hp he
  by_cases h : p ∣ 10
  · have he' := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp he
    have hb := he'.trans (Nat.factorization_factorial_le_div_pred hp n)
    apply dvd_mul_of_dvd_left
    unfold loss
    have cases : p = 2 ∨ p = 5 := by
      have le := Nat.le_of_dvd (by decide : 0 < 10) h
      interval_cases p <;> norm_num at *
    rcases cases with rfl | rfl
    · apply dvd_mul_of_dvd_left
      exact pow_dvd_pow _ (by simpa using hb)
    · apply dvd_mul_of_dvd_right
      exact pow_dvd_pow _ hb
  · have hc : Coprime 10 (p^e) := ((hp.coprime_iff_not_dvd.mpr h).symm).pow_right e
    obtain ⟨r, -, hr⟩ := Nat.exists_mul_mod_eq_of_coprime 9 hc (pow_ne_zero e hp.ne_zero)
    have inv : 10 * r ≡ 9 [MOD p^e] := hr
    have hmod : 10^n * r.ascFactorial n ≡ progression n [MOD p^e] := by
      rw [Nat.ascFactorial_eq_prod_range, progression, show 10^n = ∏ _i ∈ range n, (10:ℕ) by simp,
        ← Finset.prod_mul_distrib]
      apply Nat.ModEq.prod
      intro i _
      rw [mul_add, add_comm]
      exact (Nat.ModEq.refl _).add inv
    exact dvd_mul_of_dvd_right ((hmod.dvd_iff dvd_rfl).mp
      (dvd_mul_of_dvd_right (he.trans (r.factorial_dvd_ascFactorial n)) _)) _

theorem loss_le (n : ℕ) : loss n ≤ 3^n := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.zero_le _)
  calc
    loss n ^ 4 = (2^4)^n * 5^(n/4*4) := by
      rw [loss, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm n 4]
    _ ≤ (2^4)^n * 5^n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
    _ ≤ (3^n)^4 := by
      rw [← mul_pow, ← pow_mul, Nat.mul_comm n 4, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _

theorem progression_le (n : ℕ) : progression n ≤ 10^n * n.factorial := by
  rw [progression, Nat.factorial_eq_prod_range_add_one, show 10^n = ∏ _i ∈ range n, (10:ℕ) by simp,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (by intros; omega) (by intro i _; omega)

theorem cleared_small (n : ℕ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 30^n ∧ loss n * progression n = n.factorial * q := by
  obtain ⟨q, hq⟩ := factorial_cleared n
  have hpos : 0 < loss n * progression n := by
    apply mul_pos
    · unfold loss; positivity
    · exact Finset.prod_pos fun i _ => by omega
  refine ⟨q, Nat.pos_of_ne_zero fun h => ?_, ?_, hq⟩
  · rw [hq, h, mul_zero] at hpos
    exact hpos.false
  · apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
    rw [← hq]
    calc
      _ ≤ 3^n * (10^n * n.factorial) := Nat.mul_le_mul (loss_le n) (progression_le n)
      _ = _ := by rw [← mul_assoc, ← mul_pow]; ring

/-- Every prime of the indicated form below the endpoint divides the
primorial or the integer left after cancelling the factorial. -/
theorem prime_divides {p n q : ℕ} (hp : Nat.Prime p)
    (hmod : p % 10 = 9) (hlt : p < 10*n+9)
    (hq : loss n * progression n = n.factorial * q) :
    p ∣ primorial n * q := by
  rcases le_or_gt p n with h | h
  · exact dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr h) _
  · apply dvd_mul_of_dvd_right
    apply (hp.coprime_factorial_of_lt h).dvd_of_dvd_mul_left
    rw [← hq]
    apply dvd_mul_of_dvd_right
    have hi : p/10 ∈ range n := mem_range.mpr (by omega)
    exact (show p ∣ 10*(p/10)+9 by rw [show 10*(p/10)+9 = p by omega]).trans
      (Finset.dvd_prod_of_mem (fun i => 10*i+9) hi)

theorem first_primes (k : ℕ) :
    (∏ i ∈ range k, P i) ≤ 120^(P k/10) := by
  let n := P k / 10
  have endpoint : P k = 10*n + 9 := by
    have := (P_spec k).2
    dsimp [n]; omega
  obtain ⟨q, hq, hb, he⟩ := cleared_small n
  have hd : ∏ i ∈ range k, P i ∣ primorial n * q := by
    rw [← Finset.prod_image (f := fun x : ℕ => x) (s := range k)
      (g := P) (P_strictMono.injective.injOn)]
    apply Finset.prod_primes_dvd
    · intro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact (P_spec i).1.prime
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact prime_divides (P_spec i).1 (P_spec i).2
        ((P_strictMono (mem_range.mp hi)).trans_eq endpoint) he
  calc
    _ ≤ primorial n * q := Nat.le_of_dvd (mul_pos (primorial_pos n) hq) hd
    _ ≤ 4^n * 30^n := Nat.mul_le_mul (primorial_le_four_pow n) hb
    _ = 120^n := by rw [← mul_pow]; norm_num

theorem P_linear (i : ℕ) : 10*(i+1) ≤ P i := by
  have := P_ge_linear i
  omega

theorem factorial_bound (k : ℕ) :
    10^k * k.factorial ≤ 120^(P k/10) := by
  refine le_trans ?_ (first_primes k)
  rw [Nat.factorial_eq_prod_range_add_one, show 10^k = ∏ _i ∈ range k, (10:ℕ) by simp,
    ← prod_mul_distrib]
  exact Finset.prod_le_prod (by intros; omega) (fun i _ => P_linear i)

theorem log120 : Real.log 120 ≤ 5 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  calc
    (120:ℝ) ≤ (27/10:ℝ)^5 := by norm_num
    _ ≤ Real.exp 1 ^ 5 := by
      gcongr
      linarith [Real.exp_one_gt_d9]
    _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num

/-- The threshold in H2 may be taken to be one. -/
theorem explicit_lower_bound (k : ℕ) (hk : 1 ≤ k) :
    2 * (k : ℝ) * Real.log ((k : ℝ) + 2) ≤ (P k : ℝ) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hf := Real.pow_div_factorial_le_exp k (by positivity) k
  have hf' : (k:ℝ)^k ≤ Real.exp k * (k.factorial : ℝ) :=
    (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k : (0:ℝ) < k.factorial)).mp hf
  have he : (3:ℝ)^k * Real.exp k ≤ (10:ℝ)^k := by
    rw [show Real.exp k = Real.exp 1 ^ k by rw [← Real.exp_nat_mul, mul_one], ← mul_pow]
    gcongr
    linarith [Real.exp_one_lt_d9]
  have upper : ((k:ℝ) + 2)^k ≤ 120^(P k/10) := by
    calc
      _ ≤ (3 * (k:ℝ))^k := by gcongr; linarith
      _ = 3^k * (k:ℝ)^k := by rw [mul_pow]
      _ ≤ 3^k * (Real.exp k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hf' (by positivity)
      _ ≤ 10^k * (k.factorial : ℝ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ _ := by exact_mod_cast factorial_bound k
  have hlog := Real.log_le_log (by positivity) upper
  rw [Real.log_pow, Real.log_pow] at hlog
  have b : ((P k/10 : ℕ) : ℝ)*10 ≤ (P k : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (P k) 10
  linarith [mul_le_mul_of_nonneg_left log120 (Nat.cast_nonneg (α:=ℝ) (P k/10))]

end DecimalProgression

theorem OMA.solution : OMA.R_oeis_a269261_R1.H2 := by
  exact ⟨1, DecimalProgression.explicit_lower_bound⟩
