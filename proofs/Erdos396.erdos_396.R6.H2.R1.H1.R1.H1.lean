import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1

/-!
Proof of `Erdos396.erdos_396.R6.H2.R1.H1.R1.H1`:
Positive density of `T^{1/s}`-smooth values of the linear form `M * (t + 1) - 1 - i`
uniformly for `i ≤ k` and large `T`.

The proof is completely elementary and self-contained:
1. **Factorial Mertens lower bound**: Using `n^n ≤ n! * exp n`, `n! ≤ n^n`,
   Legendre's formula `Nat.factorization_factorial`, `primorial_le_four_pow`, and a
   telescoping `Real.sqrt` bound on `∑ (log p) / (p * (p - 1)) ≤ 8`, we establish
   `Real.log n - 9 ≤ ∑_{p ≤ n} (log p) / p ≤ Real.log n + 4`. Consequently, for all
   sufficiently large `y`, `∑_{√y < p ≤ y^{3/4}} (1 / p) ≥ 1 / 6`.
2. **Smooth numbers in coprime arithmetic progressions**: By induction on `d ≥ 2`, for
   every modulus `M' ≥ 1`, any coprime residue `r' mod M'` has density `≥ c_d` of
   `y`-smooth integers in `[1, X]` whenever `X^2 ≤ y^d` and `X, y` are sufficiently large.
   In the inductive step (`y^d < X^2 ≤ y^{d+1}`), each prime `p ∈ (√y, y^{3/4}]` maps
   `y`-smooth multiples `m ≤ X / p` in the inverted residue class to `p * m ≤ X` with
   multiplicity at most `d + 1`, reducing `(X / p)^2 ≤ y^d` and applying the prime reciprocal
   sum lower bound `≥ 1 / 6`.
3. **Uniform reduction for `i ≤ k`**: Factoring out `g = gcd(M, i + 1)` reduces each
   offset `i ≤ k` to a coprime progression with `d = 2 * s + 1`; taking the minimum density
   and maximum threshold over `i ≤ k` yields the uniform bound.
-/

-- Step Erdos396.erdos_396.R6.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R6.H2.R1.H1.R1
-- Credit: @ordinarybob

namespace OMA.Proof_Erdos396_R6_H2_R1_H1_R1_H1

open Finset Nat
open scoped BigOperators Classical

/- ### Part 1: Elementary factorial & prime reciprocal bounds -/

private lemma pow_le_factorial_mul_exp : ∀ n : ℕ, (n : ℝ) ^ n ≤ (n.factorial : ℝ) * Real.exp (n : ℝ)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_le_factorial_mul_exp n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.zero_add, Nat.cast_one, pow_one, Nat.factorial_one, one_mul]
      have h1 : (1 : ℝ) + 1 ≤ Real.exp 1 := by
        simpa using Real.add_one_le_exp (1 : ℝ)
      linarith
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hstep : ((n + 1 : ℕ) : ℝ) ^ n ≤ (n : ℝ) ^ n * Real.exp 1 := by
        have h1 : (1 + 1 / (n : ℝ)) ≤ Real.exp (1 / (n : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (n : ℝ))]
        have hpow : (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) h1 n
        have hexp : (Real.exp (1 / (n : ℝ))) ^ n = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
        rw [hexp] at hpow
        have hrew : ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + 1 / (n : ℝ)) := by
          push_cast
          field_simp
        rw [hrew, mul_pow]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hexp_add : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp (n : ℝ) * Real.exp 1 := by
        push_cast
        rw [Real.exp_add]
      rw [hfac, hexp_add, _root_.pow_succ']
      have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left
        (hstep.trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos 1).le)) hnn
      linarith

private lemma factorial_le_pow : ∀ n : ℕ, n.factorial ≤ n ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.factorial_succ, pow_succ']
    have ih := factorial_le_pow n
    have hmono : n ^ n ≤ (n + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ n) n
    exact Nat.mul_le_mul_left (n + 1) (ih.trans hmono)

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn_pos n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hle := Real.log_le_log hpow_pos (pow_le_factorial_mul_exp n)
  rw [Real.log_pow, Real.log_mul hfac_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hle
  linarith

private lemma log_factorial_le (n : ℕ) (_hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow n
  have hlog := Real.log_le_log hfac_pos hle
  rw [Real.log_pow] at hlog
  exact hlog

private lemma log_nat_eq_sum_primeFactors {m : ℕ} (hm : m ≠ 0) :
    Real.log (m : ℝ) = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : (∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.factorization p)) = (m : ℝ) := by
    have hnat : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m :=
      Nat.prod_factorization_pow_eq_self hm
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    simpa [Nat.cast_prod, Nat.cast_pow] using hcast
  rw [← hprod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Real.log_pow]
  · intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
    exact (pow_pos hp_pos _).ne'

private lemma geom_tail_identity (p : ℕ) (hp : 2 ≤ p) :
    ∀ k : ℕ, ((p : ℝ) - 1) * ∑ i ∈ Finset.Ico 2 (k + 2), (1 : ℝ) / (p : ℝ) ^ i =
      1 / (p : ℝ) - 1 / (p : ℝ) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := geom_tail_identity p hp k
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hIco : Finset.Ico 2 (k + 1 + 2) = insert (k + 2) (Finset.Ico 2 (k + 2)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : k + 2 ∉ Finset.Ico 2 (k + 2) := by simp
    rw [hIco, Finset.sum_insert hnotmem, mul_add, ih]
    have hterm : ((p : ℝ) - 1) * (1 / (p : ℝ) ^ (k + 2)) =
        1 / (p : ℝ) ^ (k + 1) - 1 / (p : ℝ) ^ (k + 2) := by
      rw [pow_succ]
      field_simp
    linarith

private lemma factorization_factorial_le_real {n p : ℕ} (hp : p.Prime) :
    (n.factorial.factorization p : ℝ) ≤
      (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpr_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hfac := Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)
  rw [hfac]
  have hcast : ((∑ i ∈ Finset.Ico 1 (Nat.log p n + 2), n / p ^ i : ℕ) : ℝ) =
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 2), ((n / p ^ i : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  have hsplit : Finset.Ico 1 (Nat.log p n + 2) =
      insert 1 (Finset.Ico 2 (Nat.log p n + 2)) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have h1not : 1 ∉ Finset.Ico 2 (Nat.log p n + 2) := by simp
  rw [hsplit, Finset.sum_insert h1not]
  have hfirst : ((n / p ^ 1 : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
    rw [pow_one]
    exact Nat.cast_div_le
  have htail_le : ∑ i ∈ Finset.Ico 2 (Nat.log p n + 2), ((n / p ^ i : ℕ) : ℝ) ≤
      (n : ℝ) * ∑ i ∈ Finset.Ico 2 (Nat.log p n + 2), (1 : ℝ) / (p : ℝ) ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hd : ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) / ((p ^ i : ℕ) : ℝ) := Nat.cast_div_le
    rw [Nat.cast_pow] at hd
    linarith [show (n : ℝ) * (1 / (p : ℝ) ^ i) = (n : ℝ) / (p : ℝ) ^ i by ring]
  have hgeom : ∑ i ∈ Finset.Ico 2 (Nat.log p n + 2), (1 : ℝ) / (p : ℝ) ^ i ≤
      1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hid := geom_tail_identity p hp2 (Nat.log p n)
    have hle1 : ((p : ℝ) - 1) * ∑ i ∈ Finset.Ico 2 (Nat.log p n + 2), (1 : ℝ) / (p : ℝ) ^ i ≤
        1 / (p : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ (Nat.log p n + 1) := by positivity
      linarith
    have hle2 : ∑ i ∈ Finset.Ico 2 (Nat.log p n + 2), (1 : ℝ) / (p : ℝ) ^ i ≤
        (1 / (p : ℝ)) / ((p : ℝ) - 1) := (le_div_iff₀' hpm1_pos).mpr hle1
    have heq : (1 / (p : ℝ)) / ((p : ℝ) - 1) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp
    linarith
  have htail_final : ∑ i ∈ Finset.Ico 2 (Nat.log p n + 2), ((n / p ^ i : ℕ) : ℝ) ≤
      (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have h1 := htail_le.trans (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n))
    have heq : (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) =
        (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    linarith
  linarith

private lemma log_div_mul_sub_one_le (m : ℕ) (hm : 2 ≤ m) :
    Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  set a : ℝ := Real.sqrt ((m - 1 : ℕ) : ℝ)
  set b : ℝ := Real.sqrt (m : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hm1_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hm_pos
  have ha2 : a * a = (m : ℝ) - 1 := by
    rw [← hsub]
    exact Real.mul_self_sqrt hm1_pos.le
  have hb2 : b * b = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  have hlog_le : Real.log (m : ℝ) ≤ 2 * b := by
    have hlm : Real.log (m : ℝ) = 2 * Real.log b := by
      rw [← hb2, Real.log_mul hb_pos.ne' hb_pos.ne']
      ring
    have h1 : Real.log b ≤ b - 1 := Real.log_le_sub_one_of_pos hb_pos
    linarith
  have hstep1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      2 * b / ((m : ℝ) * ((m : ℝ) - 1)) := by
    apply div_le_div_of_nonneg_right hlog_le
    have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    positivity
  have hb_le_3a : b ≤ 3 * a := by
    have hsq : b * b ≤ (3 * a) * (3 * a) := by
      have : (m : ℝ) ≤ 9 * ((m : ℝ) - 1) := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      nlinarith [ha2, hb2]
    nlinarith
  have hdiff : (b - a) * (b + a) = 1 := by nlinarith [ha2, hb2]
  have hstep2 : 2 * b / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 8 * (1 / a - 1 / b) := by
    have hden_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by
      have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      positivity
    rw [div_le_iff₀ hden_pos]
    have h1 : 8 * (1 / a - 1 / b) * ((m : ℝ) * ((m : ℝ) - 1)) = 8 * b * a * (b - a) := by
      rw [← ha2, ← hb2]
      field_simp
    rw [h1]
    have h2 : 2 * b * (b + a) ≤ 8 * b * a * ((b - a) * (b + a)) := by
      rw [hdiff, mul_one]
      nlinarith
    have hba_pos : 0 < b + a := by linarith
    nlinarith
  exact hstep1.trans hstep2

private lemma sum_sqrt_telescope :
    ∀ n : ℕ, 1 ≤ n →
      ∑ m ∈ Finset.Icc 2 n,
        (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) =
      1 - 1 / Real.sqrt (n : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := sum_sqrt_telescope (n + 1) (by omega)
    have hIcc : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 2 ∉ Finset.Icc 2 (n + 1) := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    have hsub : (n + 2 - 1 : ℕ) = n + 1 := by omega
    rw [hsub]
    ring

private lemma sum_prime_tail_le_eight (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2.two_le, hp.1.2⟩
  have h1 : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro m hm _
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
    have hden_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    exact div_nonneg hlog_nn hden_pos.le
  have h2 : ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      8 * ∑ m ∈ Finset.Icc 2 n,
        (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    exact log_div_mul_sub_one_le m (Finset.mem_Icc.mp hm).1
  rw [sum_sqrt_telescope n hn1] at h2
  have h3 : (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by positivity
  linarith

private lemma sum_prime_log_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤ 2 * (n : ℝ) := by
  have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hprod_le : ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ≤ primorial n := by
    unfold primorial
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
  have hprim : primorial n ≤ 4 ^ n := primorial_le_four_pow n
  have hprod_pos : (0 : ℝ) < ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
  have hcast : (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ)) ≤ (4 : ℝ) ^ n := by
    have hnat : ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ≤ 4 ^ n := hprod_le.trans hprim
    simpa [Nat.cast_prod, Nat.cast_pow] using (show ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) ≤
      ((4 ^ n : ℕ) : ℝ) by exact_mod_cast hnat)
  have hlog := Real.log_le_log hprod_pos hcast
  rw [Real.log_prod, Real.log_pow] at hlog
  · have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have hexp : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
        nlinarith
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hexp
      rwa [Real.log_exp] at this
    have hmul : (n : ℝ) * Real.log (4 : ℝ) ≤ (n : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg n)
    linarith
  · intro p hp
    exact (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos).ne'

private lemma mertens_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 9 ≤
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpf_eq : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc, ne_eq]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp.pos, (hp.dvd_factorial).mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hle, Nat.factorial_ne_zero n⟩
  have hlog_eq := log_nat_eq_sum_primeFactors (Nat.factorial_ne_zero n)
  rw [hpf_eq] at hlog_eq
  have hsum_le : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (n : ℝ) * (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
      (n : ℝ) * (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hfac := factorization_factorial_le_real (n := n) hprime
    have hmul := mul_le_mul_of_nonneg_right hfac hlog_nn
    have hring : ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) =
        (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
        (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    linarith
  have htail := sum_prime_tail_le_eight n
  have hge := log_factorial_ge n hn
  have hcomb : (n : ℝ) * (Real.log (n : ℝ) - 9) ≤
      (n : ℝ) * (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) := by
    have h8 : (n : ℝ) * (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ (n : ℝ) * 8 :=
      mul_le_mul_of_nonneg_left htail hn_pos.le
    linarith
  exact le_of_mul_le_mul_left hcomb hn_pos

private lemma mertens_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (n : ℝ) + 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpf_eq : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc, ne_eq]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp.pos, (hp.dvd_factorial).mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hle, Nat.factorial_ne_zero n⟩
  have hlog_eq := log_nat_eq_sum_primeFactors (Nat.factorial_ne_zero n)
  rw [hpf_eq] at hlog_eq
  have hsum_ge : (n : ℝ) * (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) ≤
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hdiv_le : n / p ≤ n.factorial.factorization p := by
      rw [Nat.factorization_factorial hprime (show Nat.log p n < Nat.log p n + 2 by omega)]
      have hmem : 1 ∈ Finset.Ico 1 (Nat.log p n + 2) := by simp
      have hsingle := Finset.single_le_sum (f := fun i => n / p ^ i)
        (fun _ _ => Nat.zero_le _) hmem
      simpa using hsingle
    have hdiv_real : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hmod : n < p * (n / p) + p := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hprime.pos
        omega
      have hmod_r : (n : ℝ) < (p : ℝ) * ((n / p : ℕ) : ℝ) + (p : ℝ) := by exact_mod_cast hmod
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    have hfac_real : (n : ℝ) / (p : ℝ) - 1 ≤ (n.factorial.factorization p : ℝ) :=
      hdiv_real.trans (by exact_mod_cast hdiv_le)
    have hmul := mul_le_mul_of_nonneg_right hfac_real hlog_nn
    have hring : ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
        (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) := by ring
    linarith
  have hle := log_factorial_le n hn
  have hplog := sum_prime_log_le n
  have hcomb : (n : ℝ) * (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤
      (n : ℝ) * (Real.log (n : ℝ) + 2) := by linarith
  exact le_of_mul_le_mul_left hcomb hn_pos

private lemma prime_recip_sum_window :
    ∃ Y₀ : ℕ, 16 ≤ Y₀ ∧ ∀ y ≥ Y₀,
      (1 : ℝ) / 6 ≤
        ∑ p ∈ (Finset.Ioc (Nat.sqrt y) (Nat.nthRoot 4 (y ^ 3))).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) := by
  obtain ⟨Y₁, hY₁⟩ := exists_nat_ge (Real.exp 100)
  refine ⟨max 16 Y₁, le_max_left _ _, fun y hy => ?_⟩
  have hy16 : 16 ≤ y := le_trans (le_max_left _ _) hy
  have hyY1 : Y₁ ≤ y := le_trans (le_max_right _ _) hy
  set u := Nat.sqrt y
  set v := Nat.nthRoot 4 (y ^ 3)
  have hu_ge1 : 1 ≤ u := by
    have : 1 ≤ Nat.sqrt y := Nat.le_sqrt.mpr (by omega)
    exact this
  have hu2_le : u ^ 2 ≤ y := by
    have := Nat.sqrt_le y
    nlinarith
  have hv4_le : v ^ 4 ≤ y ^ 3 := (Nat.le_nthRoot_iff (by norm_num : 4 ≠ 0)).mp le_rfl
  have hv_lt : y ^ 3 < (v + 1) ^ 4 := by
    by_contra h
    push Not at h
    have hle : v + 1 ≤ v := (Nat.le_nthRoot_iff (by norm_num : 4 ≠ 0)).mpr h
    omega
  have hu_le_v : u ≤ v := by
    apply (Nat.le_nthRoot_iff (by norm_num : 4 ≠ 0)).mpr
    have h1 : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [h1]
    have h2 : (u ^ 2) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hu2_le 2
    have h3 : y ^ 2 ≤ y ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    exact h2.trans h3
  have hv_ge1 : 1 ≤ v := le_trans hu_ge1 hu_le_v
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_ge1
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv_ge1
  have hlog_y_ge : (100 : ℝ) ≤ Real.log (y : ℝ) := by
    have hye : Real.exp 100 ≤ (y : ℝ) := hY₁.trans (by exact_mod_cast hyY1)
    have := Real.log_le_log (Real.exp_pos 100) hye
    rwa [Real.log_exp] at this
  have hlog_u_le : Real.log (u : ℝ) ≤ (1 / 2) * Real.log (y : ℝ) := by
    have h1 : ((u : ℝ) ^ 2) ≤ (y : ℝ) := by exact_mod_cast hu2_le
    have h2 := Real.log_le_log (pow_pos hu_pos 2) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlog_v_ge : (3 / 4) * Real.log (y : ℝ) - 1 ≤ Real.log (v : ℝ) := by
    have hv1_le_2v : ((v + 1 : ℕ) : ℝ) ≤ 2 * (v : ℝ) := by
      have : v + 1 ≤ 2 * v := by omega
      exact_mod_cast this
    have hy3_lt : (y : ℝ) ^ 3 ≤ ((v + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hv_lt.le
    have h1 := Real.log_le_log (pow_pos hy_pos 3) hy3_lt
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < ((v + 1 : ℕ) : ℝ)) hv1_le_2v
    rw [Real.log_pow, Real.log_pow] at h1
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hv_pos.ne'] at h2
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast at h1 h2
    linarith
  have hset_eq : (Finset.Icc 1 v).filter Nat.Prime =
      (Finset.Icc 1 u).filter Nat.Prime ∪ (Finset.Ioc u v).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    by_cases hp : p.Prime
    · simp only [hp, and_true]; omega
    · simp only [hp, and_false, or_self]
  have hdisj : Disjoint ((Finset.Icc 1 u).filter Nat.Prime) ((Finset.Ioc u v).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hdiff_sum :
      ∑ p ∈ (Finset.Ioc u v).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
      (∑ p ∈ (Finset.Icc 1 v).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) := by
    have hunion :
        ∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime ∪ (Finset.Ioc u v).filter Nat.Prime,
          Real.log (p : ℝ) / (p : ℝ) =
        (∑ p ∈ (Finset.Icc 1 u).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
        (∑ p ∈ (Finset.Ioc u v).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) :=
      Finset.sum_union hdisj
    rw [← hset_eq] at hunion
    linarith
  have hwin_ge : (1 / 4) * Real.log (y : ℝ) - 12 ≤
      ∑ p ∈ (Finset.Ioc u v).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    have hlv := mertens_lower v hv_ge1
    have hlu := mertens_upper u hu_ge1
    linarith
  have hwin_le :
      ∑ p ∈ (Finset.Ioc u v).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      ((3 / 4) * Real.log (y : ℝ)) *
        ∑ p ∈ (Finset.Ioc u v).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp_le_v : p ≤ v := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
    have hp4_le : p ^ 4 ≤ y ^ 3 := (Nat.pow_le_pow_left hp_le_v 4).trans hv4_le
    have hlp : Real.log (p : ℝ) ≤ (3 / 4) * Real.log (y : ℝ) := by
      have h1 : (p : ℝ) ^ 4 ≤ (y : ℝ) ^ 3 := by exact_mod_cast hp4_le
      have h2 := Real.log_le_log (pow_pos hp_pos 4) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith
    have h1 := mul_le_mul_of_nonneg_right hlp (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    have hrew : Real.log (p : ℝ) * (1 / (p : ℝ)) = Real.log (p : ℝ) / (p : ℝ) := by ring
    linarith
  have hlog_y_pos : 0 < Real.log (y : ℝ) := by linarith
  have hfinal : (1 / 8) * Real.log (y : ℝ) ≤
      ((3 / 4) * Real.log (y : ℝ)) *
        ∑ p ∈ (Finset.Ioc u v).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    linarith
  nlinarith

/- ### Part 2: Smooth numbers in coprime arithmetic progressions -/

private def Smooth (y n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ y

private noncomputable def smoothAPCount (X y M' r' : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m => m % M' = r' % M' ∧ Smooth y m).card

private lemma coprime_mod_inv {M' p r' : ℕ} (hM : 0 < M')
    (hpM : Nat.Coprime p M') (hrM : Nat.Coprime r' M') :
    ∃ r_p : ℕ, Nat.Coprime r_p M' ∧ (p * r_p) % M' = r' % M' := by
  let _ : NeZero M' := ⟨Nat.ne_of_gt hM⟩
  let u : (ZMod M')ˣ := ZMod.unitOfCoprime p hpM
  let z : ZMod M' := (u⁻¹ : (ZMod M')ˣ) * (r' : ZMod M')
  refine ⟨z.val, ?_, ?_⟩
  · have hmod : (p * z.val) % M' = r' % M' := by
      apply (ZMod.natCast_eq_natCast_iff' (p * z.val) r' M').mp
      push_cast
      rw [ZMod.natCast_zmod_val]
      change (u : ZMod M') * ((u⁻¹ : (ZMod M')ˣ) * (r' : ZMod M')) = (r' : ZMod M')
      rw [← mul_assoc]
      simp
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd z.val M' ∣ p * z.val :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left z.val M') p
    have hd2 : Nat.gcd z.val M' ∣ M' := Nat.gcd_dvd_right z.val M'
    have hd3 : Nat.gcd z.val M' ∣ (p * z.val) % M' := (Nat.dvd_mod_iff hd2).mpr hd1
    rw [hmod] at hd3
    have hd4 : Nat.gcd z.val M' ∣ r' := (Nat.dvd_mod_iff hd2).mp hd3
    have hd5 : Nat.gcd z.val M' ∣ Nat.gcd r' M' := Nat.dvd_gcd hd4 hd2
    rw [hrM.gcd_eq_one] at hd5
    exact Nat.eq_one_of_dvd_one hd5
  · apply (ZMod.natCast_eq_natCast_iff' (p * z.val) r' M').mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    change (u : ZMod M') * ((u⁻¹ : (ZMod M')ˣ) * (r' : ZMod M')) = (r' : ZMod M')
    rw [← mul_assoc]
    simp

private lemma smooth_base_count {X y M' r' : ℕ} (hM : 0 < M') (hXy : X ≤ y) (hX : 3 * M' ≤ X) :
    (1 / (3 * (M' : ℝ))) * (X : ℝ) ≤ (smoothAPCount X y M' r' : ℝ) := by
  let a : ℕ := if r' % M' = 0 then M' else r' % M'
  have ha_pos : 1 ≤ a := by
    dsimp [a]
    split_ifs with h
    · omega
    · omega
  have ha_le : a ≤ M' := by
    dsimp [a]
    split_ifs with h
    · exact le_rfl
    · exact le_of_lt (Nat.mod_lt r' hM)
  have ha_mod : a % M' = r' % M' := by
    dsimp [a]
    split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_eq_of_lt (Nat.mod_lt r' hM)
  let f : ℕ → ℕ := fun q => q * M' + a
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    dsimp [f] at hq
    have : q₁ * M' = q₂ * M' := by omega
    exact Nat.eq_of_mul_eq_mul_right hM this
  have hsub : (Finset.range (X / M' - 1)).image f ⊆
      (Finset.Icc 1 X).filter (fun m => m % M' = r' % M' ∧ Smooth y m) := by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
    have hq_lt : q < X / M' - 1 := Finset.mem_range.mp hq
    have hle_X : q * M' + a ≤ X := by
      have hdiv : (X / M') * M' ≤ X := Nat.div_mul_le_self X M'
      have h1 : (q + 1) * M' ≤ (X / M') * M' := Nat.mul_le_mul_right M' (by omega)
      nlinarith
    have hf_pos : 1 ≤ f q := by dsimp [f]; omega
    have hf_le : f q ≤ X := by dsimp [f]; exact hle_X
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf_pos, hf_le⟩, ?_, ?_⟩
    · dsimp [f]
      rw [Nat.mul_add_mod_self_right, ha_mod]
    · refine ⟨hf_pos, fun p _hp hdvd => ?_⟩
      exact (Nat.le_of_dvd hf_pos hdvd).trans (hf_le.trans hXy)
  have hcard : X / M' - 1 ≤ smoothAPCount X y M' r' := by
    unfold smoothAPCount
    calc X / M' - 1 = (Finset.range (X / M' - 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (X / M' - 1)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hM_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM
  have hdiv_ge : (X : ℝ) / (M' : ℝ) - 2 ≤ ((X / M' - 1 : ℕ) : ℝ) := by
    have hq_ge1 : 1 ≤ X / M' := Nat.div_pos (by omega) hM
    have hlt : X < (X / M') * M' + M' := by
      have hdm := Nat.div_add_mod X M'
      have hml := Nat.mod_lt X hM
      nlinarith
    have hlt_r : (X : ℝ) < ((X / M' : ℕ) : ℝ) * (M' : ℝ) + (M' : ℝ) := by exact_mod_cast hlt
    rw [Nat.cast_sub hq_ge1, Nat.cast_one]
    have h1 : (X : ℝ) / (M' : ℝ) - 1 ≤ ((X / M' : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hM_pos]
      linarith
    linarith
  have h3M : (3 : ℝ) * (M' : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlow : (1 / (3 * (M' : ℝ))) * (X : ℝ) ≤ (X : ℝ) / (M' : ℝ) - 2 := by
    have hmul : (X : ℝ) ≤ 3 * (X : ℝ) - 6 * (M' : ℝ) := by linarith
    have h1 : (X : ℝ) / (3 * (M' : ℝ)) ≤ (X : ℝ) / (M' : ℝ) - 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (M' : ℝ))]
      have : ((X : ℝ) / (M' : ℝ) - 2) * (3 * (M' : ℝ)) = 3 * (X : ℝ) - 6 * (M' : ℝ) := by
        field_simp
        ring
      linarith
    have hrew : (1 / (3 * (M' : ℝ))) * (X : ℝ) = (X : ℝ) / (3 * (M' : ℝ)) := by ring
    linarith
  exact hlow.trans (hdiv_ge.trans (by exact_mod_cast hcard))

private lemma large_prime_factors_card_le {n y d : ℕ} (hn : 0 < n) (hy : 1 ≤ y)
    (hbound : n ^ 2 ≤ y ^ (d + 1)) :
    (n.primeFactors.filter fun p => Nat.sqrt y < p).card ≤ d + 1 := by
  set Q := n.primeFactors.filter fun p => Nat.sqrt y < p
  have hprod_dvd : (∏ p ∈ Q, p) ∣ n := by
    have hsub : Q ⊆ n.primeFactors := Finset.filter_subset _ _
    exact (Finset.prod_dvd_prod_of_subset Q n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)
  have hprod_le : ∏ p ∈ Q, p ≤ n := Nat.le_of_dvd hn hprod_dvd
  have hpow_le : (y + 1) ^ Q.card ≤ (∏ p ∈ Q, p) ^ 2 := by
    rw [← Finset.prod_pow]
    calc (y + 1) ^ Q.card = ∏ _p ∈ Q, (y + 1) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ Q, p ^ 2 := by
        apply Finset.prod_le_prod'
        intro p hp
        have hgt : Nat.sqrt y < p := (Finset.mem_filter.mp hp).2
        have hlt : y < (Nat.sqrt y + 1) ^ 2 := by
          have := Nat.lt_succ_sqrt y
          nlinarith
        have hle : (Nat.sqrt y + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hgt 2
        omega
  have hle_y : (y + 1) ^ Q.card ≤ y ^ (d + 1) :=
    hpow_le.trans ((Nat.pow_le_pow_left hprod_le 2).trans hbound)
  by_contra hgt
  push Not at hgt
  have h1 : (y + 1) ^ (d + 1) ≤ (y + 1) ^ Q.card :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : y ^ (d + 1) < (y + 1) ^ (d + 1) :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self y) (by omega)
  omega

private lemma smooth_ap_density (M' : ℕ) (hM : 0 < M') :
    ∀ d : ℕ, 2 ≤ d →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ Y₀ : ℕ, 2 ≤ X₀ ∧ 16 ≤ Y₀ ∧
        ∀ y ≥ Y₀, ∀ X ≥ X₀, X ^ 2 ≤ y ^ d →
          ∀ r' : ℕ, Nat.Coprime r' M' →
            c * (X : ℝ) ≤ (smoothAPCount X y M' r' : ℝ) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨1 / (3 * (M' : ℝ)), by positivity, max 2 (3 * M'), 16, le_max_left _ _, le_rfl, ?_⟩
    intro y _ X hX hX2 r' _
    have hXy : X ≤ y := by nlinarith
    exact smooth_base_count hM hXy (le_trans (le_max_right _ _) hX)
  | succ d hd ih =>
    obtain ⟨c_d, hc_d, X_d, Y_d, hXd2, hYd16, hIH⟩ := ih
    obtain ⟨Y_m, hYm16, hMertens⟩ := prime_recip_sum_window
    let Y_next : ℕ := max (max Y_d Y_m) (max (X_d ^ 4) ((M' + 1) ^ 2))
    let c_next : ℝ := c_d / (12 * ((d + 1 : ℕ) : ℝ))
    have hc_next : 0 < c_next := by positivity
    refine ⟨c_next, hc_next, X_d, Y_next, hXd2, le_trans hYm16 (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
    intro y hy X hX hX2 r' hr'
    have hyYd : Y_d ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
    have hyYm : Y_m ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
    have hyXd4 : X_d ^ 4 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
    have hyM2 : (M' + 1) ^ 2 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
    by_cases hsmall : X ^ 2 ≤ y ^ d
    · have h1 := hIH y hyYd X hX hsmall r' hr'
      have hc_le : c_next ≤ c_d := by
        dsimp [c_next]
        have hden : (1 : ℝ) ≤ 12 * ((d + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
          linarith
        exact div_le_self hc_d.le hden
      exact (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg X)).trans h1
    · push Not at hsmall
      have hX_gt_y : y < X := by
        have hy2_le : y ^ 2 ≤ y ^ d := Nat.pow_le_pow_right (by omega) hd
        have : y ^ 2 < X ^ 2 := lt_of_le_of_lt hy2_le hsmall
        nlinarith
      set u := Nat.sqrt y
      set v := Nat.nthRoot 4 (y ^ 3)
      set P := (Finset.Ioc u v).filter Nat.Prime
      have hv4_le : v ^ 4 ≤ y ^ 3 := (Nat.le_nthRoot_iff (by norm_num : 4 ≠ 0)).mp le_rfl
      have hv_le_y : v ≤ y := by
        have h1 : v ^ 4 ≤ y ^ 4 := hv4_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
        exact (Nat.pow_le_pow_iff_left (by norm_num : 4 ≠ 0)).mp h1
      have hXd_v_le_y : X_d * v ≤ y := by
        have h4 : (X_d * v) ^ 4 ≤ y ^ 4 := by
          calc (X_d * v) ^ 4 = X_d ^ 4 * v ^ 4 := by ring
            _ ≤ y * y ^ 3 := Nat.mul_le_mul hyXd4 hv4_le
            _ = y ^ 4 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num : 4 ≠ 0)).mp h4
      have hu_ge_M : M' < u + 1 := by
        have h1 : M' + 1 ≤ u := Nat.le_sqrt.mpr (by nlinarith)
        omega
      have hinv : ∀ p ∈ P, ∃ r_p : ℕ, Nat.Coprime r_p M' ∧ (p * r_p) % M' = r' % M' := by
        intro p hp
        have hprime : p.Prime := (Finset.mem_filter.mp hp).2
        have hgt_u : u < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hp_gt_M : M' < p := by omega
        have hndvd : ¬ p ∣ M' := Nat.not_dvd_of_pos_of_lt hM hp_gt_M
        have hcop : Nat.Coprime p M' := (hprime.coprime_iff_not_dvd).mpr hndvd
        exact coprime_mod_inv hM hcop hr'
      let rp : ℕ → ℕ := fun p => if hp : p ∈ P then Classical.choose (hinv p hp) else 0
      have hrp_spec : ∀ p (hp : p ∈ P), Nat.Coprime (rp p) M' ∧ (p * rp p) % M' = r' % M' := by
        intro p hp
        simpa [rp, dif_pos hp] using Classical.choose_spec (hinv p hp)
      let A : ℕ → Finset ℕ := fun p =>
        (Finset.Icc 1 (X / p)).filter fun m => m % M' = rp p % M' ∧ Smooth y m
      let Target : Finset ℕ :=
        (Finset.Icc 1 X).filter fun n => n % M' = r' % M' ∧ Smooth y n
      let Pairs : Finset ((p : ℕ) × ℕ) := P.sigma A
      have hmaps : ∀ x ∈ Pairs, x.1 * x.2 ∈ Target := by
        intro ⟨p, m⟩ hpm
        obtain ⟨hpP, hmA⟩ := Finset.mem_sigma.mp hpm
        have hprime : p.Prime := (Finset.mem_filter.mp hpP).2
        have hp_le_v : p ≤ v := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).2
        obtain ⟨hmIcc, hmMod, hmSm⟩ := Finset.mem_filter.mp hmA
        obtain ⟨hm1, hmle⟩ := Finset.mem_Icc.mp hmIcc
        have hmul_le : p * m ≤ X := (Nat.mul_le_mul_left p hmle).trans (Nat.mul_div_le X p)
        have hmul_pos : 1 ≤ p * m := Nat.mul_pos hprime.pos hm1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmul_pos, hmul_le⟩, ?_, ?_⟩
        · calc (p * m) % M' = ((p % M') * (m % M')) % M' := Nat.mul_mod p m M'
            _ = ((p % M') * (rp p % M')) % M' := by rw [hmMod]
            _ = (p * rp p) % M' := (Nat.mul_mod p (rp p) M').symm
            _ = r' % M' := (hrp_spec p hpP).2
        · refine ⟨hmul_pos, fun q hq hqdvd => ?_⟩
          rcases hq.dvd_mul.mp hqdvd with hqp | hqm
          · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hqp
            subst hqeq
            exact hp_le_v.trans hv_le_y
          · exact hmSm.2 q hq hqm
      have hfiber : ∀ n ∈ Target,
          (Pairs.filter fun x => x.1 * x.2 = n).card ≤ d + 1 := by
        intro n hnT
        obtain ⟨hnIcc, _, _⟩ := Finset.mem_filter.mp hnT
        obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnIcc
        let Q := n.primeFactors.filter fun p => u < p
        have hQ_le : Q.card ≤ d + 1 :=
          large_prime_factors_card_le hn1 (by omega) ((Nat.pow_le_pow_left hnX 2).trans hX2)
        have hinj : Set.InjOn (fun x : (p : ℕ) × ℕ => x.1)
            ((Pairs.filter fun x => x.1 * x.2 = n) : Set ((p : ℕ) × ℕ)) := by
          intro x hx y' hy' heq
          have hxP := (Finset.mem_filter.mp hx).1
          have hxEq := (Finset.mem_filter.mp hx).2
          have hyEq := (Finset.mem_filter.mp hy').2
          have hp_pos : 0 < x.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hxP).1).2.pos
          cases x with | mk p₁ m₁ =>
          cases y' with | mk p₂ m₂ =>
          dsimp at heq hxEq hyEq
          subst heq
          have hm : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hp_pos (hxEq.trans hyEq.symm)
          subst hm
          rfl
        have hsub : (Pairs.filter fun x => x.1 * x.2 = n).image (fun x => x.1) ⊆ Q := by
          intro p hp
          obtain ⟨⟨p', m'⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hpair, hmul⟩ := Finset.mem_filter.mp hmem
          have hpP := (Finset.mem_sigma.mp hpair).1
          have hprime := (Finset.mem_filter.mp hpP).2
          have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).1
          refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, ⟨m', hmul.symm⟩, by omega⟩, hgt⟩
        calc (Pairs.filter fun x => x.1 * x.2 = n).card
            = ((Pairs.filter fun x => x.1 * x.2 = n).image (fun x => x.1)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Q.card := Finset.card_le_card hsub
          _ ≤ d + 1 := hQ_le
      have hcount_nat : ∑ p ∈ P, smoothAPCount (X / p) y M' (rp p) ≤
          (d + 1) * smoothAPCount X y M' r' := by
        have hsum_eq : ∑ p ∈ P, smoothAPCount (X / p) y M' (rp p) = Pairs.card := by
          rw [Finset.card_sigma]
          rfl
        rw [hsum_eq]
        have hpart := Finset.card_eq_sum_card_fiberwise (f := fun x : (p : ℕ) × ℕ => x.1 * x.2)
          (s := Pairs) (t := Target) (fun x hx => hmaps x hx)
        rw [hpart]
        calc ∑ n ∈ Target, (Pairs.filter fun x => x.1 * x.2 = n).card
            ≤ ∑ _n ∈ Target, (d + 1) := Finset.sum_le_sum (fun n hn => hfiber n hn)
          _ = Target.card * (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ = (d + 1) * smoothAPCount X y M' r' := by unfold smoothAPCount; ring
      have hsum_lower : (c_d / 2) * (X : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤
          ∑ p ∈ P, (smoothAPCount (X / p) y M' (rp p) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hpP
        have hprime : p.Prime := (Finset.mem_filter.mp hpP).2
        have hgt_u : u < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).1
        have hp_le_v : p ≤ v := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).2
        have hXp_ge : X_d ≤ X / p := by
          have h1 : X_d * p ≤ y := (Nat.mul_le_mul_left X_d hp_le_v).trans hXd_v_le_y
          have h2 : X_d * p ≤ X := h1.trans hX_gt_y.le
          exact (Nat.le_div_iff_mul_le hprime.pos).mpr h2
        have hXp2_le : (X / p) ^ 2 ≤ y ^ d := by
          have hp2_gt : y < p ^ 2 := by
            have h1 : y < (u + 1) ^ 2 := by
              have := Nat.lt_succ_sqrt y
              nlinarith
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left hgt_u 2)
          have hmul_le : (X / p) ^ 2 * p ^ 2 ≤ X ^ 2 := by
            rw [← mul_pow]
            exact Nat.pow_le_pow_left (Nat.div_mul_le_self X p) 2
          have hmul_lt : (X / p) ^ 2 * y ≤ y ^ d * y := by
            calc (X / p) ^ 2 * y ≤ (X / p) ^ 2 * p ^ 2 :=
                  Nat.mul_le_mul_left _ hp2_gt.le
              _ ≤ X ^ 2 := hmul_le
              _ ≤ y ^ (d + 1) := hX2
              _ = y ^ d * y := by rw [pow_succ]
          exact Nat.le_of_mul_le_mul_right hmul_lt (by omega)
        have hih_p := hIH y hyYd (X / p) hXp_ge hXp2_le (rp p) (hrp_spec p hpP).1
        have hdiv_half : (1 / 2) * ((X : ℝ) / (p : ℝ)) ≤ ((X / p : ℕ) : ℝ) := by
          have hXp2 : 2 ≤ X / p := le_trans hXd2 hXp_ge
          have hlt : X < p * (X / p) + p := by
            have := Nat.div_add_mod X p
            have := Nat.mod_lt X hprime.pos
            omega
          have hlt_r : (X : ℝ) < (p : ℝ) * ((X / p : ℕ) : ℝ) + (p : ℝ) := by exact_mod_cast hlt
          have h2_r : (2 : ℝ) ≤ ((X / p : ℕ) : ℝ) := by exact_mod_cast hXp2
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
          have h1 : (X : ℝ) ≤ 2 * (p : ℝ) * ((X / p : ℕ) : ℝ) := by nlinarith
          have h2 : (X : ℝ) / (p : ℝ) ≤ 2 * ((X / p : ℕ) : ℝ) := by
            rw [div_le_iff₀ hp_pos]
            linarith
          linarith
        have hstep := (mul_le_mul_of_nonneg_left hdiv_half hc_d.le).trans hih_p
        have hrew : (c_d / 2) * (X : ℝ) * (1 / (p : ℝ)) = c_d * ((1 / 2) * ((X : ℝ) / (p : ℝ))) := by
          ring
        linarith
      have hmert := hMertens y hyYm
      have hcount_real : (∑ p ∈ P, (smoothAPCount (X / p) y M' (rp p) : ℝ)) ≤
          ((d + 1 : ℕ) : ℝ) * (smoothAPCount X y M' r' : ℝ) := by
        exact_mod_cast hcount_nat
      have hcomb : (c_d / 12) * (X : ℝ) ≤
          ((d + 1 : ℕ) : ℝ) * (smoothAPCount X y M' r' : ℝ) := by
        have h1 : (c_d / 2) * (X : ℝ) * (1 / 6) ≤
            (c_d / 2) * (X : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hmert (by positivity)
        linarith
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hdiv : ((c_d / 12) * (X : ℝ)) / ((d + 1 : ℕ) : ℝ) ≤ (smoothAPCount X y M' r' : ℝ) :=
        (div_le_iff₀' hd1_pos).mpr hcomb
      have hrew : ((c_d / 12) * (X : ℝ)) / ((d + 1 : ℕ) : ℝ) = c_next * (X : ℝ) := by
        dsimp [c_next]
        ring
      linarith

/- ### Part 3: Reduction from a single linear form offset `i` to a coprime progression -/

private lemma single_offset_density (M s i : ℕ) (hM : 0 < M) (hs : 2 ≤ s) :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ T ≥ N,
      a * (T : ℝ) ≤ (((Finset.range T).filter fun t =>
        ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ≤ Nat.nthRoot s T).card : ℝ) := by
  let b := i + 1
  let g := Nat.gcd M b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b hM
  let M' := M / g
  let b' := b / g
  have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hM (Nat.gcd_dvd_left M b)) hg_pos
  have hM_eq : M = g * M' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left M b)).symm
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right M b)).symm
  have hcop_Mb : Nat.Coprime M' b' := by
    have := Nat.coprime_div_gcd_div_gcd hg_pos
    simpa [M', b', g] using this
  let r' := (M' - b' % M') % M'
  have hcop_rM : Nat.Coprime r' M' := by
    have hsum : (b' + r') % M' = 0 := by
      dsimp [r']
      rw [Nat.add_mod, Nat.mod_mod]
      by_cases h0 : b' % M' = 0
      · simp [h0]
      · have hlt : b' % M' < M' := Nat.mod_lt b' hM'_pos
        have h1 : M' - b' % M' < M' := by omega
        rw [Nat.mod_eq_of_lt h1]
        have h2 : b' % M' + (M' - b' % M') = M' := by omega
        rw [h2, Nat.mod_self]
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd r' M' ∣ r' := Nat.gcd_dvd_left r' M'
    have hd2 : Nat.gcd r' M' ∣ M' := Nat.gcd_dvd_right r' M'
    have hd3 : Nat.gcd r' M' ∣ b' + r' := dvd_trans hd2 (Nat.dvd_of_mod_eq_zero hsum)
    have hd4 : Nat.gcd r' M' ∣ b' := (Nat.dvd_add_left hd1).mp hd3
    have hd5 : Nat.gcd r' M' ∣ Nat.gcd M' b' := Nat.dvd_gcd hd2 hd4
    rw [hcop_Mb.gcd_eq_one] at hd5
    exact Nat.eq_one_of_dvd_one hd5
  obtain ⟨c, hc, X₀, Y₀, _, _, hdens⟩ :=
    smooth_ap_density M' hM'_pos (2 * s + 1) (by omega)
  let Y_req : ℕ := max (max Y₀ g) ((M' * 2 ^ s) ^ 2)
  obtain ⟨T_cut, hT_cut⟩ := exists_nat_ge (4 * (M' : ℝ) / c)
  let N : ℕ := max (max (Y_req ^ s) (2 * (X₀ + b' + M'))) T_cut
  refine ⟨c * (M' : ℝ) / 4, by positivity, N, fun T hT => ?_⟩
  have hTY : Y_req ^ s ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTX : 2 * (X₀ + b' + M') ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTcut : T_cut ≤ T := le_trans (le_max_right _ _) hT
  set y := Nat.nthRoot s T
  have hy_ge_req : Y_req ≤ y := (Nat.le_nthRoot_iff (by omega : s ≠ 0)).mpr hTY
  have hy_ge_Y0 : Y₀ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy_ge_req
  have hy_ge_g : g ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy_ge_req
  have hy_ge_M2 : (M' * 2 ^ s) ^ 2 ≤ y := le_trans (le_max_right _ _) hy_ge_req
  have hy_pos : 1 ≤ y := by
    have h1 : 1 ≤ M' * 2 ^ s := Nat.mul_pos hM'_pos (Nat.pow_pos (by omega))
    have h2 : 1 ≤ (M' * 2 ^ s) ^ 2 := by nlinarith
    exact le_trans h2 hy_ge_M2
  have hT_lt_y1 : T < (y + 1) ^ s := by
    by_contra h
    push Not at h
    have hle : y + 1 ≤ y := (Nat.le_nthRoot_iff (by omega : s ≠ 0)).mpr h
    omega
  let X := M' * T - b'
  have hX_ge_X0 : X₀ ≤ X := by
    have : M' * T ≥ 1 * T := Nat.mul_le_mul_right T hM'_pos
    omega
  have hX_ge_half : (M' : ℝ) * (T : ℝ) / 2 ≤ (X : ℝ) := by
    have hb'_le : 2 * b' ≤ M' * T := by
      have : 1 * T ≤ M' * T := Nat.mul_le_mul_right T hM'_pos
      omega
    have hX_nat : M' * T ≤ 2 * X + 1 := by omega
    have h1 : (M' : ℝ) * (T : ℝ) - (b' : ℝ) = (X : ℝ) := by
      dsimp [X]
      rw [Nat.cast_sub (by omega : b' ≤ M' * T), Nat.cast_mul]
    have h2 : (2 : ℝ) * (b' : ℝ) ≤ (M' : ℝ) * (T : ℝ) := by exact_mod_cast hb'_le
    linarith
  have hX2_le : X ^ 2 ≤ y ^ (2 * s + 1) := by
    have h1 : X ≤ M' * (2 * y) ^ s := by
      have hX_le : X ≤ M' * T := Nat.sub_le _ _
      have h2y : y + 1 ≤ 2 * y := by omega
      have h3 : T ≤ (2 * y) ^ s := hT_lt_y1.le.trans (Nat.pow_le_pow_left h2y s)
      exact hX_le.trans (Nat.mul_le_mul_left M' h3)
    calc X ^ 2 ≤ (M' * (2 * y) ^ s) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (M' * 2 ^ s) ^ 2 * y ^ (2 * s) := by ring
      _ ≤ y * y ^ (2 * s) := Nat.mul_le_mul_right _ hy_ge_M2
      _ = y ^ (2 * s + 1) := by rw [_root_.pow_succ']
  have hdens_X := hdens y hy_ge_Y0 X hX_ge_X0 hX2_le r' hcop_rM
  -- Map smoothAP elements `m ≥ M'` injectively to `t = (m + b') / M' - 1 ∈ range T`
  let GoodM := ((Finset.Icc 1 X).filter fun m => m % M' = r' % M' ∧ Smooth y m).filter (fun m => M' ≤ m)
  let TargetT := (Finset.range T).filter fun t =>
    ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ≤ y
  let mapT : ℕ → ℕ := fun m => (m + b') / M' - 1
  have hdiv_exact : ∀ m ∈ GoodM, M' ∣ m + b' := by
    intro m hm
    have hmMod : m % M' = r' % M' := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hmMod]
    dsimp [r']
    rw [Nat.mod_mod]
    by_cases h0 : b' % M' = 0
    · simp [h0]
    · have hlt : b' % M' < M' := Nat.mod_lt b' hM'_pos
      have h1 : M' - b' % M' < M' := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : M' - b' % M' + b' % M' = M' := by omega
      rw [h2, Nat.mod_self]
  have hφ_eq : ∀ m ∈ GoodM, M * (mapT m + 1) - 1 - i = g * m := by
    intro m hm
    have hdvd := hdiv_exact m hm
    have hm_ge : M' ≤ m := (Finset.mem_filter.mp hm).2
    have hq_ge1 : 1 ≤ (m + b') / M' := Nat.div_pos (le_trans hm_ge (Nat.le_add_right m b')) hM'_pos
    have hq_mul : M' * (mapT m + 1) = m + b' := by
      dsimp [mapT]
      rw [Nat.sub_add_cancel hq_ge1]
      exact Nat.mul_div_cancel' hdvd
    have hMb : M * (mapT m + 1) = g * m + b := by
      calc M * (mapT m + 1) = g * (M' * (mapT m + 1)) := by rw [hM_eq, mul_assoc]
        _ = g * (m + b') := by rw [hq_mul]
        _ = g * m + g * b' := by ring
        _ = g * m + b := by rw [← hb_eq]
    dsimp [b] at hMb
    omega
  have hφ_maps : GoodM.image mapT ⊆ TargetT := by
    intro t ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
    have hmIcc := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hmSm := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2
    have hm_le_X : m ≤ X := (Finset.mem_Icc.mp hmIcc).2
    have hm_ge : M' ≤ m := (Finset.mem_filter.mp hm).2
    have hq_ge1 : 1 ≤ (m + b') / M' := Nat.div_pos (le_trans hm_ge (Nat.le_add_right m b')) hM'_pos
    have hq_le_T : (m + b') / M' ≤ T := by
      apply Nat.div_le_of_le_mul
      have : m + b' ≤ M' * T := by omega
      exact this
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [mapT]; omega), fun p hp hpdvd => ?_⟩
    rw [hφ_eq m hm] at hpdvd
    rcases hp.dvd_mul.mp hpdvd with hpg | hpm
    · exact (Nat.le_of_dvd hg_pos hpg).trans hy_ge_g
    · exact hmSm.2 p hp hpm
  have hφ_inj : Set.InjOn mapT (GoodM : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := hφ_eq m₁ hm₁
    have h2 := hφ_eq m₂ hm₂
    rw [heq] at h1
    exact Nat.eq_of_mul_eq_mul_left hg_pos (h1.symm.trans h2)
  have hgood_card : smoothAPCount X y M' r' ≤ GoodM.card + M' := by
    unfold smoothAPCount
    set S_all := (Finset.Icc 1 X).filter fun m => m % M' = r' % M' ∧ Smooth y m
    have hpart := Finset.card_filter_add_card_filter_not (s := S_all) (p := fun m => M' ≤ m)
    have hsmall_sub : S_all.filter (fun m => ¬ M' ≤ m) ⊆ Finset.range M' := by
      intro m hm
      have hlt : ¬ M' ≤ m := (Finset.mem_filter.mp hm).2
      exact Finset.mem_range.mpr (by omega)
    have hsmall_le : (S_all.filter (fun m => ¬ M' ≤ m)).card ≤ M' :=
      (Finset.card_le_card hsmall_sub).trans (by simp)
    have hGood_eq : S_all.filter (fun m => M' ≤ m) = GoodM := rfl
    rw [hGood_eq] at hpart
    omega
  have htarget_ge : GoodM.card ≤ TargetT.card := by
    calc GoodM.card = (GoodM.image mapT).card := (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ TargetT.card := Finset.card_le_card hφ_maps
  have hgood_r : (smoothAPCount X y M' r' : ℝ) - (M' : ℝ) ≤ (TargetT.card : ℝ) := by
    have : smoothAPCount X y M' r' ≤ TargetT.card + M' := by omega
    have hcast : (smoothAPCount X y M' r' : ℝ) ≤ (TargetT.card : ℝ) + (M' : ℝ) := by
      exact_mod_cast this
    linarith
  have hM'_small : (M' : ℝ) ≤ c * (M' : ℝ) * (T : ℝ) / 4 := by
    have h1 : 4 * (M' : ℝ) / c ≤ (T : ℝ) := hT_cut.trans (by exact_mod_cast hTcut)
    have h2 : 4 * (M' : ℝ) ≤ c * (T : ℝ) := by
      have := (div_le_iff₀ hc).mp h1
      linarith
    have hM'_ge1 : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'_pos
    nlinarith
  have hdens_T : c * (M' : ℝ) * (T : ℝ) / 2 ≤ (smoothAPCount X y M' r' : ℝ) := by
    have h1 : c * ((M' : ℝ) * (T : ℝ) / 2) ≤ c * (X : ℝ) :=
      mul_le_mul_of_nonneg_left hX_ge_half hc.le
    linarith
  have hfinal : c * (M' : ℝ) / 4 * (T : ℝ) ≤ (TargetT.card : ℝ) := by linarith
  exact hfinal

end OMA.Proof_Erdos396_R6_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1.H1 := by
  classical
  intro M k s hM hs
  have hsingle : ∀ i : ℕ, ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ T ≥ N,
      a * (T : ℝ) ≤ (((Finset.range T).filter fun t =>
        ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ≤ Nat.nthRoot s T).card : ℝ) :=
    fun i => OMA.Proof_Erdos396_R6_H2_R1_H1_R1_H1.single_offset_density M s i hM hs
  let a_fn : ℕ → ℝ := fun i => Classical.choose (hsingle i)
  have ha_pos : ∀ i, 0 < a_fn i := fun i => (Classical.choose_spec (hsingle i)).1
  let N_fn : ℕ → ℕ := fun i => Classical.choose (Classical.choose_spec (hsingle i)).2
  have hN_spec : ∀ i T, N_fn i ≤ T →
      a_fn i * (T : ℝ) ≤ (((Finset.range T).filter fun t =>
        ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ≤ Nat.nthRoot s T).card : ℝ) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hsingle i)).2
  have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  let a : ℝ := (Finset.range (k + 1)).inf' hne a_fn
  let N : ℕ := (Finset.range (k + 1)).sup N_fn
  refine ⟨a, ?_, N, fun T hT i hi => ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro i _
    exact ha_pos i
  · have hi_mem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    have ha_le : a ≤ a_fn i := Finset.inf'_le a_fn hi_mem
    have hN_le : N_fn i ≤ N := Finset.le_sup (f := N_fn) hi_mem
    have h1 := hN_spec i T (hN_le.trans hT)
    exact (mul_le_mul_of_nonneg_right ha_le (Nat.cast_nonneg T)).trans h1
