import OMAStatements.S_mo_470495
import Mathlib
open scoped ENNReal

namespace OMA470495

lemma Z1 (t : ℝ) (ht : 1 < t) :
    ENNReal.ofReal (riemannZeta (t : ℂ)).re = ∑' n : ℕ, ENNReal.ofReal ((n : ℝ) ^ (-t)) := by
  have hz := zeta_eq_tsum_one_div_nat_cpow (s := (t : ℂ)) (by simpa using ht)
  have e : ∀ n : ℕ, (1 : ℂ) / (n : ℂ) ^ (t : ℂ) = (((n : ℝ) ^ (-t) : ℝ) : ℂ) := by
    intro n
    rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg n), one_div]
    simp
  simp only [e] at hz
  rw [hz, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-t)) := Real.summable_nat_rpow.mpr (by linarith)
  exact ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs

lemma neglog_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at this
  have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  linarith

lemma Lg (t : ℝ) (ht : 1 < t) :
    ENNReal.ofReal (Real.log (riemannZeta (t : ℂ)).re) =
      ∑' p : ℕ, Set.indicator {p : ℕ | p.Prime}
        (fun p : ℕ => ∑' j : ℕ, ENNReal.ofReal (((p : ℝ) ^ (-t)) ^ (j + 1) / (j + 1))) p := by
  set a : ℕ → ℝ := fun p => -Real.log (1 - (p : ℝ) ^ (-t)) with ha
  have hx : ∀ p : Nat.Primes, 0 ≤ (p : ℝ) ^ (-t) ∧ (p : ℝ) ^ (-t) ≤ 1 / 2 := by
    intro p
    have p2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
    refine ⟨by positivity, ?_⟩
    calc (p : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (-t) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) p2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have ha0 : ∀ p : Nat.Primes, 0 ≤ a p := by
    intro p
    obtain ⟨h0, h1⟩ := hx p
    have : Real.log (1 - (p : ℝ) ^ (-t)) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    simp only [ha]; linarith
  have hsum : Summable (fun p : Nat.Primes => a p) := by
    have hs := (Nat.Primes.summable_rpow (r := -t)).mpr (by linarith)
    refine Summable.of_nonneg_of_le ha0 (fun p => ?_) (hs.mul_left 2)
    exact neglog_le _ (hx p).1 (hx p).2
  have hzeta : riemannZeta (t : ℂ) = ((Real.exp (∑' p : Nat.Primes, a p) : ℝ) : ℂ) := by
    rw [← riemannZeta_eulerProduct_exp_log (s := (t : ℂ)) (by simpa using ht)]
    rw [Complex.ofReal_exp, Complex.ofReal_tsum]
    congr 1
    apply tsum_congr
    intro p
    obtain ⟨h0, h1⟩ := hx p
    simp only [ha]
    rw [Complex.ofReal_neg, Complex.ofReal_log (by linarith), Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    simp
  rw [hzeta, Complex.ofReal_re, Real.log_exp, ENNReal.ofReal_tsum_of_nonneg ha0 hsum]
  rw [← tsum_subtype {p : ℕ | p.Prime}]
  apply tsum_congr
  intro p
  obtain ⟨h0, h1⟩ := hx p
  have habs : |(p : ℝ) ^ (-t)| < 1 := by rw [abs_of_nonneg h0]; linarith
  have hh := Real.hasSum_pow_div_log_of_abs_lt_one habs
  simp only [ha]
  rw [← hh.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hh.summable]

lemma mult (d : ℕ) (hd : d ≠ 0) (f : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (if d ∣ n then f n else 0) = ∑' b : ℕ, f (d * b) := by
  have hinj : Function.Injective (fun b : ℕ => d * b) := fun x y h =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h
  rw [← hinj.tsum_eq (f := fun n => if d ∣ n then f n else 0)]
  · simp
  · intro n hn
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
    exact ⟨n / d, Nat.mul_div_cancel' hn.1⟩

lemma omega_eq (n : ℕ) (hn : n ≠ 0) :
    (ArithmeticFunction.cardFactors n : ℝ≥0∞) =
      ∑' p : ℕ, (if p.Prime then ∑' m : ℕ, (if p ^ (m + 1) ∣ n then (1 : ℝ≥0∞) else 0) else 0) := by
  have inner : ∀ p : ℕ, p.Prime →
      ∑' m : ℕ, (if p ^ (m + 1) ∣ n then (1 : ℝ≥0∞) else 0) = (n.factorization p : ℝ≥0∞) := by
    intro p hp
    have e : ∀ m, (p ^ (m + 1) ∣ n ↔ m ∈ Finset.range (n.factorization p)) := by
      intro m
      rw [hp.pow_dvd_iff_le_factorization hn, Finset.mem_range]
      omega
    simp only [e]
    rw [tsum_eq_sum (s := Finset.range (n.factorization p))]
    · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, Finset.card_range]
      simp
    · intro m hm; simp [hm]
  rw [tsum_eq_sum (s := n.primeFactors)]
  · rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
      Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [if_pos (Nat.prime_of_mem_primeFactors hp), inner p (Nat.prime_of_mem_primeFactors hp)]
  · intro p hp
    by_cases hpp : p.Prime
    · rw [if_pos hpp, inner p hpp]
      have : n.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
      simp [this]
    · simp [hpp]

lemma totient_sum (x : ℝ) (hx0 : 0 ≤ x) (N : ℕ) (hN : N ≠ 0) :
    ∑' a : ℕ, (if a ∣ N then ENNReal.ofReal ((Nat.totient a : ℝ) * x ^ N / N) else 0) =
      ENNReal.ofReal (x ^ N) := by
  rw [tsum_eq_sum (s := N.divisors)]
  · have : ∀ a ∈ N.divisors, (if a ∣ N then ENNReal.ofReal ((Nat.totient a : ℝ) * x ^ N / N) else 0)
        = ENNReal.ofReal ((Nat.totient a : ℝ) * x ^ N / N) := by
      intro a ha; rw [if_pos (Nat.dvd_of_mem_divisors ha)]
    rw [Finset.sum_congr rfl this, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => by positivity),
      ← Finset.sum_div, ← Finset.sum_mul]
    congr 1
    have h := Nat.sum_totient N
    have h' : (∑ a ∈ N.divisors, (Nat.totient a : ℝ)) = N := by exact_mod_cast h
    rw [h']
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    field_simp
  · intro a ha
    have : ¬ a ∣ N := fun h => ha (Nat.mem_divisors.mpr ⟨h, hN⟩)
    simp [this]

lemma phi_sum (x : ℝ) (hx0 : 0 ≤ x) :
    ∑' k : ℕ, ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1)) *
        ∑' j : ℕ, ENNReal.ofReal ((x ^ (k + 1)) ^ (j + 1) / (j + 1)) =
      ∑' m : ℕ, ENNReal.ofReal (x ^ (m + 1)) := by
  set S : ℕ → ℝ≥0∞ := fun N =>
    ∑' a : ℕ, (if a ∣ N then ENNReal.ofReal ((Nat.totient a : ℝ) * x ^ N / N) else 0) with hS
  have hS0 : S 0 = 0 := by simp [hS]
  have hR : ∑' m : ℕ, ENNReal.ofReal (x ^ (m + 1)) = ∑' N, S N := by
    conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable, hS0, zero_add]
    apply tsum_congr; intro m
    exact (totient_sum x hx0 (m + 1) (by omega)).symm
  rw [hR, hS]
  rw [ENNReal.tsum_comm]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.totient_zero, CharP.cast_eq_zero, zero_mul, zero_div, ENNReal.ofReal_zero,
    ite_self, tsum_zero, zero_add]
  apply tsum_congr; intro k
  rw [mult (k + 1) (by omega)]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [mul_zero, pow_zero, Nat.cast_zero, div_zero, ENNReal.ofReal_zero, zero_add]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr; intro j
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [← pow_mul]
  field_simp

lemma omega_total (s : ℝ) (hs : 1 < s) :
    ∑' n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ) ^ s) =
      ENNReal.ofReal (riemannZeta (s : ℂ)).re *
        ∑' p : ℕ, (if p.Prime then ∑' m : ℕ, ENNReal.ofReal (((p : ℝ) ^ (-s)) ^ (m + 1)) else 0) := by
  have term : ∀ n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ) ^ s) =
      ∑' p : ℕ, (if p.Prime then ∑' m : ℕ,
        (if p ^ (m + 1) ∣ n then ENNReal.ofReal ((n : ℝ) ^ (-s)) else 0) else 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    · rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, omega_eq n hn.ne',
        ← ENNReal.tsum_mul_right]
      apply tsum_congr; intro p
      split_ifs with hp
      · rw [← ENNReal.tsum_mul_right]
        apply tsum_congr; intro m
        split_ifs <;> simp
      · simp
  rw [tsum_congr term, ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  apply tsum_congr; intro p
  by_cases hp : p.Prime
  · simp only [if_pos hp]
    rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
    apply tsum_congr; intro m
    rw [mult (p ^ (m + 1)) (pow_ne_zero _ hp.ne_zero)]
    have e : ∀ b : ℕ, ENNReal.ofReal (((p ^ (m + 1) * b : ℕ) : ℝ) ^ (-s)) =
        ENNReal.ofReal (((p : ℝ) ^ (-s)) ^ (m + 1)) * ENNReal.ofReal ((b : ℝ) ^ (-s)) := by
      intro b
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg p)]
      ring_nf
    simp only [e]
    rw [ENNReal.tsum_mul_left, ← Z1 s hs, mul_comm]
  · simp [hp]

lemma geom_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    ∑' m : ℕ, ENNReal.ofReal (x ^ (m + 1)) ≤ ENNReal.ofReal (2 * x) := by
  have hs : Summable (fun m : ℕ => x ^ (m + 1)) := by
    simp only [pow_succ]
    exact (summable_geometric_of_lt_one h0 (by linarith)).mul_right x
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]
  apply ENNReal.ofReal_le_ofReal
  have : ∑' m : ℕ, x ^ (m + 1) = x * (1 - x)⁻¹ := by
    simp only [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one h0 (by linarith), mul_comm]
  rw [this]
  have hp : 0 < 1 - x := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  nlinarith

theorem mainT : ∀ s : ℝ, 1 < s →
      ((∑' n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ)^s)) =
        ENNReal.ofReal (riemannZeta (s : ℂ)).re *
          ∑' k : ℕ, ENNReal.ofReal
            ((Nat.totient (k + 1) : ℝ) / (k + 1) *
              Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re)) ∧
      (∑' n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ)^s)) ≠ ⊤ := by
  intro s hs
  have hx : ∀ p : ℕ, p.Prime → 0 ≤ (p : ℝ) ^ (-s) ∧ (p : ℝ) ^ (-s) ≤ 1 / 2 := by
    intro p hp
    have p2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    refine ⟨by positivity, ?_⟩
    calc (p : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) p2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have hX : ∑' k : ℕ, ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1) *
        Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re) =
      ∑' p : ℕ, (if p.Prime then ∑' m : ℕ, ENNReal.ofReal (((p : ℝ) ^ (-s)) ^ (m + 1)) else 0) := by
    have e1 : ∀ k : ℕ, ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1) *
        Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re) =
        ∑' p : ℕ, ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1)) *
          (if p.Prime then ∑' j : ℕ,
            ENNReal.ofReal ((((p : ℝ) ^ (-s)) ^ (k + 1)) ^ (j + 1) / (j + 1)) else 0) := by
      intro k
      have hk : 1 < s * ((k : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
        nlinarith
      rw [ENNReal.ofReal_mul (by positivity), Lg _ hk, ← ENNReal.tsum_mul_left]
      apply tsum_congr; intro p
      rw [Set.indicator_apply]
      simp only [Set.mem_ofPred_eq]
      split_ifs with hp
      · congr 1; apply tsum_congr; intro j
        congr 3
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
        push_cast; ring_nf
      · rfl
    rw [tsum_congr e1, ENNReal.tsum_comm]
    apply tsum_congr; intro p
    by_cases hp : p.Prime
    · simp only [if_pos hp]
      exact phi_sum _ (hx p hp).1
    · simp [hp]
  have hfin : ∑' p : ℕ, (if p.Prime then ∑' m : ℕ, ENNReal.ofReal (((p : ℝ) ^ (-s)) ^ (m + 1))
      else 0) ≠ ⊤ := by
    have hsum := (Nat.Primes.summable_rpow (r := -s)).mpr (by linarith)
    have hle : ∑' p : ℕ, (if p.Prime then ∑' m : ℕ, ENNReal.ofReal (((p : ℝ) ^ (-s)) ^ (m + 1))
        else 0) ≤ ∑' p : ℕ, Set.indicator {p : ℕ | p.Prime}
          (fun p : ℕ => ENNReal.ofReal (2 * (p : ℝ) ^ (-s))) p := by
      apply ENNReal.tsum_le_tsum; intro p
      rw [Set.indicator_apply]
      simp only [Set.mem_ofPred_eq]
      split_ifs with hp
      · exact geom_le _ (hx p hp).1 (hx p hp).2
      · exact le_rfl
    refine ne_top_of_le_ne_top ?_ hle
    rw [← tsum_subtype {p : ℕ | p.Prime} (fun p : ℕ => ENNReal.ofReal (2 * (p : ℝ) ^ (-s)))]
    show ∑' p : Nat.Primes, ENNReal.ofReal (2 * ((p : ℕ) : ℝ) ^ (-s)) ≠ ⊤
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) (hsum.mul_left 2)]
    exact ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · rw [omega_total s hs, hX]
  · rw [omega_total s hs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin

end OMA470495

open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_470495.main := OMA470495.mainT
