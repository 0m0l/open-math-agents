import OMAReductions.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas

-- Step Green65.green_65.variants.prime_minus_one.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @chikchikchak

/-!
Green's Corollary 6.4 (B. Green, On Sarkozy's theorem for shifted primes, arXiv:2206.08001): the pointwise
bounds |Lambda_T(m)| << m^eps T^eps and |F_{chi,T}(m)| << m^eps T^eps for primitive chi, proved in full.
Ingredients: the divisor bound tau(n) << n^eps and n/phi(n) ≤ tau(n); the Ramanujan sum formula
c_q(m) = sum over d | q of mu(d) [q/d | m] q/d; the Ramanujan series bound via phi(ek) ≥ phi(e) phi(k);
|tau(chi)|^2 = q for primitive chi (Fourier inversion on ZMod q) and the twisted Gauss sum chi^-1(m) tau(chi);
and the Chinese remainder factorization of the sum over b mod q r' for coprime q, r'.
-/

open Real Finset
open scoped FourierTransform ArithmeticFunction.Moebius

namespace Cor64


/-- `a + 1 ≤ M 2^(a ε)` with `M = max 1 (1/(ε log 2))`. -/
lemma succ_le_two_rpow (ε : ℝ) (hε : 0 < ε) (a : ℕ) :
    (a : ℝ) + 1 ≤ max 1 (1 / (ε * log 2)) * (2 : ℝ) ^ ((a : ℝ) * ε) := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hx : 0 < ε * log 2 := mul_pos hε hl
  have h2 : (2 : ℝ) ^ ((a : ℝ) * ε) = exp ((a : ℝ) * (ε * log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have hexp : 1 + (a : ℝ) * (ε * log 2) ≤ (2 : ℝ) ^ ((a : ℝ) * ε) := by
    rw [h2]; linarith [Real.add_one_le_exp ((a : ℝ) * (ε * log 2))]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rcases le_or_gt (ε * log 2) 1 with h | h
  · have hM : max 1 (1 / (ε * log 2)) = 1 / (ε * log 2) :=
      max_eq_right (by rw [le_div_iff₀ hx]; linarith)
    rw [hM]
    calc (a : ℝ) + 1 ≤ 1 / (ε * log 2) * (1 + (a : ℝ) * (ε * log 2)) := by
          have e : 1 / (ε * log 2) * (1 + (a : ℝ) * (ε * log 2)) = 1 / (ε * log 2) + a := by
            field_simp
          have : 1 ≤ 1 / (ε * log 2) := by rw [le_div_iff₀ hx]; linarith
          linarith
      _ ≤ 1 / (ε * log 2) * (2 : ℝ) ^ ((a : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  · calc (a : ℝ) + 1 ≤ 1 + (a : ℝ) * (ε * log 2) := by nlinarith
      _ ≤ (2 : ℝ) ^ ((a : ℝ) * ε) := hexp
      _ ≤ max 1 (1 / (ε * log 2)) * (2 : ℝ) ^ ((a : ℝ) * ε) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)

/-- The divisor bound `τ(n) ≤ C_ε n^ε`. -/
theorem card_divisors_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (#n.divisors : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set M : ℝ := max 1 (1 / (ε * log 2)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set B : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ with hB
  refine ⟨M ^ B, one_le_pow₀ hM1, fun n hn => ?_⟩
  rw [Nat.card_divisors hn]
  push_cast
  -- n^ε as a product over prime factors
  have hnε : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ((n.factorization p : ℝ) * ε)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Nat.prod_factorization_eq_prod_primeFactors, Nat.cast_prod, ← Real.finsetProd_rpow]
    · refine Finset.prod_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    · intro p _; positivity
  set f : ℕ → ℝ := fun p => if p < B then M else 1 with hf
  have hpt : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      f p * (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    set a := n.factorization p
    by_cases hpB : p < B
    · simp only [hf, hpB, if_true]
      refine (succ_le_two_rpow ε hε a).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
    · simp only [hf, hpB, if_false, one_mul]
      have hBp : (2 : ℝ) ^ (1 / ε) ≤ p := by
        have := Nat.le_ceil ((2 : ℝ) ^ (1 / ε)); rw [← hB] at this
        have : (B : ℝ) ≤ p := by exact_mod_cast not_lt.mp hpB
        linarith
      have hpε : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hBp hε.le
      calc (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
            have := Nat.lt_two_pow_self (n := a)
            exact_mod_cast this
        _ ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by norm_num) hpε a
        _ = (p : ℝ) ^ ((a : ℝ) * ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have hprod : ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      (∏ p ∈ n.primeFactors, f p) * (n : ℝ) ^ ε := by
    rw [hnε, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun p _ => by positivity) hpt
  have hfprod : ∏ p ∈ n.primeFactors, f p ≤ M ^ B := by
    have hsplit : ∏ p ∈ n.primeFactors, f p = ∏ p ∈ n.primeFactors.filter (· < B), M := by
      rw [Finset.prod_filter]
    rw [hsplit, Finset.prod_const]
    apply pow_le_pow_right₀ hM1
    calc #(n.primeFactors.filter (· < B)) ≤ #(Finset.range B) := by
          apply Finset.card_le_card
          intro p hp; simp only [Finset.mem_filter] at hp; exact Finset.mem_range.mpr hp.2
      _ = B := Finset.card_range B
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      (∏ p ∈ n.primeFactors, f p) * (n : ℝ) ^ ε := hprod
    _ ≤ M ^ B * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hfprod (by positivity)

/-- `n / φ(n) ≤ τ(n)`. -/
theorem div_totient_le_card_divisors (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) / (Nat.totient n : ℝ) ≤ #n.divisors := by
  have hφ : 0 < Nat.totient n := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hφr : (0 : ℝ) < Nat.totient n := by exact_mod_cast hφ
  have key := Nat.totient_mul_prod_primeFactors n
  have hsub : ∀ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := fun p hp =>
    by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have keyR : (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) key
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this, Finset.prod_congr rfl hsub]
  have hpos : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  have h1 : (n : ℝ) / Nat.totient n = (∏ p ∈ n.primeFactors, (p : ℝ)) /
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [div_eq_div_iff hφr.ne' hpos.ne']
    linear_combination -keyR
  rw [h1, div_le_iff₀ hpos, Nat.card_divisors hn]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    positivity) fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have ha : (1 : ℝ) ≤ n.factorization p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
  nlinarith



/-- `e(x) = 1` exactly at the integers. -/
lemma e_eq_one_iff (x : ℝ) : (𝐞 x : ℂ) = 1 ↔ ∃ n : ℤ, x = n := by
  rw [Real.fourierChar_apply, Complex.exp_eq_one_iff]
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : ((2 * π * x : ℝ) : ℂ) = ((2 * π * n : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]; push_cast; ring
    have h3 := Complex.ofReal_injective h2
    have h4 : (2 * π) * x = (2 * π) * (n : ℝ) := by linarith
    exact mul_left_cancel₀ hπ h4
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- The sum of `e(b m / k)` over `b < k` is `k` if `k ∣ m` and `0` otherwise. -/
lemma sum_e_range (k m : ℕ) (hk : 0 < k) :
    ∑ b ∈ range k, (𝐞 ((b : ℝ) * m / k) : ℂ) = if k ∣ m then (k : ℂ) else 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  set ζ : ℂ := (𝐞 ((m : ℝ) / k) : ℂ) with hζ
  have hpow : ∀ b : ℕ, (𝐞 ((b : ℝ) * m / k) : ℂ) = ζ ^ b := by
    intro b
    rw [hζ, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_div_assoc]
  simp_rw [hpow]
  split_ifs with hdvd
  · obtain ⟨j, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [hζ, e_eq_one_iff]
      exact ⟨j, by rw [Nat.cast_mul, mul_div_cancel_left₀ _ hk']; norm_cast⟩
    rw [hζ1]; simp
  · have hζk : ζ ^ k = 1 := by
      rw [hζ, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_div_cancel₀ _ hk',
        e_eq_one_iff]
      exact ⟨m, by norm_cast⟩
    have hζne : ζ ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := (e_eq_one_iff _).mp h
      apply hdvd
      have hm : (m : ℝ) = n * k := by rw [← hn]; field_simp
      have hmZ : (m : ℤ) = n * k := by exact_mod_cast hm
      have : (k : ℤ) ∣ (m : ℤ) := ⟨n, by rw [hmZ]; ring⟩
      exact_mod_cast this
    rw [geom_sum_eq hζne, hζk, sub_self, zero_div]

/-- Coprimality as a Möbius sum over common divisors. -/
lemma coprime_indicator (a q : ℕ) :
    (if a.Coprime q then (1 : ℂ) else 0) = ∑ d ∈ (Nat.gcd a q).divisors, (μ d : ℂ) := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f (Nat.gcd a q))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] at h
  rw [h]

/-- Reindexing the multiples of `d` below `q`. -/
lemma sum_filter_dvd_range (q d : ℕ) (hd : 0 < d) (hdq : d ∣ q) (g : ℕ → ℂ) :
    ∑ a ∈ (range q).filter (d ∣ ·), g a = ∑ b ∈ range (q / d), g (d * b) := by
  symm
  refine Finset.sum_nbij' (fun b => d * b) (fun a => a / d) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hb ⊢
    refine ⟨?_, dvd_mul_right d b⟩
    obtain ⟨k, rfl⟩ := hdq
    rw [Nat.mul_div_cancel_left _ hd] at hb
    exact Nat.mul_lt_mul_of_pos_left hb hd
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact Nat.div_lt_div_of_lt_of_dvd hdq ha.1
  · intro b _
    simp [Nat.mul_div_cancel_left _ hd]
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
    exact Nat.mul_div_cancel' ha.2
  · intro b _; rfl

/-- The Ramanujan sum as a Möbius sum. -/
lemma ramanujan_eq (q m : ℕ) (hq : 0 < q) :
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), (𝐞 ((a : ℝ) * m / q) : ℂ) =
      ∑ d ∈ q.divisors, (μ d : ℂ) * (if q / d ∣ m then ((q / d : ℕ) : ℂ) else 0) := by
  rw [Finset.sum_filter]
  have h1 : ∀ a ∈ range q, (if a.Coprime q then (𝐞 ((a : ℝ) * m / q) : ℂ) else 0) =
      ∑ d ∈ (Nat.gcd a q).divisors, (μ d : ℂ) * (𝐞 ((a : ℝ) * m / q) : ℂ) := by
    intro a _
    rw [← Finset.sum_mul, ← coprime_indicator]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := q.divisors) (s' := fun d => (range q).filter (d ∣ ·))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← Finset.mul_sum, sum_filter_dvd_range q d hd0 hdq]
    have hqd : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
    have hre : ∀ b : ℕ, (𝐞 (((d * b : ℕ) : ℝ) * m / q) : ℂ) = (𝐞 ((b : ℝ) * m / ((q / d : ℕ) : ℝ)) : ℂ) := by
      intro b
      congr 2
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      rw [Nat.cast_div hdq hd', Nat.cast_mul]
      field_simp
    simp_rw [hre]
    rw [sum_e_range (q / d) m hqd]
  · intro a d
    simp only [Finset.mem_range, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨ha, hd1, -⟩
      exact ⟨⟨ha, hd1.trans (Nat.gcd_dvd_left a q)⟩, hd1.trans (Nat.gcd_dvd_right a q), hq.ne'⟩
    · rintro ⟨⟨ha, hda⟩, hdq, -⟩
      exact ⟨ha, Nat.dvd_gcd hda hdq, (Nat.gcd_pos_of_pos_right a hq).ne'⟩

/-- `|c_q(m)| ≤ ∑_{e | gcd(q, m)} e`. -/
theorem norm_ramanujan_le (q m : ℕ) (hq : 0 < q) :
    ‖∑ a ∈ (range q).filter (fun a => a.Coprime q), (𝐞 ((a : ℝ) * m / q) : ℂ)‖ ≤
      ∑ e ∈ q.divisors.filter (· ∣ m), (e : ℝ) := by
  rw [ramanujan_eq q m hq]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ d ∈ q.divisors, ‖(μ d : ℂ) * (if q / d ∣ m then ((q / d : ℕ) : ℂ) else 0)‖ ≤
      (if q / d ∣ m then ((q / d : ℕ) : ℝ) else 0) := by
    intro d _
    rw [norm_mul]
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    split_ifs
    · rw [Complex.norm_natCast]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hμ
    · simp
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Nat.sum_div_divisors q (fun e => if e ∣ m then (e : ℝ) else 0), Finset.sum_filter]


/-- Sum over multiples of `e` in `[1, Q]`, reindexed. -/
lemma sum_mult_le (Q e : ℕ) (he : 0 < e) :
    ∑ q ∈ (Icc 1 Q).filter (e ∣ ·), (e : ℝ) / (Nat.totient q : ℝ) ≤
      (e : ℝ) / (Nat.totient e : ℝ) * ∑ k ∈ Icc 1 Q, 1 / (Nat.totient k : ℝ) := by
  have hre : ∑ q ∈ (Icc 1 Q).filter (e ∣ ·), (e : ℝ) / (Nat.totient q : ℝ) =
      ∑ k ∈ (Icc 1 Q).filter (fun k => e * k ≤ Q), (e : ℝ) / (Nat.totient (e * k) : ℝ) := by
    refine Finset.sum_nbij' (fun q => q / e) (fun k => e * k) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hq
      rw [Nat.mul_div_cancel_left _ he]
      refine ⟨⟨?_, ?_⟩, h2⟩
      · rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; simp at h1
        · exact hk
      · exact le_trans (Nat.le_mul_of_pos_left k he) h2
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨Nat.mul_pos he hk.1.1, hk.2⟩, dvd_mul_right e k⟩
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter] at hq
      exact Nat.mul_div_cancel' hq.2
    · intro k _
      simp [Nat.mul_div_cancel_left _ he]
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter] at hq
      rw [Nat.mul_div_cancel' hq.2]
  rw [hre, Finset.mul_sum]
  have hsub : (Icc 1 Q).filter (fun k => e * k ≤ Q) ⊆ Icc 1 Q := Finset.filter_subset _ _
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun k _ _ => ?_)
  · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hφe : (0 : ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr he
    have hφk : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr hk1
    have hsup : (Nat.totient e : ℝ) * Nat.totient k ≤ Nat.totient (e * k) := by
      exact_mod_cast Nat.totient_super_multiplicative e k
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    rw [mul_one_div, div_div]
    exact div_le_div_of_nonneg_left he0 (mul_pos hφe hφk) hsup
  · have : (0 : ℝ) ≤ e / Nat.totient e := by positivity
    positivity

/-- Ramanujan series with coefficients of size at most `1/φ(q)`. -/
theorem ramanujan_series_le (Q m : ℕ) (hm : 0 < m) (S : Finset ℕ) (hS : S ⊆ Icc 1 Q)
    (v : ℕ → ℂ) (hv : ∀ q ∈ S, ‖v q‖ ≤ 1 / (Nat.totient q : ℝ)) :
    ‖∑ q ∈ S, v q * ∑ a ∈ (range q).filter (fun a => a.Coprime q), (𝐞 ((a : ℝ) * m / q) : ℂ)‖ ≤
      ∑ e ∈ m.divisors, (e : ℝ) / (Nat.totient e : ℝ) * ∑ k ∈ Icc 1 Q, 1 / (Nat.totient k : ℝ) := by
  have hpos : ∀ q ∈ Icc 1 Q, 0 < q := fun q hq => (Finset.mem_Icc.mp hq).1
  -- termwise
  have h1 : ∀ q ∈ S, ‖v q * ∑ a ∈ (range q).filter (fun a => a.Coprime q), (𝐞 ((a : ℝ) * m / q) : ℂ)‖ ≤
      ∑ e ∈ q.divisors.filter (· ∣ m), (e : ℝ) / (Nat.totient q : ℝ) := by
    intro q hq
    rw [norm_mul, ← Finset.sum_div]
    have hr := norm_ramanujan_le q m (hpos q (hS hq))
    calc ‖v q‖ * ‖∑ a ∈ (range q).filter (fun a => a.Coprime q), (𝐞 ((a : ℝ) * m / q) : ℂ)‖
        ≤ 1 / (Nat.totient q : ℝ) * ∑ e ∈ q.divisors.filter (· ∣ m), (e : ℝ) :=
          mul_le_mul (hv q hq) hr (norm_nonneg _) (by positivity)
      _ = (∑ e ∈ q.divisors.filter (· ∣ m), (e : ℝ)) / (Nat.totient q : ℝ) := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  -- extend to all of [1, Q]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS fun q _ _ => by positivity).trans ?_
  -- swap
  have hswap : ∑ q ∈ Icc 1 Q, ∑ e ∈ q.divisors.filter (· ∣ m), (e : ℝ) / (Nat.totient q : ℝ) =
      ∑ e ∈ m.divisors, ∑ q ∈ (Icc 1 Q).filter (e ∣ ·), (e : ℝ) / (Nat.totient q : ℝ) := by
    refine Finset.sum_comm' fun q e => ?_
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hq1, hq2⟩, ⟨heq, _⟩, hem⟩
      exact ⟨⟨⟨hq1, hq2⟩, heq⟩, hem, hm.ne'⟩
    · rintro ⟨⟨⟨hq1, hq2⟩, heq⟩, hem, _⟩
      exact ⟨⟨hq1, hq2⟩, ⟨heq, by omega⟩, hem⟩
  rw [hswap]
  exact Finset.sum_le_sum fun e he => sum_mult_le Q e (Nat.pos_of_mem_divisors he)


/-- `∑_{k ≤ Q} 1/φ(k) ≤ C Q^(2δ)`. -/
theorem sum_inv_totient_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℕ, 1 ≤ Q → ∑ k ∈ Icc 1 Q, 1 / (Nat.totient k : ℝ) ≤ C * (Q : ℝ) ^ (2 * δ) := by
  obtain ⟨C, hC1, hC⟩ := card_divisors_le_rpow δ hδ
  refine ⟨C * (1 + 1 / δ), by positivity, fun Q hQ => ?_⟩
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQδ : 1 ≤ (Q : ℝ) ^ δ := Real.one_le_rpow hQ1 hδ.le
  -- termwise: 1/φ(k) ≤ C Q^δ / k
  have h1 : ∀ k ∈ Icc 1 Q, 1 / (Nat.totient k : ℝ) ≤ C * (Q : ℝ) ^ δ * (1 / (k : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkQ : k ≤ Q := (Finset.mem_Icc.mp hk).2
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr hk1
    have hdiv := div_totient_le_card_divisors k (by omega)
    have hτ := hC k (by omega)
    have hkδ : (k : ℝ) ^ δ ≤ (Q : ℝ) ^ δ :=
      Real.rpow_le_rpow hk0.le (by exact_mod_cast hkQ) hδ.le
    calc 1 / (Nat.totient k : ℝ) = (k : ℝ) / Nat.totient k * (1 / (k : ℝ)) := by
          field_simp
      _ ≤ C * (Q : ℝ) ^ δ * (1 / (k : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (k : ℝ) / Nat.totient k ≤ #k.divisors := hdiv
            _ ≤ C * (k : ℝ) ^ δ := hτ
            _ ≤ C * (Q : ℝ) ^ δ := mul_le_mul_of_nonneg_left hkδ (by linarith)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  -- harmonic sum
  have hH : ∑ k ∈ Icc 1 Q, 1 / (k : ℝ) ≤ 1 + (Q : ℝ) ^ δ / δ := by
    have e1 : ∑ k ∈ Icc 1 Q, 1 / (k : ℝ) = ((harmonic Q : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    rw [e1]
    refine (harmonic_le_one_add_log Q).trans ?_
    have := Real.log_le_rpow_div hQ0.le hδ
    linarith
  have hfin : 1 + (Q : ℝ) ^ δ / δ ≤ (1 + 1 / δ) * (Q : ℝ) ^ δ := by
    rw [add_mul, one_mul, div_eq_mul_one_div, mul_comm ((Q : ℝ) ^ δ)]
    linarith
  calc C * (Q : ℝ) ^ δ * ∑ k ∈ Icc 1 Q, 1 / (k : ℝ) ≤ C * (Q : ℝ) ^ δ * ((1 + 1 / δ) * (Q : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left (hH.trans hfin) (by positivity)
    _ = C * (1 + 1 / δ) * ((Q : ℝ) ^ δ * (Q : ℝ) ^ δ) := by ring
    _ = C * (1 + 1 / δ) * (Q : ℝ) ^ (2 * δ) := by rw [← Real.rpow_add hQ0]; ring_nf

/-- `∑_{e | m} e/φ(e) ≤ C m^(2δ)`. -/
theorem sum_divisors_div_totient_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ∑ e ∈ m.divisors, (e : ℝ) / (Nat.totient e : ℝ) ≤
      C * (m : ℝ) ^ (2 * δ) := by
  obtain ⟨C, hC1, hC⟩ := card_divisors_le_rpow δ hδ
  refine ⟨C * C, by positivity, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∀ e ∈ m.divisors, (e : ℝ) / (Nat.totient e : ℝ) ≤ C * (m : ℝ) ^ δ := by
    intro e he
    have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
    have hem : (e : ℝ) ≤ m := by exact_mod_cast Nat.divisor_le he
    refine (div_totient_le_card_divisors e he0).trans ((hC e he0).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg e) hem hδ.le) (by linarith)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (#m.divisors : ℝ) * (C * (m : ℝ) ^ δ) ≤ (C * (m : ℝ) ^ δ) * (C * (m : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_right (hC m (by omega)) (by positivity)
    _ = C * C * ((m : ℝ) ^ δ * (m : ℝ) ^ δ) := by ring
    _ = C * C * (m : ℝ) ^ (2 * δ) := by rw [← Real.rpow_add hm0]; ring_nf

/-- Green's Corollary 6.4 for `Λ_T` (the principal character). -/
theorem lambdaT_le (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 1 ≤ m →
      ‖((∑ q ∈ Icc 1 ⌊T⌋₊, (μ q / Nat.totient q : ℂ) *
          ∑ a ∈ range q with a.Coprime q, (𝐞 (a * m / q) : ℂ)) : ℂ)‖ ≤ D * (m : ℝ) ^ ε * T ^ ε := by
  obtain ⟨C1, hC1, h1⟩ := sum_divisors_div_totient_le (ε / 2) (by positivity)
  obtain ⟨C2, hC2, h2⟩ := sum_inv_totient_le (ε / 2) (by positivity)
  refine ⟨C1 * C2, by positivity, fun T hT m hm => ?_⟩
  have hQ : 1 ≤ ⌊T⌋₊ := (Nat.one_le_floor_iff T).mpr hT
  have hQT : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hv : ∀ q ∈ Icc 1 ⌊T⌋₊, ‖(μ q / Nat.totient q : ℂ)‖ ≤ 1 / (Nat.totient q : ℝ) := by
    intro q _
    rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
      (Nat.cast_nonneg _)
  have hs := ramanujan_series_le ⌊T⌋₊ m hm (Icc 1 ⌊T⌋₊) (subset_refl _)
    (fun q => (μ q / Nat.totient q : ℂ)) hv
  refine hs.trans ?_
  rw [← Finset.sum_mul]
  have e2 : (m : ℝ) ^ (2 * (ε / 2)) = (m : ℝ) ^ ε := by ring_nf
  have e3 : (⌊T⌋₊ : ℝ) ^ (2 * (ε / 2)) = (⌊T⌋₊ : ℝ) ^ ε := by ring_nf
  have hA := h1 m hm
  have hB := h2 ⌊T⌋₊ hQ
  rw [e2] at hA; rw [e3] at hB
  have hTT : (⌊T⌋₊ : ℝ) ^ ε ≤ T ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) hQT hε.le
  have hS0 : 0 ≤ ∑ k ∈ Icc 1 ⌊T⌋₊, 1 / (Nat.totient k : ℝ) := by positivity
  calc (∑ e ∈ m.divisors, (e : ℝ) / (Nat.totient e : ℝ)) * ∑ k ∈ Icc 1 ⌊T⌋₊, 1 / (Nat.totient k : ℝ)
      ≤ (C1 * (m : ℝ) ^ ε) * (C2 * (⌊T⌋₊ : ℝ) ^ ε) :=
        mul_le_mul hA hB hS0 (by positivity)
    _ ≤ (C1 * (m : ℝ) ^ ε) * (C2 * T ^ ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTT hC2) (by positivity)
    _ = C1 * C2 * (m : ℝ) ^ ε * T ^ ε := by ring


section gauss
variable {N : ℕ} [NeZero N]

open ZMod DirichletCharacter in
/-- `conj τ(χ) τ(χ) = N` for a primitive character. -/
theorem gaussSum_conj_mul_self (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    (starRingEnd ℂ) (gaussSum χ stdAddChar) * gaussSum χ stdAddChar = N := by
  set τ := gaussSum χ stdAddChar with hτ
  have hχinv : χ⁻¹.IsPrimitive := by
    unfold DirichletCharacter.IsPrimitive at hχ ⊢; rw [conductor_inv]; exact hχ
  -- Fourier inversion at 1
  have h1 := congrFun (ZMod.dft_dft (fun x : ZMod N => χ x)) 1
  have hF : (ZMod.dft (fun x : ZMod N => χ x)) = fun k => χ⁻¹ (-k) * τ :=
    funext fun k => hχ.fourierTransform_eq_inv_mul_gaussSum k
  rw [hF, ZMod.dft_mul_const] at h1
  have hneg := congrFun (ZMod.dft_comp_neg (fun x : ZMod N => χ⁻¹ x)) 1
  beta_reduce at h1
  rw [hneg, hχinv.fourierTransform_eq_inv_mul_gaussSum (-1), inv_inv, neg_neg, map_one, one_mul]
    at h1
  -- τ(χ⁻¹) = χ(-1) conj τ(χ)
  have hm1 : χ (-1) * χ⁻¹ (-1) = 1 := by
    rw [MulChar.inv_apply_eq_inv']
    have h2 : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
    have h0 : χ (-1) ≠ 0 := by intro h; rw [h] at h2; norm_num at h2
    exact mul_inv_cancel₀ h0
  have hconj : gaussSum χ⁻¹ stdAddChar = χ (-1) * (starRingEnd ℂ) τ := by
    rw [hτ, gaussSum, gaussSum, map_sum, Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N)) (fun x => χ (-1) * (starRingEnd ℂ) (χ x * stdAddChar x))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.neg_apply, map_mul]
    rw [starRingEnd_apply, MulChar.star_apply', ← AddChar.map_neg_eq_conj, neg_neg]
    rw [show -x = (-1) * x by ring, map_mul, ← mul_assoc, ← mul_assoc, hm1, one_mul]
  have h2 : χ (-1) * ((starRingEnd ℂ) τ * τ) = χ (-1) * (N : ℂ) := by
    rw [← mul_assoc, ← hconj, h1, smul_eq_mul, mul_comm]
  have h0 : χ (-1) ≠ 0 := by
    intro h; rw [h, zero_mul] at hm1; exact zero_ne_one hm1
  exact mul_left_cancel₀ h0 h2

end gauss


section crt
variable {N : ℕ} [NeZero N]

/-- A sum over `range N` of a function of the residue equals the sum over `ZMod N`. -/
lemma sum_range_eq_sum_zmod (f : ZMod N → ℂ) :
    ∑ a ∈ range N, f (a : ZMod N) = ∑ x : ZMod N, f x := by
  symm
  refine Finset.sum_nbij' (fun x => x.val) (fun a => (a : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _; simp only [Finset.mem_coe, Finset.mem_range]; exact ZMod.val_lt x
  · intro a _; simp
  · intro x _; simp
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_range] at ha
    exact ZMod.val_natCast_of_lt ha
  · intro x _; simp

/-- The twisted Gauss sum over `range N` is `χ⁻¹(m) τ(χ)`. -/
lemma twisted_gauss_eq (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (m : ℕ) :
    ∑ a ∈ range N, χ a * (𝐞 ((a : ℝ) * m / N) : ℂ) = χ⁻¹ m * gaussSum χ ZMod.stdAddChar := by
  rw [← gaussSum_mulShift_of_isPrimitive _ hχ, gaussSum]
  rw [← sum_range_eq_sum_zmod (fun x => χ x * (ZMod.stdAddChar.mulShift (m : ZMod N)) x)]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [AddChar.mulShift_apply, ZMod.stdAddChar_apply,
    show (m : ZMod N) * (a : ZMod N) = ((m * a : ℕ) : ZMod N) by push_cast; ring,
    ZMod.toCircle_natCast, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

/-- The plain Gauss sum over `range N`. -/
lemma gauss_range_eq (χ : DirichletCharacter ℂ N) :
    ∑ a ∈ range N, χ a * (𝐞 ((a : ℝ) / N) : ℂ) = gaussSum χ ZMod.stdAddChar := by
  rw [gaussSum, ← sum_range_eq_sum_zmod (fun x => χ x * ZMod.stdAddChar x)]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

lemma norm_gaussSum_sq (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = N := by
  have h := gaussSum_conj_mul_self χ hχ
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

end crt

/-- `#{b < k r : (b, r) = 1} = k φ(r)`. -/
lemma card_coprime_range_mul (k r : ℕ) :
    #((range (k * r)).filter (fun b => b.Coprime r)) = k * Nat.totient r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : range ((k + 1) * r) = range (k * r) ∪ Ico (k * r) (k * r + r) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
        (Nat.le_add_right _ _)]
      ring_nf
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint, ih]
    · have h := Nat.filter_coprime_Ico_eq_totient r (k * r)
      have : (Ico (k * r) (k * r + r)).filter (fun b => b.Coprime r) =
          (Ico (k * r) (k * r + r)).filter (fun b => r.Coprime b) := by
        congr 1; ext b; exact Nat.coprime_comm
      rw [this, h]; ring
    · apply Finset.disjoint_filter_filter
      rw [Finset.range_eq_Ico]
      exact Finset.Ico_disjoint_Ico_consecutive _ _ _

lemma coprime_of_mod_eq {a b r' : ℕ} (h : a % r' = b % r') : a.Coprime r' ↔ b.Coprime r' := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm a, Nat.gcd_comm b, Nat.gcd_rec r' a, Nat.gcd_rec r' b, h]

/-- The Chinese remainder factorization of the twisted Ramanujan-Gauss sum. -/
theorem crt_factor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (r' m : ℕ) (hr' : 0 < r')
    (hcop : N.Coprime r') :
    ∑ b ∈ (range (N * r')).filter (fun b => b.Coprime (N * r')), χ b * (𝐞 ((b : ℝ) * m / ↑(N * r')) : ℂ) =
      χ r' * (∑ a ∈ range N, χ a * (𝐞 ((a : ℝ) * m / N) : ℂ)) *
        ∑ b ∈ (range r').filter (fun b => b.Coprime r'), (𝐞 ((b : ℝ) * m / r') : ℂ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set r := N * r' with hr
  have hr0 : 0 < r := Nat.mul_pos hN hr'
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hr'r : (r' : ℝ) ≠ 0 := by exact_mod_cast hr'.ne'
  -- χ vanishes off the units, so the filter can be weakened to coprimality with r'
  have hweak : ∑ b ∈ (range r).filter (fun b => b.Coprime r), χ b * (𝐞 ((b : ℝ) * m / ↑r) : ℂ) =
      ∑ b ∈ (range r).filter (fun b => b.Coprime r'), χ b * (𝐞 ((b : ℝ) * m / ↑r) : ℂ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h1 : b.Coprime r'
    · by_cases h2 : b.Coprime N
      · have : b.Coprime r := Nat.Coprime.mul_right h2 h1
        rw [if_pos this, if_pos h1]
      · have hχ0 : χ b = 0 := by
          apply MulChar.map_nonunit
          rw [ZMod.isUnit_iff_coprime]; exact h2
        have : ¬ b.Coprime r := fun h => h2 (Nat.Coprime.coprime_mul_right_right h)
        rw [if_neg this, if_pos h1, hχ0, zero_mul]
    · have : ¬ b.Coprime r := fun h => h1 (Nat.Coprime.coprime_mul_left_right h)
      rw [if_neg this, if_neg h1]
  rw [hweak]
  -- the product side as a double sum
  set S := (range N) ×ˢ ((range r').filter (fun b => b.Coprime r')) with hS
  set Φ : ℕ × ℕ → ℕ := fun p => (p.1 * r' + p.2 * N) % r with hΦ
  have hprod : χ r' * (∑ a ∈ range N, χ a * (𝐞 ((a : ℝ) * m / N) : ℂ)) *
      ∑ b ∈ (range r').filter (fun b => b.Coprime r'), (𝐞 ((b : ℝ) * m / r') : ℂ) =
      ∑ p ∈ S, χ (Φ p) * (𝐞 ((Φ p : ℕ) * (m : ℝ) / ↑r) : ℂ) := by
    rw [hS, Finset.sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    set p : ℕ × ℕ := (a, b) with hpdef
    show χ r' * (χ p.1 * (𝐞 ((p.1 : ℝ) * m / N) : ℂ) * (𝐞 ((p.2 : ℝ) * m / r') : ℂ)) =
      χ (Φ p) * (𝐞 ((Φ p : ℕ) * (m : ℝ) / ↑r) : ℂ)
    -- χ part
    have hχΦ : χ (Φ p) = χ p.1 * χ r' := by
      have hcast : ((Φ p : ℕ) : ZMod N) = (p.1 : ZMod N) * (r' : ZMod N) := by
        rw [hΦ]
        simp only
        rw [(ZMod.natCast_eq_natCast_iff' _ _ N).mpr (Nat.mod_mod_of_dvd _ (dvd_mul_right N r'))]
        push_cast
        rw [ZMod.natCast_self, mul_zero, add_zero]
      rw [hcast, map_mul]
    -- e part
    have heΦ : (𝐞 ((Φ p : ℕ) * (m : ℝ) / ↑r) : ℂ) =
        (𝐞 ((p.1 : ℝ) * m / N) : ℂ) * (𝐞 ((p.2 : ℝ) * m / r') : ℂ) := by
      have hdiv := Nat.mod_add_div (p.1 * r' + p.2 * N) r
      set k := (p.1 * r' + p.2 * N) / r
      have h1 : ((Φ p : ℕ) : ℝ) * m / r = (p.1 * m / N + p.2 * m / r') - (k * m : ℤ) := by
        have : ((Φ p : ℕ) : ℝ) = (p.1 * r' + p.2 * N : ℕ) - (r * k : ℕ) := by
          rw [hΦ]; simp only
          have := congrArg (fun x : ℕ => (x : ℝ)) hdiv
          push_cast at this ⊢; linarith
        have hrR : (r : ℝ) = N * r' := by rw [hr]; push_cast; ring
        rw [this]; push_cast; rw [hrR]; field_simp
      rw [h1, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Circle.coe_mul,
        Circle.coe_mul]
      have hone : (𝐞 (-((k * m : ℤ) : ℝ)) : ℂ) = 1 := (e_eq_one_iff _).mpr ⟨-(k * m), by push_cast; ring⟩
      rw [hone, mul_one]
    rw [hχΦ, heΦ]
    ring
  rw [hprod]
  -- Φ is a bijection from S onto the coprime residues
  symm
  refine Finset.sum_of_injOn Φ ?_ ?_ ?_ ?_
  · -- injective
    intro p hp p' hp' heq
    simp only [hS, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
      Finset.mem_filter] at hp hp'
    simp only [hΦ] at heq
    have hmod : p.1 * r' + p.2 * N ≡ p'.1 * r' + p'.2 * N [MOD r] := heq
    have h1 : p.1 * r' ≡ p'.1 * r' [MOD N] := by
      have := hmod.of_mul_right r'
      simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using this
    have h2 : p.2 * N ≡ p'.2 * N [MOD r'] := by
      have := hmod.of_mul_left N
      simpa [Nat.ModEq, Nat.add_mul_mod_self_right, mul_comm] using this
    have e1 := Nat.ModEq.cancel_right_of_coprime hcop h1
    have e2 := Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hcop) h2
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hp'.1] at e1
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.2.1, Nat.mod_eq_of_lt hp'.2.1] at e2
    exact Prod.ext e1 e2
  · -- maps into
    intro p hp
    simp only [hS, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
      Finset.mem_filter] at hp ⊢
    refine ⟨Nat.mod_lt _ hr0, ?_⟩
    simp only [hΦ]
    have : (p.1 * r' + p.2 * N) % r % r' = (p.2 * N) % r' := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left r' N), Nat.mul_comm p.1 r', Nat.add_comm,
        Nat.add_mul_mod_self_left]
    rw [coprime_of_mod_eq this]
    exact Nat.coprime_mul_iff_left.mpr ⟨hp.2.2, hcop⟩
  · -- surjective: by counting
    intro b hb hnot
    exfalso
    have hsub : S.image Φ ⊆ (range r).filter (fun b => b.Coprime r') := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      simp only [hS, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp ⊢
      refine ⟨Nat.mod_lt _ hr0, ?_⟩
      simp only [hΦ]
      have : (p.1 * r' + p.2 * N) % r % r' = (p.2 * N) % r' := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left r' N), Nat.mul_comm p.1 r', Nat.add_comm,
          Nat.add_mul_mod_self_left]
      rw [coprime_of_mod_eq this]
      exact Nat.coprime_mul_iff_left.mpr ⟨hp.2.2, hcop⟩
    have hinj : Set.InjOn Φ S := by
      intro p hp p' hp' heq
      simp only [hS, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
        Finset.mem_filter] at hp hp'
      simp only [hΦ] at heq
      have hmod : p.1 * r' + p.2 * N ≡ p'.1 * r' + p'.2 * N [MOD r] := heq
      have h1 : p.1 * r' ≡ p'.1 * r' [MOD N] := by
        have := hmod.of_mul_right r'
        simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using this
      have h2 : p.2 * N ≡ p'.2 * N [MOD r'] := by
        have := hmod.of_mul_left N
        simpa [Nat.ModEq, Nat.add_mul_mod_self_right, mul_comm] using this
      have e1 := Nat.ModEq.cancel_right_of_coprime hcop h1
      have e2 := Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hcop) h2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hp'.1] at e1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hp.2.1, Nat.mod_eq_of_lt hp'.2.1] at e2
      exact Prod.ext e1 e2
    have hcard : #((range r).filter (fun b => b.Coprime r')) ≤ #(S.image Φ) := by
      rw [Finset.card_image_of_injOn hinj, hS, Finset.card_product, Finset.card_range, hr,
        card_coprime_range_mul]
      have : #((range r').filter (fun b => b.Coprime r')) = Nat.totient r' := by
        rw [Nat.totient]; congr 1; ext b; simp [Nat.coprime_comm]
      rw [this]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    apply hnot
    have : b ∈ S.image Φ := by rw [heq]; exact hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp this
    exact ⟨p, by simpa using hp, rfl⟩
  · intro p _; rfl


/-- Reindexing the multiples of `N` in `[1, N Q]`. -/
lemma sum_filter_dvd_Icc (N Q : ℕ) (hN : 0 < N) (g : ℕ → ℂ) :
    ∑ r ∈ (Icc 1 (N * Q)).filter (N ∣ ·), g r = ∑ r' ∈ Icc 1 Q, g (N * r') := by
  symm
  refine Finset.sum_nbij' (fun r' => N * r') (fun r => r / N) ?_ ?_ ?_ ?_ ?_
  · intro r' hr'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr' ⊢
    exact ⟨⟨Nat.mul_pos hN hr'.1, Nat.mul_le_mul_left N hr'.2⟩, dvd_mul_right N r'⟩
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hr
    rw [Nat.mul_div_cancel_left _ hN]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp at h1
      · exact hk
    · exact Nat.le_of_mul_le_mul_left h2 hN
  · intro r' _; simp [Nat.mul_div_cancel_left _ hN]
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter] at hr
    exact Nat.mul_div_cancel' hr.2
  · intro r' _; rfl

lemma alg_identity (u cχ cτ χr G' c' φN φr : ℂ) (hN : φN ≠ 0) (hr : φr ≠ 0) :
    u * cχ * cτ / (φN * φr) * (χr * G' * c') = cτ * G' / φN * (u * (cχ * χr) / φr * c') := by
  field_simp

open scoped ComplexConjugate in
/-- Green's Corollary 6.4 for a primitive character. -/
theorem F_le (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 1 ≤ m →
      ∀ q ∈ range ⌊T⌋₊, ∀ χ : DirichletCharacter ℂ (q + 1), χ.IsPrimitive →
        ‖((∑ r ∈ Icc 1 ((q + 1) * ⌊T⌋₊) with q + 1 ∣ r, ∑ b ∈ range r with b.Coprime r,
          χ b * μ (r / (q + 1)) * conj (χ (r / (q + 1) : ℕ)) *
          conj (∑ a ∈ range (q + 1), χ a * (𝐞 (a / (q + 1)) : ℂ)) * 𝐞 (b * m / r) /
            Nat.totient r) : ℂ)‖ ≤ D * (m : ℝ) ^ ε * T ^ ε := by
  obtain ⟨C0, hC0, h0⟩ := card_divisors_le_rpow (ε / 3) (by positivity)
  obtain ⟨C1, hC1, h1⟩ := sum_divisors_div_totient_le (ε / 3) (by positivity)
  obtain ⟨C2, hC2, h2⟩ := sum_inv_totient_le (ε / 3) (by positivity)
  refine ⟨C0 * C1 * C2, by positivity, fun T hT m hm q hq χ hχ => ?_⟩
  set Q := ⌊T⌋₊ with hQdef
  have hQ1 : 1 ≤ Q := (Nat.one_le_floor_iff T).mpr hT
  have hQT : (Q : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hqQ : q + 1 ≤ Q := Finset.mem_range.mp hq
  have hN0 : 0 < q + 1 := Nat.succ_pos q
  have hT0 : 0 < T := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set τ := gaussSum χ ZMod.stdAddChar with hτdef
  have hτ : ∑ a ∈ range (q + 1), χ a * (𝐞 ((a : ℝ) / ((q : ℝ) + 1)) : ℂ) = τ := by
    have := gauss_range_eq χ; push_cast at this; exact this
  set G := ∑ a ∈ range (q + 1), χ a * (𝐞 ((a : ℝ) * m / ↑(q + 1)) : ℂ) with hGdef
  set c : ℕ → ℂ := fun r' => ∑ b ∈ (range r').filter (fun b => b.Coprime r'), (𝐞 ((b : ℝ) * m / r') : ℂ)
    with hcdef
  set v : ℕ → ℂ := fun r' => μ r' * (conj (χ r') * χ r') / (Nat.totient r' : ℂ) with hvdef
  have hφN : (Nat.totient (q + 1) : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hN0).ne'
  -- the factorization of every r-term
  have hterm : ∀ r' ∈ Icc 1 Q,
      ∑ b ∈ (range ((q + 1) * r')).filter (fun b => b.Coprime ((q + 1) * r')),
        χ b * μ ((q + 1) * r' / (q + 1)) * conj (χ ((q + 1) * r' / (q + 1) : ℕ)) * conj τ *
          𝐞 (b * m / ↑((q + 1) * r')) / Nat.totient ((q + 1) * r') =
      conj τ * G / Nat.totient (q + 1) * (v r' * c r') := by
    intro r' hr'
    have hr'0 : 0 < r' := (Finset.mem_Icc.mp hr').1
    rw [Nat.mul_div_cancel_left _ hN0]
    have hpull : ∑ b ∈ (range ((q + 1) * r')).filter (fun b => b.Coprime ((q + 1) * r')),
        χ b * μ r' * conj (χ r') * conj τ * 𝐞 (b * m / ↑((q + 1) * r')) / Nat.totient ((q + 1) * r') =
        (μ r' * conj (χ r') * conj τ / Nat.totient ((q + 1) * r')) *
          ∑ b ∈ (range ((q + 1) * r')).filter (fun b => b.Coprime ((q + 1) * r')),
            χ b * (𝐞 ((b : ℝ) * m / ↑((q + 1) * r')) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hpull]
    by_cases hcop : (q + 1).Coprime r'
    · rw [crt_factor χ r' m hr'0 hcop, Nat.totient_mul hcop, Nat.cast_mul]
      have hφr : (Nat.totient r' : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr'0).ne'
      exact alg_identity _ _ _ _ _ _ _ _ hφN hφr
    · have hχ0 : χ r' = 0 := by
        apply MulChar.map_nonunit
        rw [ZMod.isUnit_iff_coprime]
        exact fun h => hcop (Nat.Coprime.symm h)
      simp only [hvdef, hχ0, map_zero, mul_zero, zero_mul, zero_div]
  -- the whole sum
  have hF : ∑ r ∈ Icc 1 ((q + 1) * Q) with q + 1 ∣ r, ∑ b ∈ range r with b.Coprime r,
        χ b * μ (r / (q + 1)) * conj (χ (r / (q + 1) : ℕ)) *
        conj (∑ a ∈ range (q + 1), χ a * (𝐞 (a / (q + 1)) : ℂ)) * 𝐞 (b * m / r) / Nat.totient r =
      conj τ * G / Nat.totient (q + 1) * ∑ r' ∈ Icc 1 Q, v r' * c r' := by
    rw [hτ, sum_filter_dvd_Icc (q + 1) Q hN0, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  rw [hF, norm_mul]
  -- the prefactor
  have hτsq := norm_gaussSum_sq χ hχ
  have hG : ‖G‖ ≤ ‖τ‖ := by
    rw [hGdef, twisted_gauss_eq χ hχ m, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
  have hK : ‖conj τ * G / Nat.totient (q + 1)‖ ≤ C0 * T ^ (ε / 3) := by
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
    have hφ : (0 : ℝ) < Nat.totient (q + 1) := by exact_mod_cast Nat.totient_pos.mpr hN0
    have hnum : ‖τ‖ * ‖G‖ ≤ ((q + 1 : ℕ) : ℝ) := by
      calc ‖τ‖ * ‖G‖ ≤ ‖τ‖ * ‖τ‖ := mul_le_mul_of_nonneg_left hG (norm_nonneg _)
        _ = ((q + 1 : ℕ) : ℝ) := by rw [← sq, hτsq]
    have hdiv := div_totient_le_card_divisors (q + 1) hN0.ne'
    have hdq := h0 (q + 1) hN0.ne'
    have hqT : ((q + 1 : ℕ) : ℝ) ≤ T := le_trans (by exact_mod_cast hqQ) hQT
    calc ‖τ‖ * ‖G‖ / (Nat.totient (q + 1) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) / Nat.totient (q + 1) :=
          div_le_div_of_nonneg_right hnum hφ.le
      _ ≤ C0 * ((q + 1 : ℕ) : ℝ) ^ (ε / 3) := hdiv.trans hdq
      _ ≤ C0 * T ^ (ε / 3) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hqT (by positivity)) (by linarith)
  -- the Ramanujan series
  have hv : ∀ r' ∈ Icc 1 Q, ‖v r'‖ ≤ 1 / (Nat.totient r' : ℝ) := by
    intro r' _
    rw [hvdef]; simp only
    rw [norm_div, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_conj, Complex.norm_natCast]
    have hμ : |(μ r' : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hχ1 : ‖χ r'‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have : |(μ r' : ℝ)| * (‖χ r'‖ * ‖χ r'‖) ≤ 1 := by
      have := mul_le_one₀ hχ1 (norm_nonneg _) hχ1
      calc |(μ r' : ℝ)| * (‖χ r'‖ * ‖χ r'‖) ≤ 1 * 1 :=
            mul_le_mul hμ this (by positivity) zero_le_one
        _ = 1 := one_mul 1
    exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
  have hs := ramanujan_series_le Q m hm (Icc 1 Q) (subset_refl _) v hv
  have hA := h1 m hm
  have hB := h2 Q hQ1
  have hSum0 : 0 ≤ ∑ k ∈ Icc 1 Q, 1 / (Nat.totient k : ℝ) := by positivity
  have hser : ‖∑ r' ∈ Icc 1 Q, v r' * c r'‖ ≤ C1 * (m : ℝ) ^ (2 * (ε / 3)) * (C2 * T ^ (2 * (ε / 3))) := by
    refine hs.trans ?_
    rw [← Finset.sum_mul]
    calc (∑ e ∈ m.divisors, (e : ℝ) / (Nat.totient e : ℝ)) * ∑ k ∈ Icc 1 Q, 1 / (Nat.totient k : ℝ)
        ≤ (C1 * (m : ℝ) ^ (2 * (ε / 3))) * (C2 * (Q : ℝ) ^ (2 * (ε / 3))) :=
          mul_le_mul hA hB hSum0 (by positivity)
      _ ≤ C1 * (m : ℝ) ^ (2 * (ε / 3)) * (C2 * T ^ (2 * (ε / 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hQT (by positivity)) hC2) (by positivity)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmε : (m : ℝ) ^ (2 * (ε / 3)) ≤ (m : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hTε : T ^ (ε / 3) * T ^ (2 * (ε / 3)) = T ^ ε := by rw [← Real.rpow_add hT0]; ring_nf
  calc ‖conj τ * G / Nat.totient (q + 1)‖ * ‖∑ r' ∈ Icc 1 Q, v r' * c r'‖
      ≤ (C0 * T ^ (ε / 3)) * (C1 * (m : ℝ) ^ (2 * (ε / 3)) * (C2 * T ^ (2 * (ε / 3)))) :=
        mul_le_mul hK hser (norm_nonneg _) (by positivity)
    _ = C0 * C1 * C2 * (m : ℝ) ^ (2 * (ε / 3)) * (T ^ (ε / 3) * T ^ (2 * (ε / 3))) := by ring
    _ ≤ C0 * C1 * C2 * (m : ℝ) ^ ε * (T ^ (ε / 3) * T ^ (2 * (ε / 3))) := by
        gcongr
    _ = C0 * C1 * C2 * (m : ℝ) ^ ε * T ^ ε := by rw [hTε]

end Cor64

theorem OMA.solution : OMA.R_Green65_green_65_variants_prime_minus_one_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro ε hε
  obtain ⟨D1, hD1, h1⟩ := Cor64.lambdaT_le ε hε
  obtain ⟨D2, hD2, h2⟩ := Cor64.F_le ε hε
  refine ⟨D1 + D2, fun T hT m hm => ⟨?_, fun q hq χ hχ => ?_⟩⟩
  · have hK : 0 ≤ (m : ℝ) ^ ε * T ^ ε := by
      have := Real.rpow_nonneg (Nat.cast_nonneg m) ε
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T) ε
      positivity
    refine (h1 T hT m hm).trans ?_
    nlinarith
  · have hK : 0 ≤ (m : ℝ) ^ ε * T ^ ε := by
      have := Real.rpow_nonneg (Nat.cast_nonneg m) ε
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T) ε
      positivity
    refine (h2 T hT m hm q hq χ hχ).trans ?_
    nlinarith
