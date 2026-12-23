import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3
import Mathlib

-- Credit: @para1lel

/-
# A076495, the valuation class 19 modulo 20 without the prime 5

A finite logarithmic estimate for the abundancy index gives much larger
support bounds than rational spacing of the primes alone. For the measure
on divisors with masses 1/d, the first moment of log d is at most the
mass times the sum of log p / (p-1) over the support. Bounding a truncated
linear test function by a telescoping square then bounds the mass itself.

The first Chebyshev function and the prime factorization of a factorial
control the logarithmic prime sum. The primes dividing 2^20-1 allow us to
amplify the abundancy index before applying the estimate.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1

open Finset Real
open ArithmeticFunction (sigma sigma_one_apply isMultiplicative_sigma sigma_one_apply_prime_pow)

noncomputable section

private lemma log_factors {n : ℕ} (hn : 0 < n) :
    log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p := by
  have he : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  conv_lhs => rw [he, log_prod (fun p hp => pow_ne_zero _ (by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  simp only [log_pow]

private lemma log_factors_dvd {n d : ℕ} (hd : d ∈ n.divisors) :
    log d = ∑ p ∈ n.primeFactors, (d.factorization p : ℝ) * log p := by
  rw [log_factors (Nat.pos_of_mem_divisors hd)]
  obtain ⟨h,hne⟩ := Nat.mem_divisors.mp hd
  apply sum_subset (Nat.primeFactors_mono h hne)
  intro p hp hpd
  have hnd : ¬p ∣ d := fun hdiv => hpd (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,hdiv,(Nat.pos_of_mem_divisors hd).ne'⟩)
  simp [Nat.factorization_eq_zero_of_not_dvd hnd]

private lemma inv_divisor_sum (n : ℕ) :
    (∑ d ∈ n.divisors, (d:ℝ)⁻¹) = (sigma 1 n:ℝ)/n := by
  rw [sigma_one_apply, ← Nat.sum_div_divisors n (fun d => d), Nat.cast_sum, Finset.sum_div]
  apply sum_congr rfl
  intro d hd
  obtain ⟨h,hne⟩ := Nat.mem_divisors.mp hd
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast hne
  have hdp : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  simp only [Nat.cast_div h hdp]
  field_simp

private lemma prime_moment (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ d ∈ n.divisors, (d.factorization p:ℝ) * (d:ℝ)⁻¹) ≤
      (∑ d ∈ n.divisors, (d:ℝ)⁻¹) / (p-1:ℝ) := by
  let s := n.divisors.filter (fun d => p ∣ d)
  let f (d : ℕ) := ((d.factorization p:ℝ)+1) * (d:ℝ)⁻¹
  have hsub : s.image (fun d => d/p) ⊆ n.divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨h,h'⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd h').trans (Nat.mem_divisors.mp h).1,
      (Nat.mem_divisors.mp h).2⟩
  have hinj : Set.InjOn (fun d : ℕ => d/p) (s: Set ℕ) := by
    intro a ha b hb he
    have h' := congrArg (fun z => z*p) he
    simpa only [Nat.div_mul_cancel (mem_filter.mp ha).2,
      Nat.div_mul_cancel (mem_filter.mp hb).2] using h'
  have hbound : (p:ℝ) * (∑ d ∈ n.divisors, (d.factorization p:ℝ) * (d:ℝ)⁻¹) ≤
      ∑ d ∈ n.divisors, f d := by
    calc
      _ = (p:ℝ) * (∑ d ∈ s, (d.factorization p:ℝ) * (d:ℝ)⁻¹) := by
        congr 1
        symm
        apply sum_subset (filter_subset _ _)
        intro d hd h
        have h' : ¬ p ∣ d := fun hdiv => h (mem_filter.mpr ⟨hd,hdiv⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd h']
      _ = ∑ x ∈ s.image (fun d => d/p), f x := by
        rw [sum_image hinj, mul_sum]
        apply sum_congr rfl
        intro d hd
        obtain ⟨hd,hdp⟩ := mem_filter.mp hd
        have hpos : 0 < d.factorization p :=
          by
            have h := (Nat.factorization_le_iff_dvd hp.ne_zero (Nat.pos_of_mem_divisors hd).ne').mpr hdp p
            rwa [hp.factorization_self] at h
        have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        unfold f
        rw [Nat.factorization_div hdp, Finsupp.coe_tsub, Pi.sub_apply, hp.factorization_self,
          Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel, Nat.cast_div hdp hp', inv_div]
        ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold f; positivity)
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  simp only [f,add_mul,one_mul,sum_add_distrib] at hbound
  rw [le_div_iff₀ (by linarith)]
  linarith only [hbound]

private def term (p : ℕ) : ℝ := log p / (p-1:ℝ)

private lemma log_moment (n : ℕ) :
    (∑ d ∈ n.divisors, log d * (d:ℝ)⁻¹) ≤
      (∑ d ∈ n.divisors, (d:ℝ)⁻¹) * (∑ p ∈ n.primeFactors, term p) := by
  calc
    _ = ∑ d ∈ n.divisors, ∑ p ∈ n.primeFactors,
        log p * ((d.factorization p:ℝ) * (d:ℝ)⁻¹) := by
      apply sum_congr rfl
      intro d hd
      rw [log_factors_dvd hd, sum_mul]
      apply sum_congr rfl
      intros; ring
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro p hp
      rw [← mul_sum]
      have hh := Nat.prime_of_mem_primeFactors hp
      have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hh.one_le)
      apply le_trans (mul_le_mul_of_nonneg_left (prime_moment n hh) hl)
      unfold term
      exact le_of_eq (by ring)

/-- Sum arbitrary terms majorized by a decreasing potential's successive losses. -/
private lemma cap (s : Finset ℕ) (a : ℕ) (w f : ℕ → ℝ)
    (hpos : ∀ i, a ≤ i → 0 ≤ f i) (hdec : ∀ i, a ≤ i → f (i+1) ≤ f i)
    (hs : ∀ d ∈ s, a < d) (hw : ∀ d ∈ s, w d ≤ f (d-1) - f d) :
    ∑ d ∈ s, w d ≤ f a := by
  let b := s.sup id + 1
  have hsub : s ⊆ Ico (a+1) (a+1+b) := by
    intro d hd
    have hd' := hs d hd
    have hh : d ≤ s.sup id := le_sup (f := id) hd
    apply mem_Ico.mpr
    unfold b
    omega
  let g (d : ℕ) := f (d-1)
  calc
    _ ≤ ∑ d ∈ s, (g d - g (d+1)) := by
      apply sum_le_sum
      intro d hd
      simpa only [g,Nat.add_sub_cancel] using hw d hd
    _ ≤ ∑ d ∈ Ico (a+1) (a+1+b), (g d - g (d+1)) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro d hd _
      obtain ⟨h1,_⟩ := mem_Ico.mp hd
      have ht := hdec (d-1) (by omega)
      simp only [g,Nat.add_sub_cancel, sub_nonneg]
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at ht
    _ ≤ _ := by
      have ht := sum_Ico_sub g (show a+1 ≤ a+1+b by omega)
      rw [sum_sub_distrib] at ht ⊢
      simp only [g,Nat.add_sub_cancel] at ht ⊢
      linarith only [ht,hpos (a+1+b-1) (by omega)]

private def threshold (x : ℝ) (i : ℕ) :=
  (max (x - log i) 0)^2 + if i = 0 then 2*x else 0

private lemma logdiff {d : ℕ} (hd : 2 ≤ d) :
    (d:ℝ)⁻¹ ≤ log d - log (d-1:ℝ) ∧ log d - log (d-1:ℝ) ≤ 1/(d-1:ℝ) := by
  have hh : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by linarith
  have hd1 : 0 < (d:ℝ)-1 := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hd1 hd')
  have hu := log_le_sub_one_of_pos (div_pos hd' hd1)
  rw [log_div hd1.ne' hd'.ne', sub_div, div_self hd'.ne',one_div] at hl
  rw [log_div hd'.ne' hd1.ne', show (d:ℝ)/(d-1:ℝ) = 1+1/(d-1:ℝ) by field_simp; ring] at hu
  constructor <;> linarith

private lemma threshold_drop {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    2 * (x-log d) * (d:ℝ)⁻¹ ≤ threshold x (d-1) - threshold x d ∧
    threshold x d ≤ threshold x (d-1) := by
  by_cases h : d = 1
  · subst d
    simp [threshold,hx]
  have h1 : 2 ≤ d := by omega
  have hd1 : d-1 ≠ 0 := by omega
  have hl := (logdiff h1).1
  have hi : 0 ≤ (d:ℝ)⁻¹ := by positivity
  simp only [threshold,if_neg hd1, if_neg hd.ne',add_zero,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  have hb := pow_le_pow_left₀ (le_max_right (x-log d) 0)
    (max_le_max (by linarith : x-log d ≤ x-log (d-1:ℝ)) (le_refl (0:ℝ))) 2
  refine ⟨?_,hb⟩
  by_cases hxl : 0 ≤ x - log d
  · have hxl' : 0 ≤ x - log (d-1:ℝ) := by linarith
    rw [max_eq_left hxl',max_eq_left hxl]
    linarith only [mul_le_mul_of_nonneg_left hl hxl,sq_nonneg (log d - log (d-1:ℝ))]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hxl)) hi) (sub_nonneg.mpr hb)

/-- Truncating the harmonic weight and summing the square losses yields
    σ(n)/n ≤ 2 + 2 ∑ log p/(p-1). -/
theorem bound_by_primes {n : ℕ} (hn : 0 < n) :
    (sigma 1 n:ℝ)/n ≤ 2 + 2 * ∑ p ∈ n.primeFactors, term p := by
  let x := ∑ d ∈ n.divisors, (d:ℝ)⁻¹
  have hx : 0 ≤ x := sum_nonneg fun _ _ => by positivity
  have hsum := cap n.divisors 0 (fun d => 2 * (x-log d) * (d:ℝ)⁻¹) (threshold x)
    (fun i _ => by unfold threshold; split <;> positivity)
    (fun i _ => (threshold_drop hx (Nat.succ_pos i)).2)
    (fun _ hd => Nat.pos_of_mem_divisors hd)
    (fun _ hd => (threshold_drop hx (Nat.pos_of_mem_divisors hd)).1)
  have h0 : threshold x 0 = x^2 + 2*x := by simp [threshold, hx]
  rw [h0] at hsum
  simp only [mul_assoc, sub_mul, ← mul_sum, sum_sub_distrib] at hsum
  have hm := log_moment n
  have hex : x = (sigma 1 n:ℝ)/n := inv_divisor_sum n
  rw [← hex]
  have hpos : 0 < x := by
    refine lt_of_lt_of_le (by norm_num : (0:ℝ) < (↑(1:ℕ):ℝ)⁻¹) ?_
    exact single_le_sum (f := fun d : ℕ => (d:ℝ)⁻¹) (fun _ _ => by positivity)
      (Nat.one_mem_divisors.mpr hn.ne')
  apply le_of_mul_le_mul_left _ hpos
  change 2 * (x*x - _) ≤ _ at hsum
  change _ ≤ x * _ at hm
  linarith only [hsum,hm]

private def error_term (i : ℕ) : ℝ := (log i + 2) / (i:ℝ)

private lemma error_drop {p : ℕ} (h : 2 ≤ p) :
    term p ≤ log p / (p:ℝ) + (error_term (p-1) - error_term p) := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  have hd : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < p-1 := by linarith
  have hi := (div_le_iff₀ h1).mpr (show (p:ℝ) ≤ 2*(p-1:ℝ) by linarith)
  have hu := mul_le_mul_of_nonneg_left (logdiff h).2 hd.le
  rw [← mul_div_assoc,mul_one] at hu
  unfold term error_term
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  field_simp
  linarith only [hi,hu]

private lemma error_sum (s : Finset ℕ) (h : ∀ p ∈ s, 2 ≤ p) :
    (∑ p ∈ s, term p) ≤ (∑ p ∈ s, log p/(p:ℝ)) + 2 := by
  have hc := cap s 1 (fun p => term p - log p/(p:ℝ)) error_term
    (fun i hi => by
      have hlog := log_nonneg (by exact_mod_cast hi : 1 ≤ (i:ℝ))
      unfold error_term
      positivity)
    (by
      intro i hi
      have h' := error_drop (show 2 ≤ i+1 by omega)
      rw [Nat.add_sub_cancel] at h'
      have hle : log (↑(i+1:ℕ):ℝ)/(↑(i+1:ℕ):ℝ) ≤ term (i+1) := by
        unfold term
        have hh : (2:ℝ) ≤ (↑(i+1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ i+1 by omega)
        exact div_le_div_of_nonneg_left (log_nonneg (by linarith)) (by linarith) (by linarith)
      linarith only [hle,h'])
    h (fun p hp => by linarith only [error_drop (h p hp)])
  rw [sum_sub_distrib,show error_term 1 = 2 by norm_num [error_term]] at hc
  linarith only [hc]

private lemma first_exponent {p : ℕ} (hp : p.Prime) (t : ℕ) :
    t / p ≤ t.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show p.log t < p.log t + 2 by omega)]
  have hs := single_le_sum (f := fun i => t / p^i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (p.log t+2) from mem_Ico.mpr ⟨by omega,by omega⟩)
  simpa only [pow_one] using hs

private lemma prime_prefix {t : ℕ} (ht : 2 ≤ t) :
    (∑ p ∈ t.primesLE, term p) ≤ log t + log 4 + 2 := by
  have ht' : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have he : t.factorial.primeFactors = t.primesLE := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesLE]
    constructor
    · rintro ⟨hp,hd,_⟩
      exact ⟨hp.dvd_factorial.mp hd,hp⟩
    · rintro ⟨hl,hp⟩
      exact ⟨hp,hp.dvd_factorial.mpr hl,(Nat.factorial_pos t).ne'⟩
  have hf : (∑ p ∈ t.primesLE, (t.factorial.factorization p:ℝ)*log p) ≤ t*log t := by
    rw [← he, ← log_factors (Nat.factorial_pos t), ← log_pow]
    exact log_le_log (by exact_mod_cast Nat.factorial_pos _)
      (by exact_mod_cast Nat.factorial_le_pow t)
  have htheta := Chebyshev.theta_le_log4_mul_x ht'.le
  rw [Chebyshev.theta_eq_sum_primesLE_log] at htheta
  apply le_trans (error_sum _ fun p hp => (Nat.mem_primesLE.mp hp).2.two_le)
  gcongr
  apply le_of_mul_le_mul_left _ ht'
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ t.primesLE, ((t.factorial.factorization p:ℝ)*log p + log p) := by
      apply sum_le_sum
      intro p hp
      have h := (Nat.mem_primesLE.mp hp).2
      have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast h.one_le)
      have hlt : (t:ℝ) ≤ ((t.factorial.factorization p:ℝ)+1)*p := by
        have h1 := first_exponent h t
        have h2 := (Nat.div_lt_iff_lt_mul h.pos).mp (by omega : t/p < t.factorial.factorization p + 1)
        exact_mod_cast h2.le
      rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast h.pos)]
      linarith only [mul_le_mul_of_nonneg_right hlt hl]
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith only [hf,htheta]

private lemma tail_term {t p : ℕ} (ht : 2 ≤ t) (hp : t ≤ p) :
    term p ≤ (log t + 1) / (t-1:ℝ) := by
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hp' : (t:ℝ) ≤ p := by exact_mod_cast hp
  have htp : (0:ℝ) < t := by linarith
  have hpp : (0:ℝ) < p := by linarith
  have hu := log_le_sub_one_of_pos (div_pos hpp htp)
  rw [log_div hpp.ne' htp.ne'] at hu
  have ha : (p:ℝ)/t-1 ≤ ((p:ℝ)-1)/(t-1:ℝ) := by
    rw [div_sub_one htp.ne',div_le_div_iff₀ htp (by linarith)]
    nlinarith
  have hl := log_nonneg (show (1:ℝ) ≤ t by linarith)
  have hi := (le_div_iff₀ (show (0:ℝ) < t-1 by linarith)).mp (hu.trans ha)
  unfold term
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [hi,mul_le_mul_of_nonneg_right hp' hl]

/-- Explicit logarithmic bound valid for any splitting point t ≥ 2. -/
theorem log_abundancy {n t : ℕ} (hn : 0 < n) (ht : 2 ≤ t) :
    (sigma 1 n:ℝ)/n ≤ 2 + 2*(log t + log 4 + 2 +
      n.primeFactors.card*((log t+1)/(t-1:ℝ))) := by
  apply le_trans (bound_by_primes hn)
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hl := log_nonneg (show (1:ℝ) ≤ t by linarith)
  let u := n.primeFactors.filter (fun p => p ≤ t)
  have hsmall : ∑ p ∈ u, term p ≤ log t + log 4 + 2 := by
    apply le_trans _ (prime_prefix ht)
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,hle⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hle,Nat.prime_of_mem_primeFactors hp⟩
    intro p hp _
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    exact div_nonneg (log_nonneg (by linarith)) (by linarith)
  have hlarge : (∑ p ∈ n.primeFactors \ u, term p) ≤
      n.primeFactors.card*((log t+1)/(t-1:ℝ)) := by
    calc
      _ ≤ ∑ _p ∈ n.primeFactors \ u, (log t+1)/(t-1:ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp,hu⟩ := mem_sdiff.mp hp
        exact tail_term ht (le_of_not_gt (fun h => hu (mem_filter.mpr ⟨hp,h.le⟩)))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (by linarith) (by linarith))
        exact_mod_cast (card_le_card (sdiff_subset (s := n.primeFactors) (t := u)))
  rw [← sum_sdiff (show u ⊆ n.primeFactors from filter_subset _ _)]
  linarith only [hsmall,hlarge]

private lemma explicit_bound {n c t : ℕ} (hn : 0 < n) (hc : n.primeFactors.card ≤ c)
    (hct : c*1000 + 1 ≤ t) (ht : 2 ≤ t) {x : ℝ} (hx : log t ≤ x) :
    (sigma 1 n:ℝ)/n ≤ 2 + 2 * (x + 7/5 + 2 + (x+1)/1000) := by
  apply le_trans (log_abundancy hn ht)
  have h4 : log 4 ≤ 7/5 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hl := log_nonneg (by linarith : (1:ℝ) ≤ t)
  have hct' : (n.primeFactors.card:ℝ)*1000+1 ≤ t := by
    exact_mod_cast ((Nat.add_le_add_right (Nat.mul_le_mul_right 1000 hc) 1).trans hct)
  have hb : n.primeFactors.card*((log t+1)/(t-1:ℝ)) ≤ (x+1)/1000 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hct' (by linarith : 0 ≤ log t+1),
      mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ t-1)]
  linarith only [hb,h4,hx]

private lemma log_two_power {e : ℕ} : log (↑(2^e:ℕ):ℝ) ≤ (e:ℝ)*0.694 := by
  rw [Nat.cast_pow, Nat.cast_ofNat,log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (by positivity)

private lemma support185 {n : ℕ} (hn : 0 < n) (ha : 400*n ≤ sigma 1 n) :
    10^80 + 5 < n.primeFactors.card := by
  by_contra! hc
  have hb := explicit_bound hn hc (by decide +kernel : (10^80+5)*1000 + 1 ≤ 2^280)
    (by decide +kernel) log_two_power
  have h' : (400:ℝ) ≤ (sigma 1 n:ℝ)/n :=
    (le_div_iff₀ (by exact_mod_cast hn)).mpr (by exact_mod_cast ha)
  apply not_le_of_gt _ (h'.trans hb)
  norm_num

private lemma support455 {n : ℕ} (hn : 0 < n) (ha : 985*n ≤ sigma 1 n) :
    10^200 + 5 < n.primeFactors.card := by
  by_contra! hc
  have hb := explicit_bound hn hc (by decide +kernel : (10^200+5)*1000 + 1 ≤ 2^700)
    (by decide +kernel) log_two_power
  have h' : (985:ℝ) ≤ (sigma 1 n:ℝ)/n :=
    (le_div_iff₀ (by exact_mod_cast hn)).mpr (by exact_mod_cast ha)
  apply not_le_of_gt _ (h'.trans hb)
  norm_num

private def pad : ℕ := 3^4*(5^4*(11^4*(31^4*41^4)))

private lemma sigma_chain {a b u v : ℕ} (h : a.Coprime b)
    (ha : sigma 1 a = u) (hb : sigma 1 b = v) : sigma 1 (a*b) = u*v := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h,ha,hb]

private lemma sigma_four {p : ℕ} (hp : p.Prime) :
    sigma 1 (p^4) = 1+p+p^2+p^3+p^4 := by
  rw [sigma_one_apply_prime_pow hp]
  norm_num [Finset.sum_range_succ]

private lemma sigma_pad : sigma 1 pad = 4206720144223624432625 := by
  exact sigma_chain (by decide +kernel : Nat.Coprime (3^4) (5^4*(11^4*(31^4*41^4))))
    (sigma_four (by decide : Nat.Prime 3))
    (sigma_chain (by decide +kernel : Nat.Coprime (5^4) (11^4*(31^4*41^4)))
      (sigma_four (by decide : Nat.Prime 5))
      (sigma_chain (by decide +kernel : Nat.Coprime (11^4) (31^4*41^4))
        (sigma_four (by decide : Nat.Prime 11))
        (sigma_chain (by decide +kernel : Nat.Coprime (31^4) (41^4))
          (sigma_four (by decide : Nat.Prime 31)) (sigma_four (by decide : Nat.Prime 41)))))

private lemma add_card {a b i j : ℕ} (ha : a.primeFactors.card ≤ i)
    (hb : b.primeFactors.card ≤ j) : (a*b).primeFactors.card ≤ i+j := by
  rcases eq_or_ne a 0 with rfl|ha0
  · simp
  rcases eq_or_ne b 0 with rfl|hb0
  · simp
  rw [Nat.primeFactors_mul ha0 hb0]
  exact (card_union_le _ _).trans (Nat.add_le_add ha hb)

private lemma pad_card : pad.primeFactors.card ≤ 5 := by
  have h (p : ℕ) (hp : p.Prime) : (p^4).primeFactors.card ≤ 1 := by
    rw [Nat.primeFactors_pow p (by decide : (4:ℕ) ≠ 0), hp.primeFactors,card_singleton]
  exact add_card (h 3 (by decide)) (add_card (h 5 (by decide))
    (add_card (h 11 (by decide)) (add_card (h 31 (by decide)) (h 41 (by decide)))))

private lemma lift {n c b : ℕ} (hc : pad.Coprime n)
    (hk : b*n ≤ sigma 1 n) (hb : c*pad ≤ 4206720144223624432625*b) :
    c*(pad*n) ≤ sigma 1 (pad*n) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_pad]
  calc
    _ = c*pad*n := by rw [mul_assoc]
    _ ≤ 4206720144223624432625*b*n := Nat.mul_le_mul_right n hb
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hk

private lemma geometric (a : ℕ) : sigma 1 (2^a) + 1 = 2^(a+1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  simpa using geom_sum_mul_add (1:ℕ) (a+1)

/-- Periods of the base two give congruences for the quotient and
    the square root of the odd cofactor. -/
private lemma mersenne {d period a s k : ℕ} (hd : d ∣ 2^period-1)
    (ha : period ∣ a+1) (hs : Nat.Coprime 2 s)
    (he : sigma 1 (2^a*s^2) = k*(2^a*s^2)+5) :
    d ∣ sigma 1 (2^a*s^2) ∧ d ∣ k*s^2+10 := by
  have hd' : d ∣ sigma 1 (2^a) := by
    have h := hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 ha)
    rwa [← geometric, Nat.add_sub_cancel] at h
  have hsig : d ∣ sigma 1 (2^a*s^2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((hs.pow_left a).pow_right 2)]
    exact dvd_mul_of_dvd_left hd' _
  refine ⟨hsig,?_⟩
  have hlin : 2*sigma 1 (2^a*s^2) = sigma 1 (2^a)*(k*s^2) + (k*s^2+10) := by
    rw [he,show sigma 1 (2^a)*(k*s^2) + (k*s^2+10) =
        (sigma 1 (2^a)+1)*(k*s^2) + 10 by ring,geometric]
    ring
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd' (k*s^2))).mpr
  rw [← hlin]
  exact dvd_mul_of_dvd_right hsig _

private lemma coprime_pad {n k : ℕ} (h5 : ¬5 ∣ n) (sigma_dvd : 2^20-1 ∣ sigma 1 n)
    (he : sigma 1 n = k*n+5) : pad.Coprime n := by
  have h (p : ℕ) (hp : p.Prime) (hd : p ∣ 2^20-1) (hneq : ¬p ∣ 5) : p.Coprime n := by
    rw [hp.coprime_iff_not_dvd]
    intro hn
    have hh := hd.trans sigma_dvd
    rw [he] at hh
    exact hneq ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hn k)).mpr hh)
  exact ((h 3 (by decide) (by decide) (by decide)).pow_left 4).mul_left
    ((((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5).pow_left 4).mul_left
      (((h 11 (by decide) (by decide) (by decide)).pow_left 4).mul_left
        (((h 31 (by decide) (by decide) (by decide)).pow_left 4).mul_left
          ((h 41 (by decide) (by decide) (by decide)).pow_left 4))))

private def possible (k d : ℕ) : Bool :=
  (List.range d).any fun j => (k*j^2+10)%d == 0

private lemma possible_of_dvd {k s d : ℕ} (hd : 0 < d) (h : d ∣ k*s^2+10) :
    possible k d = true := by
  apply List.any_eq_true.mpr
  refine ⟨s%d,List.mem_range.mpr (Nat.mod_lt _ hd),?_⟩
  have hcong := (((Nat.mod_modEq s d).pow 2).mul_left k).add_right 10
  exact beq_iff_eq.mpr (hcong.trans (Nat.modEq_zero_iff_dvd.mpr h))

private lemma gap {k s : ℕ} (hk : 185 ≤ k) (hk5 : 5 ∣ k)
    (hr : 2^20-1 ∣ k*s^2+10) : k = 185 ∨ 455 ≤ k := by
  have hp (d : ℕ) (h : d ∣ 2^20-1) (hd : 0 < d) := possible_of_dvd hd (h.trans hr)
  have ho : k%3 = 2 := by
    have h := (show 3 ∣ 2^20-1 by decide).trans hr
    rw [← Nat.modEq_zero_iff_dvd,Nat.ModEq,Nat.add_mod,Nat.mul_mod,Nat.pow_mod] at h
    have := Nat.mod_lt s (by decide : 0 < 3)
    generalize s%3 = i at *
    interval_cases i <;> norm_num [Nat.mod_mod] at h <;> omega
  by_cases hh : 455 ≤ k
  · exact Or.inr hh
  let i : Fin 18 := ⟨(k-185)/15,by omega⟩
  have hi : k = 185+15*i.val := by simp only [i]; omega
  have ht : ∀ j : Fin 18, possible (185+15*j.val) 11 = true →
      possible (185+15*j.val) 31 = true → possible (185+15*j.val) 41 = true →
      185+15*j.val = 185 := by decide +kernel
  left
  rw [hi]
  apply ht
  · rw [← hi]; exact hp 11 (by decide) (by decide)
  · rw [← hi]; exact hp 31 (by decide) (by decide)
  · rw [← hi]; exact hp 41 (by decide) (by decide)

/-- Extra factors of (a+1)/20 force further quadratic residue tests.
    In the first possible quotient eleven of these are impossible. -/
private lemma forbidden {a s : ℕ} (ha : 20 ∣ a+1) (hs : Nat.Coprime 2 s)
    (he : sigma 1 (2^a*s^2) = 185*(2^a*s^2)+5) :
    Nat.Coprime (2*3*5*7*11*13*19*23*29*37*41) ((a+1)/20) := by
  have chk (q d : ℕ) (hp : q.Prime) (hd : 0 < d) (hpow : d ∣ 2^(20*q)-1)
      (hno : possible 185 d = false) : q.Coprime ((a+1)/20) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hq
    have ha' : 20*q ∣ a+1 := by
      have hx := Nat.mul_dvd_mul_left 20 hq
      rwa [Nat.mul_div_cancel' ha] at hx
    have hm := (mersenne hpow ha' hs he).2
    have hy := possible_of_dvd hd hm
    rw [hno] at hy
    contradiction
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨chk 2 17 (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    chk 3 7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩,
    chk 5 101 (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩,
    chk 7 43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩,
    chk 11 89 (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩,
    chk 13 53 (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩,
    chk 19 229 (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩,
    chk 23 47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩,
    chk 29 59 (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩,
    chk 37 149 (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩,
    chk 41 821 (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩

/-- Recover the odd square cofactor using the parity lemma of the
    original A076495 reduction. -/
private lemma cofactor {n : ℕ} (hn : n ≠ 0) (ho : Odd (sigma 1 n)) (he : Even n) :
    ∃ s : ℕ, n = 2^n.factorization 2*s^2 ∧ Nat.Coprime 2 s := by
  let S := n.primeFactors.erase 2
  let s := ∏ p ∈ S, p ^ (n.factorization p / 2)
  have hs : s^2 = ∏ p ∈ S, p ^ n.factorization p := by
    unfold s
    rw [← prod_pow]
    apply prod_congr rfl
    intro p hp
    obtain ⟨h2,hp'⟩ := mem_erase.mp hp
    rw [← pow_mul,Nat.div_two_mul_two_of_even
      (SigmaR2.factorizationEvenOfOddSigma ho p hp' h2)]
  refine ⟨s,?_,?_⟩
  · rw [hs]
    have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he.two_dvd,hn⟩
    exact (Nat.prod_primeFactors_pow_factorization hn).trans
      (mul_prod_erase n.primeFactors (fun p => p^n.factorization p) h2).symm
  · apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨h2,hp'⟩ := mem_erase.mp hp
    exact (Nat.coprime_primes Nat.prime_two (Nat.prime_of_mem_primeFactors hp')).mpr
      (Ne.symm h2) |>.pow_right _

private lemma root_info {a s : ℕ} (hc : pad.Coprime (2^a*s^2)) :
    Nat.Coprime 209715 s ∧ (pad*(2^a*s^2)).primeFactors.card ≤ 6 + s.primeFactors.card := by
  constructor
  · have hh : s ∣ 2^a*s^2 := dvd_mul_of_dvd_right (dvd_pow_self s (by decide)) _
    exact Nat.Coprime.of_dvd_left (by decide +kernel : 209715 ∣ pad)
      (Nat.Coprime.of_dvd_right hh hc)
  · have two : (2^a:ℕ).primeFactors.card ≤ 1 := by
      by_cases h : a = 0
      · simp [h]
      rw [Nat.primeFactors_pow 2 h,Nat.prime_two.primeFactors,card_singleton]
    have sq : (s^2).primeFactors.card ≤ s.primeFactors.card := by
      rw [Nat.primeFactors_pow s (by decide : (2:ℕ) ≠ 0)]
    have hh := add_card pad_card (add_card two sq)
    omega

/-- The exceptional quotient forces eleven exclusions on the valuation. -/
def H1 : Prop :=
  ∀ a s : ℕ, 20 ∣ a+1 → Nat.Coprime (2*3*5*7*11*13*19*23*29*37*41) ((a+1)/20) →
    Nat.Coprime 2 s → Nat.Coprime 209715 s → 10^80 ≤ s.primeFactors.card →
    2^(a+1)-1 ∣ 185*s^2+10 → sigma 1 (2^a*s^2) ≠ 185*(2^a*s^2)+5

/-- Larger admissible quotients have much larger support. -/
def H2 : Prop :=
  ∀ a s k : ℕ, 20 ∣ a+1 → Nat.Coprime 2 s → Nat.Coprime 209715 s →
    455 ≤ k → 5 ∣ k → 10^200 ≤ s.primeFactors.card →
    2^(a+1)-1 ∣ k*s^2+10 → sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3.H4 := by
  intro h1 h2 n he ho _ ha h5 _ hk _ _ hr
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this] at hr
  let k := sigma 1 n / n
  have hq : sigma 1 n = k*n+5 := by
    rw [mul_comm k, ← hr]
    exact (Nat.div_add_mod _ _).symm
  obtain ⟨s,heq,hs⟩ := cofactor hn.ne' ho he
  let a := n.factorization 2
  have he' : sigma 1 (2^a*s^2) = k*(2^a*s^2)+5 := by
    rw [← show n = 2^a*s^2 from heq]
    exact hq
  obtain ⟨hM,hR⟩ := mersenne (dvd_refl (2^20-1)) ha hs he'
  rw [← heq] at hM
  have hc := coprime_pad h5 hM hq
  have hK : 5 ∣ k := by
    have hd := (show 5 ∣ 2^20-1 by decide).trans hM
    rw [hq] at hd
    exact ((show Nat.Prime 5 by decide).dvd_mul.mp
      ((Nat.dvd_add_iff_left (dvd_refl 5)).mpr hd)).resolve_right h5
  have hfull := (mersenne (dvd_refl (2^(a+1)-1)) (dvd_refl (a+1)) hs he').2
  have hcop : pad.Coprime (2^a*s^2) := by rwa [← show n = 2^a*s^2 from heq]
  obtain ⟨hs',hcard⟩ := root_info hcop
  rw [← show n = 2^a*s^2 from heq] at hcard
  have hp : 0 < pad*n := Nat.mul_pos (by decide +kernel) hn
  change 185 ≤ k at hk
  rcases gap hk hK hR with h|h
  · rw [h] at he' hfull
    have hb := lift hc (show 185*n ≤ sigma 1 n by rw [hq,h]; omega)
      (by decide +kernel : 400*pad ≤ 4206720144223624432625*185)
    have hx := support185 hp hb
    exact h1 a s ha (forbidden ha hs he') hs hs' (by omega) hfull he'
  · have hb := lift hc (show 455*n ≤ sigma 1 n by
      rw [hq]; exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _))
      (by decide +kernel : 985*pad ≤ 4206720144223624432625*455)
    have hx := support455 hp hb
    exact h2 a s k ha hs hs' h hK (by omega) hfull he'

end

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1
