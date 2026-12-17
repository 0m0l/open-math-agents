import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3

/-!
Step `H2` of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3`: a positive proportion of primes
`p ≤ x` have `p - 1` free of prime factors above `x^(1-E)`, for some `E ∈ (0, 1/2]` (a weak form of
AGP 1994, Theorem 3), from Chebyshev bounds and a Selberg-type upper bound for twin-type pairs.

Attribution: the mathematics and the Lean code are the work of the GitHub user jdb19937,
repository https://github.com/jdb19937/carmichael (commit 90765b6f, `smooth_shifted_weak` and its
dependencies), used with the author permission; flattened into one file by the submitter.
-/
section
namespace Carmichael
def primePi (x : ℕ) : ℕ := ((Finset.range (x + 1)).filter Nat.Prime).card
section Scales
variable (C₁ : ℝ) (n : ℕ)
end Scales
section Modulus
variable (Q : Finset ℕ)
end Modulus
end Carmichael
end
section
namespace Carmichael
open Filter
lemma primePi_eq_primeCounting (z : ℕ) : primePi z = Nat.primeCounting z := by
  rw [primePi, ← Nat.primesLE_eq_filter_range, Nat.primesLE_card_eq_primeCounting]
theorem chebyshev_lower :
    ∀ᶠ z : ℕ in Filter.atTop, (z : ℝ) / (3 * Real.log z) ≤ (primePi z : ℝ) := by
  have hlogR : ∀ᶠ x : ℝ in atTop, Real.log x ≤ 1 / 20 * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.def (by norm_num : (0 : ℝ) < 1 / 20),
      eventually_ge_atTop (0 : ℝ)] with x hx hx0
    have hx' : |Real.log x| ≤ 1 / 20 * |x| := by simpa [Real.norm_eq_abs] using hx
    calc Real.log x ≤ |Real.log x| := le_abs_self _
      _ ≤ 1 / 20 * |x| := hx'
      _ = 1 / 20 * x := by rw [abs_of_nonneg hx0]
  have hlogN : ∀ᶠ z : ℕ in atTop, Real.log ((z : ℝ) + 1) ≤ 1 / 20 * ((z : ℝ) + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).eventually hlogR
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  filter_upwards [hlogN, eventually_ge_atTop 2] with z hz hz2
  have hz2' : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hchain : (z : ℝ) * Real.log 2 - Real.log ((z : ℝ) + 1)
      ≤ (Nat.primeCounting z : ℝ) * Real.log z :=
    (Chebyshev.psi_ge z).trans (Chebyshev.psi_le_primeCounting_mul_log z)
  have hzlog2 : (z : ℝ) * 0.6931471803 ≤ (z : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2.le (by positivity)
  rw [primePi_eq_primeCounting, div_le_iff₀ (mul_pos (by norm_num) hlogz)]
  have hring : (Nat.primeCounting z : ℝ) * (3 * Real.log z)
      = 3 * ((Nat.primeCounting z : ℝ) * Real.log z) := by ring
  rw [hring]
  linarith
end Carmichael
end
section
namespace Carmichael
open Finset
lemma totient_prod_primes (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    Nat.totient (∏ p ∈ t, p) = ∏ p ∈ t, (p - 1) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    have hq : q.Prime := ht q (mem_insert_self q s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => ht p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hq (hs p hp)).mpr (by rintro rfl; exact hqs hp)
    rw [prod_insert hqs, prod_insert hqs, Nat.totient_mul hcop, Nat.totient_prime hq, ih hs]
lemma totient_prod_primes_real (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    ((Nat.totient (∏ p ∈ t, p) : ℕ) : ℝ) = ∏ p ∈ t, ((p : ℝ) - 1) := by
  rw [totient_prod_primes t ht, Nat.cast_prod]
  exact Finset.prod_congr rfl fun p hp => by
    rw [Nat.cast_sub (ht p hp).one_lt.le, Nat.cast_one]
lemma sum_Icc_inv_le {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∑ k ∈ Icc 1 N, ((k : ℝ))⁻¹ ≤ 1 + Real.log M := by
  have h1 : ∑ k ∈ Icc 1 N, ((k : ℝ))⁻¹ = ((harmonic N : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [h1]
  calc ((harmonic N : ℚ) : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
    _ ≤ 1 + Real.log M := by
        have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hle : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
        linarith [Real.log_le_log hpos hle]
lemma sum_telescope_le (M : ℕ) :
    ∑ n ∈ Icc 2 M, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ ≤ 1 := by
  have key : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Icc 2 K, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ = 1 - ((K : ℝ))⁻¹ := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty_of_lt (by norm_num)]
      norm_num
    | succ K hK ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ K + 1), ih]
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hK0 : ((K : ℝ)) ≠ 0 := by linarith
      have hK10 : ((K : ℝ) + 1) ≠ 0 := by linarith
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hinv : (((K : ℝ) + 1) * ((K : ℝ) + 1 - 1))⁻¹ = (K : ℝ)⁻¹ - ((K : ℝ) + 1)⁻¹ := by
        rw [show ((K : ℝ) + 1 - 1) = (K : ℝ) from by ring, inv_eq_one_div, inv_eq_one_div,
          inv_eq_one_div, div_sub_div _ _ hK0 hK10,
          show (1 * ((K : ℝ) + 1) - (K : ℝ) * 1) = 1 from by ring, mul_comm]
      rw [hinv]
      ring
  rcases Nat.lt_or_ge M 1 with hM | hM
  · interval_cases M
    rw [Finset.Icc_eq_empty_of_lt (by norm_num)]
    norm_num
  · rw [key M hM]
    have : (0 : ℝ) ≤ ((M : ℝ))⁻¹ := by positivity
    linarith
end Carmichael
end
section
namespace Carmichael
open Finset
noncomputable def sqf3 (d : ℕ) : ℝ :=
  if Squarefree d then (3 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) else 0
lemma sqf3_nonneg (d : ℕ) : 0 ≤ sqf3 d := by
  unfold sqf3
  split <;> positivity
lemma sq_le_sum_divisors_sqf3 {m : ℕ} (hm : m ≠ 0) :
    ((m : ℝ) / (Nat.totient m)) ^ 2 ≤ ∑ d ∈ m.divisors, sqf3 d := by
  have hprime : ∀ p ∈ m.primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have h1 : ∑ d ∈ m.divisors, sqf3 d
      = ∑ t ∈ m.primeFactors.powerset,
          (3 : ℝ) ^ t.val.prod.primeFactors.card / (Nat.totient t.val.prod : ℝ) := by
    simp only [sqf3]
    rw [← Finset.sum_filter, Nat.sum_divisors_filter_squarefree hm, Nat.factors_eq]
    rfl
  have h2 : ∀ t ∈ m.primeFactors.powerset,
      (3 : ℝ) ^ t.val.prod.primeFactors.card / (Nat.totient t.val.prod : ℝ)
        = ∏ p ∈ t, (3 * ((p : ℝ) - 1)⁻¹) := by
    intro t ht
    have hsub := Finset.mem_powerset.mp ht
    have hpr : ∀ p ∈ t, p.Prime := fun p hp => hprime p (hsub hp)
    rw [show t.val.prod = ∏ p ∈ t, p from t.prod_val, Nat.primeFactors_prod hpr,
      totient_prod_primes_real t hpr, div_eq_mul_inv, ← Finset.prod_inv_distrib,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have h3 : ∑ t ∈ m.primeFactors.powerset, ∏ p ∈ t, (3 * ((p : ℝ) - 1)⁻¹)
      = ∏ p ∈ m.primeFactors, (3 * ((p : ℝ) - 1)⁻¹ + 1) := by
    rw [Finset.prod_add]
    exact Finset.sum_congr rfl fun t _ => by simp
  have hpos : ∀ p ∈ m.primeFactors, (0 : ℝ) < (p : ℝ) - 1 := by
    intro p hp
    have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hp).two_le
    linarith
  have hφ : (0 : ℝ) < (Nat.totient m : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)
  have hprodpos : (0 : ℝ) < ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) :=
    Finset.prod_pos hpos
  have hsubcast : ((∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℝ)
      = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (hprime p hp).one_lt.le, Nat.cast_one]
  have hcast : (Nat.totient m : ℝ) * ∏ p ∈ m.primeFactors, (p : ℝ)
      = (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors m)
    simp only [Nat.cast_mul] at h
    rw [hsubcast] at h
    rw [Nat.cast_prod] at h
    exact h
  have hL : (m : ℝ) / (Nat.totient m : ℝ)
      = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hφ.ne' hprodpos.ne']
    linear_combination -hcast
  calc ((m : ℝ) / (Nat.totient m)) ^ 2
      = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
        rw [hL, Finset.prod_pow]
    _ ≤ ∏ p ∈ m.primeFactors, (3 * ((p : ℝ) - 1)⁻¹ + 1) := by
        refine Finset.prod_le_prod (fun p hp => by positivity) (fun p hp => ?_)
        have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hp).two_le
        have hx0 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hrw : 3 * ((p : ℝ) - 1)⁻¹ + 1 = ((p : ℝ) + 2) / ((p : ℝ) - 1) := by
          rw [eq_div_iff hx0.ne', add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hx0.ne']
          ring
        rw [hrw, div_pow, div_le_div_iff₀ (by positivity) hx0]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (p : ℝ) - 1)
          (by linarith : (0 : ℝ) ≤ (p : ℝ) - 2)]
    _ = ∑ d ∈ m.divisors, sqf3 d := by
        rw [h1, Finset.sum_congr rfl h2, h3]
lemma sum_sqf3_div_le (M : ℕ) :
    ∑ d ∈ Icc 1 M, sqf3 d / (d : ℝ) ≤ Real.exp 3 := by
  classical
  set P : Finset ℕ := (Icc 1 M).filter Nat.Prime with hP
  have ha : ∑ d ∈ Icc 1 M, sqf3 d / (d : ℝ)
      = ∑ d ∈ (Icc 1 M).filter Squarefree,
          (3 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) / (d : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [sqf3]
    split_ifs <;> simp
  have hb : ∀ d ∈ (Icc 1 M).filter Squarefree,
      (3 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) / (d : ℝ)
        = ∏ p ∈ d.primeFactors, (3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
    intro d hd
    obtain ⟨_, hsq⟩ := Finset.mem_filter.mp hd
    have hpr : ∀ p ∈ d.primeFactors, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors hp
    have h1 : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    have h2 : ((Nat.totient d : ℕ) : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact totient_prod_primes_real d.primeFactors hpr
    calc (3 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) / (d : ℝ)
        = (3 : ℝ) ^ d.primeFactors.card * ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ := by
          rw [div_div, mul_comm (Nat.totient d : ℝ) (d : ℝ), div_eq_mul_inv]
      _ = ∏ p ∈ d.primeFactors, (3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
          rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib,
            ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have hinj : ∀ d₁ ∈ (Icc 1 M).filter Squarefree, ∀ d₂ ∈ (Icc 1 M).filter Squarefree,
      d₁.primeFactors = d₂.primeFactors → d₁ = d₂ := by
    intro d₁ h₁ d₂ h₂ h
    have hsq₁ := (Finset.mem_filter.mp h₁).2
    have hsq₂ := (Finset.mem_filter.mp h₂).2
    rw [← Nat.prod_primeFactors_of_squarefree hsq₁, ← Nat.prod_primeFactors_of_squarefree hsq₂, h]
  have hc : ∑ d ∈ (Icc 1 M).filter Squarefree,
        ∏ p ∈ d.primeFactors, (3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹)
      = ∑ t ∈ ((Icc 1 M).filter Squarefree).image Nat.primeFactors,
          ∏ p ∈ t, (3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
    rw [Finset.sum_image hinj]
  have hsubset : ((Icc 1 M).filter Squarefree).image Nat.primeFactors ⊆ P.powerset := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hdIcc, _⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hdIcc
    refine Finset.mem_powerset.mpr fun p hp => ?_
    have hppr := Nat.prime_of_mem_primeFactors hp
    have hpd : p ≤ d := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hppr.pos, hpd.trans hdM⟩, hppr⟩
  have hnonneg : ∀ t ∈ P.powerset,
      (0 : ℝ) ≤ ∏ p ∈ t, (3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
    intro t ht
    refine Finset.prod_nonneg fun p hp => ?_
    have hppr : p.Prime := (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hppr.two_le
    exact mul_nonneg (by norm_num)
      (inv_nonneg.mpr (mul_nonneg (by linarith) (by linarith)))
  have hf : ∑ t ∈ P.powerset, ∏ p ∈ t, (3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹)
      = ∏ p ∈ P, (3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹ + 1) := by
    rw [Finset.prod_add]
    exact (Finset.sum_congr rfl fun t _ => by simp).symm
  have hg : ∏ p ∈ P, (3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹ + 1)
      ≤ Real.exp (∑ p ∈ P, 3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => Real.add_one_le_exp _)
    have hppr : p.Prime := (Finset.mem_filter.mp hp).2
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hppr.two_le
    have := inv_nonneg.mpr (mul_nonneg (by linarith : (0 : ℝ) ≤ (p : ℝ))
      (by linarith : (0 : ℝ) ≤ (p : ℝ) - 1))
    linarith
  have hPsub : P ⊆ Icc 2 M := by
    intro p hp
    obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Icc.mp hIcc).2⟩
  have hh : ∑ p ∈ P, 3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹ ≤ 3 := by
    have hbase : ∑ p ∈ P, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ ≤ 1 := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hPsub fun n hn _ => ?_)
        (sum_telescope_le M)
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact inv_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
    calc ∑ p ∈ P, 3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹
        = 3 * ∑ p ∈ P, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 3 * 1 := by linarith
      _ = 3 := by norm_num
  calc ∑ d ∈ Icc 1 M, sqf3 d / (d : ℝ)
      = ∑ d ∈ (Icc 1 M).filter Squarefree,
          (3 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) / (d : ℝ) := ha
    _ = ∑ d ∈ (Icc 1 M).filter Squarefree,
          ∏ p ∈ d.primeFactors, (3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := Finset.sum_congr rfl hb
    _ = ∑ t ∈ ((Icc 1 M).filter Squarefree).image Nat.primeFactors,
          ∏ p ∈ t, (3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := hc
    _ ≤ ∑ t ∈ P.powerset, ∏ p ∈ t, (3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset fun t ht _ => hnonneg t ht
    _ = ∏ p ∈ P, (3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹ + 1) := hf
    _ ≤ Real.exp (∑ p ∈ P, 3 * ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := hg
    _ ≤ Real.exp 3 := Real.exp_le_exp.mpr hh
theorem sum_sq_div_totient_sq_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) / (Nat.totient m)) ^ 2 / m ≤
      Real.exp 3 * (1 + Real.log M) := by
  have hlogM : (0 : ℝ) ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have step1 : ∑ m ∈ Icc 1 M, ((m : ℝ) / (Nat.totient m)) ^ 2 / m
      ≤ ∑ m ∈ Icc 1 M, ∑ d ∈ m.divisors, sqf3 d / (m : ℝ) := by
    refine Finset.sum_le_sum fun m hm => ?_
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    have hm0 : m ≠ 0 := by omega
    have hminv : (0 : ℝ) ≤ ((m : ℝ))⁻¹ := by positivity
    calc ((m : ℝ) / (Nat.totient m)) ^ 2 / m
        = ((m : ℝ) / (Nat.totient m)) ^ 2 * ((m : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (∑ d ∈ m.divisors, sqf3 d) * ((m : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (sq_le_sum_divisors_sqf3 hm0) hminv
      _ = ∑ d ∈ m.divisors, sqf3 d / (m : ℝ) := by
          rw [← div_eq_mul_inv, Finset.sum_div]
  have step2 : ∑ m ∈ Icc 1 M, ∑ d ∈ m.divisors, sqf3 d / (m : ℝ)
      = ∑ d ∈ Icc 1 M, ∑ k ∈ Icc 1 (M / d), sqf3 d / ((d : ℝ) * (k : ℝ)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 / x.2⟩) (fun y => ⟨y.1 * y.2, y.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, d⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
      obtain ⟨⟨hm1, hmM⟩, hdvd, hm0⟩ := hx
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdm : d ≤ m := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨hd0, hdm.trans hmM⟩, (Nat.one_le_div_iff hd0).mpr hdm, Nat.div_le_div_right hmM⟩
    · rintro ⟨d, k⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hy ⊢
      obtain ⟨⟨hd1, hdM⟩, hk1, hkM⟩ := hy
      have hdk : d * k ≤ M := by
        have h := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hkM
        rw [mul_comm]
        exact h
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hdk⟩,
        dvd_mul_right d k, Nat.mul_ne_zero (by omega) (by omega)⟩
    · rintro ⟨m, d⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
      obtain ⟨⟨hm1, hmM⟩, hdvd, hm0⟩ := hx
      simp only [Nat.mul_div_cancel' hdvd]
    · rintro ⟨d, k⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
      obtain ⟨⟨hd1, hdM⟩, hk1, hkM⟩ := hy
      simp only [Nat.mul_div_cancel_left _ (by omega : 0 < d)]
    · rintro ⟨m, d⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
      obtain ⟨⟨hm1, hmM⟩, hdvd, hm0⟩ := hx
      have hcast : ((d : ℝ)) * (((m / d : ℕ)) : ℝ) = (m : ℝ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
      simp only [hcast]
  have step3 : ∀ d ∈ Icc 1 M, ∑ k ∈ Icc 1 (M / d), sqf3 d / ((d : ℝ) * (k : ℝ))
      ≤ (sqf3 d / (d : ℝ)) * (1 + Real.log M) := by
    intro d hd
    obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
    have hrw : ∀ k : ℕ, sqf3 d / ((d : ℝ) * (k : ℝ)) = (sqf3 d / (d : ℝ)) * ((k : ℝ))⁻¹ := by
      intro k
      rw [div_mul_eq_div_div, div_eq_mul_inv (sqf3 d / (d : ℝ))]
    calc ∑ k ∈ Icc 1 (M / d), sqf3 d / ((d : ℝ) * (k : ℝ))
        = (sqf3 d / (d : ℝ)) * ∑ k ∈ Icc 1 (M / d), ((k : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => hrw k
      _ ≤ (sqf3 d / (d : ℝ)) * (1 + Real.log M) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sqf3_nonneg d) (Nat.cast_nonneg d))
          exact sum_Icc_inv_le ((Nat.one_le_div_iff (by omega)).mpr hdM) (Nat.div_le_self M d)
  calc ∑ m ∈ Icc 1 M, ((m : ℝ) / (Nat.totient m)) ^ 2 / m
      ≤ ∑ m ∈ Icc 1 M, ∑ d ∈ m.divisors, sqf3 d / (m : ℝ) := step1
    _ = ∑ d ∈ Icc 1 M, ∑ k ∈ Icc 1 (M / d), sqf3 d / ((d : ℝ) * (k : ℝ)) := step2
    _ ≤ ∑ d ∈ Icc 1 M, (sqf3 d / (d : ℝ)) * (1 + Real.log M) := Finset.sum_le_sum step3
    _ = (∑ d ∈ Icc 1 M, sqf3 d / (d : ℝ)) * (1 + Real.log M) := by rw [Finset.sum_mul]
    _ ≤ Real.exp 3 * (1 + Real.log M) := by
        refine mul_le_mul_of_nonneg_right (sum_sqf3_div_le M) ?_
        linarith
end Carmichael
end
section
namespace Carmichael
noncomputable section
open Finset Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega
theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) = if l = m then μ l else 0 := by
  have h : ∀ n > 0, n ∈ {n : ℕ | Squarefree n} →
      (∑ x ∈ n.divisorsAntidiagonal, μ x.fst • (if l = x.snd then (μ l : ℤ) else 0)) =
        (if l ∣ n then (μ n : ℤ) else 0) := by
    intro n hn_pos hn
    rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => μ x • if l = y then (μ l : ℤ) else 0)]
    by_cases hl : l ∣ n
    · rw [if_pos hl, Finset.sum_eq_single l]
      · have hmul : n / l * l = n := Nat.div_mul_cancel hl
        rw [if_pos rfl, smul_eq_mul,
          ← isMultiplicative_moebius.map_mul_of_coprime
            (coprime_of_squarefree_mul (by rw [hmul]; exact hn)), hmul]
      · intro d _ hdl
        rw [if_neg fun hld => hdl hld.symm, smul_zero]
      · intro hl'
        exact absurd (Nat.mem_divisors.mpr ⟨hl, hn_pos.ne'⟩) hl'
    · rw [if_neg hl, Finset.sum_eq_zero]
      intro d hd
      rw [if_neg fun hld => hl (by rw [hld]; exact dvd_of_mem_divisors hd), smul_zero]
  exact (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    (f := fun i => if l ∣ i then (μ i : ℤ) else 0)
    (g := fun n => if l = n then (μ l : ℤ) else 0)
    {n | Squarefree n} (fun _ _ hmn hn => hn.squarefree_of_dvd hmn)).mpr h m
    (Nat.pos_of_ne_zero hm.ne_zero) hm
theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℤ) else 0) = if l = m then μ l else 0 := by
  calc (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℤ) else 0)
      = ∑ d ∈ P.divisors, if d ∣ m then (if l ∣ d then (μ d : ℤ) else 0) else 0 := by
        refine sum_congr rfl fun d _ => ?_
        rw [← ite_and]
        exact if_congr and_comm rfl rfl
    _ = ∑ d ∈ P.divisors.filter (· ∣ m), if l ∣ d then (μ d : ℤ) else 0 :=
        (sum_filter _ _).symm
    _ = ∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0 := by
        rw [Nat.divisors_filter_dvd_of_dvd hP.ne_zero hm]
    _ = if l = m then μ l else 0 :=
        moebius_inv_dvd_lower_bound l m (hP.squarefree_of_dvd hm)
theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  have h := moebius_inv_dvd_lower_bound' hP l m hm
  calc (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0)
      = ((∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℤ) else 0 : ℤ) : ℝ) := by
        rw [Int.cast_sum]
        refine sum_congr rfl fun d _ => ?_
        split_ifs <;> simp
    _ = ((if l = m then μ l else 0 : ℤ) : ℝ) := by rw [h]
    _ = if l = m then (μ l : ℝ) else 0 := by split_ifs <;> simp
variable (s : SelbergSieve)
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors s.prodPrimes, if (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0
theorem selbergBoundingSum_pos : 0 < selbergBoundingSum s := by
  unfold selbergBoundingSum
  rw [← sum_filter]
  apply sum_pos
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    exact selbergTerms_pos hl.1.1
  · refine ⟨1, ?_⟩
    simp only [mem_filter, Nat.one_mem_divisors, Nat.cast_one, one_pow]
    exact ⟨prodPrimes_ne_zero, s.one_le_level⟩
theorem selbergBoundingSum_ne_zero : selbergBoundingSum s ≠ 0 :=
  (selbergBoundingSum_pos s).ne'
theorem selbergBoundingSum_nonneg : 0 ≤ selbergBoundingSum s :=
  (selbergBoundingSum_pos s).le
def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors s.prodPrimes,
        if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
  else 0
theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬d ∣ s.prodPrimes) :
    selbergWeights s d = 0 := by
  rw [selbergWeights, if_neg hd]
theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬(d : ℝ) ^ 2 ≤ s.level) :
    selbergWeights s d = 0 := by
  unfold selbergWeights
  split_ifs with h
  · rw [mul_eq_zero_of_right]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg fun hyp => hd ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.pos_of_mem_divisors hm
    calc (d : ℝ) ^ 2 = (d : ℝ) ^ 2 * 1 := by ring
      _ ≤ (d : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact one_le_pow₀ hm1
      _ = ((d : ℝ) * m) ^ 2 := by ring
      _ ≤ s.level := hyp.1
  · rfl
theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ selbergWeights s d * μ d := by
  have h1 : (0 : ℝ) ≤ (s.nu d)⁻¹ := inv_nonneg.mpr (nu_pos_of_dvd_prodPrimes hdP).le
  have h2 : (0 : ℝ) ≤ s.selbergTerms d := (selbergTerms_pos hdP).le
  have h3 : (0 : ℝ) ≤ (selbergBoundingSum s)⁻¹ :=
    inv_nonneg.mpr (selbergBoundingSum_nonneg s)
  have h4 : (0 : ℝ) ≤ ∑ m ∈ divisors s.prodPrimes,
      if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0 := by
    apply sum_nonneg
    intro m hm
    split_ifs with h
    · exact (selbergTerms_pos (dvd_of_mem_divisors hm)).le
    · rfl
  unfold selbergWeights
  rw [if_pos hdP]
  calc (0 : ℝ)
      ≤ ((μ d : ℝ) * μ d) *
          ((s.nu d)⁻¹ * s.selbergTerms d * (selbergBoundingSum s)⁻¹ *
            ∑ m ∈ divisors s.prodPrimes,
              if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0) := by
        apply mul_nonneg (mul_self_nonneg _)
        exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4
    _ = (s.nu d)⁻¹ * s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
          (∑ m ∈ divisors s.prodPrimes,
            if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0) *
          μ d := by ring
theorem sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬k ∣ l → f l = 0) :
    (∑ l ∈ n.divisors, f l) = ∑ m ∈ n.divisors, if k * m ∣ n then f (k * m) else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · exact fun m _ => if_neg fun hkmn => hkn ((Nat.dvd_mul_right k m).trans hkmn)
    · intro l hl
      by_cases hkl : k ∣ l
      · exact absurd (hkl.trans (dvd_of_mem_divisors hl)) hkn
      · exact h l (dvd_of_mem_divisors hl) hkl
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk => hn (zero_dvd_iff.mp (hk ▸ hkn))
  calc (∑ l ∈ n.divisors, f l)
      = ∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l = k * m then f l else 0 := by
        refine sum_congr rfl fun l hl => ?_
        by_cases hkl : k ∣ l
        · rw [Finset.sum_eq_single (l / k)]
          · rw [if_pos (Nat.mul_div_cancel' hkl).symm]
          · intro m _ hmlk
            refine if_neg fun hlkm => hmlk ?_
            rw [hlkm, Nat.mul_div_cancel_left m hk_pos]
          · intro hnk
            exact absurd (Nat.mem_divisors.mpr
              ⟨(Nat.div_dvd_of_dvd hkl).trans (dvd_of_mem_divisors hl), hn⟩) hnk
        · rw [h l (dvd_of_mem_divisors hl) hkl]
          exact (Finset.sum_eq_zero fun m _ => ite_self 0).symm
    _ = ∑ m ∈ n.divisors, if k * m ∣ n then f (k * m) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        by_cases hdvd : k * m ∣ n
        · rw [if_pos hdvd,
            Finset.sum_ite_eq_of_mem' n.divisors (k * m) f (Nat.mem_divisors.mpr ⟨hdvd, hn⟩)]
        · rw [if_neg hdvd, Finset.sum_eq_zero]
          intro l hl
          exact if_neg fun hlkm => hdvd (by rw [← hlkm]; exact dvd_of_mem_divisors hl)
theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    s.nu d * selbergWeights s d =
      (selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes,
          if d ∣ l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · rw [selbergWeights_eq_zero_of_not_dvd s h_dvd, mul_zero, Finset.sum_eq_zero, mul_zero]
    intro l hl
    exact if_neg fun h => h_dvd (h.1.trans (dvd_of_mem_divisors hl))
  have hnu_ne : s.nu d ≠ 0 := nu_ne_zero h_dvd
  apply symm
  calc ((selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes,
          if d ∣ l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0)
      = ∑ l ∈ divisors s.prodPrimes,
          (selbergBoundingSum s)⁻¹ * μ d *
            (if d ∣ l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0) := by
        rw [mul_sum]
    _ = ∑ m ∈ divisors s.prodPrimes,
          if d * m ∣ s.prodPrimes then
            (selbergBoundingSum s)⁻¹ * μ d *
              (if d ∣ d * m ∧ ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level then
                s.selbergTerms (d * m) else 0)
          else 0 := by
        apply sum_mul_subst d s.prodPrimes
        intro l _ hdl
        rw [if_neg fun hc => hdl hc.1, mul_zero]
    _ = ∑ m ∈ divisors s.prodPrimes,
          s.nu d * ((s.nu d)⁻¹ * s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
            (if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0)) := by
        refine sum_congr rfl fun m hm => ?_
        rw [mul_ite_zero, ← ite_and,
          show s.nu d * ((s.nu d)⁻¹ * s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
            (if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0)) =
            if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then
              s.nu d * ((s.nu d)⁻¹ * s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
                s.selbergTerms m)
            else 0 from by split_ifs <;> ring]
        refine if_ctx_congr ⟨fun hc => ?_, fun hc => ?_⟩ (fun hc => ?_) fun _ => rfl
        · refine ⟨?_, (coprime_of_squarefree_mul
            (squarefree_of_dvd_prodPrimes hc.1)).symm⟩
          have := hc.2.2
          push_cast at this ⊢
          exact this
        · refine ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd hc.2.symm h_dvd
            (dvd_of_mem_divisors hm), dvd_mul_right d m, ?_⟩
          push_cast
          exact hc.1
        · have hcop : Nat.Coprime d m := hc.2.symm
          rw [selbergTerms_isMultiplicative.map_mul_of_coprime hcop]
          calc (selbergBoundingSum s)⁻¹ * (μ d : ℝ) *
                (s.selbergTerms d * s.selbergTerms m)
              = (s.nu d * (s.nu d)⁻¹) *
                  (s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ * s.selbergTerms m) := by
                rw [mul_inv_cancel₀ hnu_ne]
                ring
            _ = _ := by ring
    _ = s.nu d * ((s.nu d)⁻¹ * s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
          ∑ m ∈ divisors s.prodPrimes,
            if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0) := by
        rw [mul_sum, mul_sum]
    _ = s.nu d * selbergWeights s d := by
        unfold selbergWeights
        rw [if_pos h_dvd]
theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * selbergWeights s d else 0) =
      if (l : ℝ) ^ 2 ≤ s.level then
        s.selbergTerms l * μ l * (selbergBoundingSum s)⁻¹ else 0 := by
  calc (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * selbergWeights s d else 0)
      = ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ (k : ℝ) ^ 2 ≤ s.level then
            s.selbergTerms k * (selbergBoundingSum s)⁻¹ * (μ d : ℝ) else 0 := by
        refine sum_congr rfl fun d _ => ?_
        rw [selbergWeights_eq_dvds_sum, mul_sum, ite_sum_zero]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_ite_zero, ← ite_and]
        exact if_ctx_congr Iff.rfl (fun _ => by ring) fun _ => rfl
    _ = ∑ k ∈ divisors s.prodPrimes,
          if (k : ℝ) ^ 2 ≤ s.level then
            (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) *
              s.selbergTerms k * (selbergBoundingSum s)⁻¹
          else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        apply symm
        rw [← boole_mul, sum_mul, sum_mul, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ← ite_and]
        exact if_ctx_congr (by tauto) (fun _ => by ring) fun _ => rfl
    _ = ∑ k ∈ divisors s.prodPrimes,
          if k = l then
            (if (k : ℝ) ^ 2 ≤ s.level then
              s.selbergTerms k * μ k * (selbergBoundingSum s)⁻¹ else 0)
          else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l k
            (dvd_of_mem_divisors hk),
          ite_zero_mul, ite_zero_mul, ← ite_and, ← ite_and]
        exact if_ctx_congr ⟨fun hc => ⟨hc.2.symm, hc.1⟩, fun hc => ⟨hc.2, hc.1.symm⟩⟩
          (fun hc => by rw [hc.1]; ring) fun _ => rfl
    _ = if (l : ℝ) ^ 2 ≤ s.level then
          s.selbergTerms l * μ l * (selbergBoundingSum s)⁻¹ else 0 := by
        rw [Finset.sum_ite_eq_of_mem' (divisors s.prodPrimes) l _ hl]
def selbergMuPlus : ℕ → ℝ := lambdaSquared (selbergWeights s)
theorem selbergWeights_one : selbergWeights s 1 = 1 := by
  unfold selbergWeights
  rw [if_pos (one_dvd _), s.nu_mult.map_one, selbergTerms_isMultiplicative.map_one]
  simp only [inv_one, one_mul, ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one,
    Nat.cast_one, Nat.coprime_one_right_iff, and_true]
  exact inv_mul_cancel₀ (selbergBoundingSum_ne_zero s)
theorem upperMoebius_selbergMuPlus : IsUpperMoebius (selbergMuPlus s) :=
  upperMoebius_lambdaSquared (selbergWeights s) (selbergWeights_one s)
theorem mainSum_selbergMuPlus : s.mainSum (selbergMuPlus s) = (selbergBoundingSum s)⁻¹ := by
  rw [selbergMuPlus, mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc (∑ l ∈ divisors s.prodPrimes, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ divisors s.prodPrimes,
          if l ∣ d then s.nu d * selbergWeights s d else 0) ^ 2)
      = ∑ l ∈ divisors s.prodPrimes,
          (if (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0) *
            ((selbergBoundingSum s)⁻¹) ^ 2 := by
        refine sum_congr rfl fun l hl => ?_
        rw [selbergWeights_diagonalisation s l hl, apply_ite (· ^ 2),
          zero_pow (two_ne_zero), mul_ite_zero, ite_zero_mul]
        refine if_ctx_congr Iff.rfl (fun _ => ?_) fun _ => rfl
        have hgl : s.selbergTerms l ≠ 0 := (selbergTerms_pos (dvd_of_mem_divisors hl)).ne'
        have hmu : (μ l : ℝ) ^ 2 = 1 := by
          rw [← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree
            (squarefree_of_mem_divisors_prodPrimes hl), Int.cast_one]
        calc (s.selbergTerms l)⁻¹ *
              (s.selbergTerms l * μ l * (selbergBoundingSum s)⁻¹) ^ 2
            = ((s.selbergTerms l)⁻¹ * s.selbergTerms l) * s.selbergTerms l *
                (μ l : ℝ) ^ 2 * ((selbergBoundingSum s)⁻¹) ^ 2 := by ring
          _ = s.selbergTerms l * ((selbergBoundingSum s)⁻¹) ^ 2 := by
              rw [inv_mul_cancel₀ hgl, hmu]
              ring
    _ = (selbergBoundingSum s)⁻¹ := by
        rw [← sum_mul,
          show (∑ l ∈ divisors s.prodPrimes,
              if (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0) =
            selbergBoundingSum s from rfl,
          sq, ← mul_assoc, mul_inv_cancel₀ (selbergBoundingSum_ne_zero s), one_mul]
theorem eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : m.Coprime d) :
    k = d.gcd (k * m) := by
  obtain ⟨r, rfl⟩ := hkd
  have hrm : r.Coprime m := (hmd.coprime_dvd_right (dvd_mul_left r k)).symm
  have hrm1 : r.gcd m = 1 := hrm
  rw [Nat.gcd_mul_left, hrm1, mul_one]
theorem gcd_fibre_iff {d k m : ℕ} (hdP : d ∣ s.prodPrimes) (hkd : k ∣ d)
    (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    (k * m ∣ s.prodPrimes ∧ k = d.gcd (k * m) ∧ ((k * m : ℕ) : ℝ) ^ 2 ≤ s.level) ↔
      (((k : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d) := by
  have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
  constructor
  · rintro ⟨hkmP, hgcd, hy⟩
    refine ⟨by push_cast at hy ⊢; exact hy, ?_⟩
    obtain ⟨r, rfl⟩ := hkd
    have hmk : m.Coprime k :=
      (coprime_of_squarefree_mul (squarefree_of_dvd_prodPrimes hkmP)).symm
    have hrm1 : r.gcd m = 1 := by
      rw [Nat.gcd_mul_left] at hgcd
      have hcancel : k * 1 = k * r.gcd m := by rw [mul_one, ← hgcd]
      exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk0) hcancel).symm
    have hmr : m.Coprime r := Nat.Coprime.symm hrm1
    exact Nat.Coprime.mul_right hmk hmr
  · rintro ⟨hy, hcop⟩
    refine ⟨?_, eq_gcd_mul_of_dvd_of_coprime hkd hcop, by push_cast; exact hy⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (hcop.coprime_dvd_right hkd).symm
      (dvd_of_mem_divisors hk) (dvd_of_mem_divisors hm)
theorem gcd_fibre_sum_eq {d k : ℕ} (hdP : d ∣ s.prodPrimes) (hkd : k ∣ d)
    (hk : k ∈ divisors s.prodPrimes) :
    (∑ l ∈ divisors s.prodPrimes,
        if k = d.gcd l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0) =
      s.selbergTerms k *
        ∑ m ∈ divisors s.prodPrimes,
          if ((k : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0 := by
  calc (∑ l ∈ divisors s.prodPrimes,
        if k = d.gcd l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0)
      = ∑ m ∈ divisors s.prodPrimes,
          if k * m ∣ s.prodPrimes then
            (if k = d.gcd (k * m) ∧ ((k * m : ℕ) : ℝ) ^ 2 ≤ s.level then
              s.selbergTerms (k * m) else 0)
          else 0 := by
        apply sum_mul_subst k s.prodPrimes
        intro l _ hkl
        apply if_neg
        rintro ⟨hgcd, -⟩
        exact hkl (by rw [hgcd]; exact Nat.gcd_dvd_right d l)
    _ = ∑ m ∈ divisors s.prodPrimes,
          s.selbergTerms k *
            (if ((k : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0) := by
        refine sum_congr rfl fun m hm => ?_
        rw [← ite_and, mul_ite_zero]
        refine if_ctx_congr (gcd_fibre_iff s hdP hkd hk hm) (fun hc => ?_) fun _ => rfl
        have hkm : k.Coprime m := ((hc.2).coprime_dvd_right hkd).symm
        rw [selbergTerms_isMultiplicative.map_mul_of_coprime hkm]
    _ = s.selbergTerms k *
          ∑ m ∈ divisors s.prodPrimes,
            if ((k : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0 := by
        rw [mul_sum]
theorem selbergWeights_mul_mu_mul_le_selbergBoundingSum {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    selbergWeights s d * μ d * selbergBoundingSum s ≤ selbergBoundingSum s := by
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
  calc selbergWeights s d * ↑(μ d) * selbergBoundingSum s
      = ∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            s.selbergTerms k *
              ∑ m ∈ divisors s.prodPrimes,
                if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
          else 0 := by
        have hmu : (μ d : ℝ) ^ 2 = 1 := by
          rw [← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree
            (squarefree_of_dvd_prodPrimes hdP), Int.cast_one]
        calc selbergWeights s d * ↑(μ d) * selbergBoundingSum s
            = (s.nu d)⁻¹ * s.selbergTerms d * ((μ d : ℝ) ^ 2) *
                ((selbergBoundingSum s)⁻¹ * selbergBoundingSum s) *
                ∑ m ∈ divisors s.prodPrimes,
                  if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then
                    s.selbergTerms m else 0 := by
              unfold selbergWeights
              rw [if_pos hdP]
              ring
          _ = (∑ k ∈ divisors s.prodPrimes, if k ∣ d then s.selbergTerms k else 0) *
                ∑ m ∈ divisors s.prodPrimes,
                  if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then
                    s.selbergTerms m else 0 := by
              rw [hmu, inv_mul_cancel₀ (selbergBoundingSum_ne_zero s),
                sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
              ring
          _ = ∑ k ∈ divisors s.prodPrimes,
                if k ∣ d then
                  s.selbergTerms k *
                    ∑ m ∈ divisors s.prodPrimes,
                      if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then
                        s.selbergTerms m else 0
                else 0 := by
              rw [sum_mul]
              exact sum_congr rfl fun k _ => by rw [ite_zero_mul]
    _ ≤ ∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            s.selbergTerms k *
              ∑ m ∈ divisors s.prodPrimes,
                if ((k : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
          else 0 := by
        apply sum_le_sum
        intro k _
        split_ifs with hkd
        swap
        · exact le_refl 0
        apply mul_le_mul_of_nonneg_left _ (selbergTerms_pos (hkd.trans hdP)).le
        apply sum_le_sum
        intro m hm
        split_ifs with h1 h2 h2
        · exact le_refl _
        · exfalso
          apply h2
          refine ⟨le_trans ?_ h1.1, h1.2⟩
          have hkd' : (k : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hd_ne) hkd
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hbase : (k : ℝ) * m ≤ (d : ℝ) * m := mul_le_mul_of_nonneg_right hkd' hm0
          have hk0 : (0 : ℝ) ≤ (k : ℝ) * m := mul_nonneg (Nat.cast_nonneg k) hm0
          exact pow_le_pow_left₀ hk0 hbase 2
        · exact (selbergTerms_pos (dvd_of_mem_divisors hm)).le
        · exact le_refl _
    _ = ∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes,
          if k = d.gcd l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0 := by
        refine sum_congr rfl fun k hk => ?_
        by_cases hkd : k ∣ d
        swap
        · rw [if_neg hkd, eq_comm, Finset.sum_eq_zero]
          intro l _
          apply if_neg
          rintro ⟨hgcd, -⟩
          exact hkd (by rw [hgcd]; exact Nat.gcd_dvd_left d l)
        rw [if_pos hkd]
        exact (gcd_fibre_sum_eq s hdP hkd hk).symm
    _ = selbergBoundingSum s := by
        rw [sum_comm]
        calc (∑ l ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
              if k = d.gcd l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0)
            = ∑ l ∈ divisors s.prodPrimes,
                if (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0 := by
              refine sum_congr rfl fun l _ => ?_
              have hmem : d.gcd l ∈ divisors s.prodPrimes :=
                Nat.mem_divisors.mpr
                  ⟨(Nat.gcd_dvd_left d l).trans hdP, prodPrimes_ne_zero⟩
              calc (∑ k ∈ divisors s.prodPrimes,
                    if k = d.gcd l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0)
                  = ∑ k ∈ divisors s.prodPrimes,
                      if k = d.gcd l then
                        (if (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0)
                      else 0 := by
                    refine sum_congr rfl fun k _ => ?_
                    rw [ite_and]
                _ = if (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0 :=
                    Finset.sum_ite_eq_of_mem' _ _ _ hmem
          _ = selbergBoundingSum s := rfl
theorem selberg_bound_weights (d : ℕ) : |selbergWeights s d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [selbergWeights_eq_zero_of_not_dvd s hdP, abs_zero]
    exact zero_le_one
  have hle : selbergWeights s d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_right _ (selbergBoundingSum_pos s)
    rw [one_mul]
    exact selbergWeights_mul_mu_mul_le_selbergBoundingSum s hdP
  calc |selbergWeights s d|
      = |selbergWeights s d| * |(μ d : ℝ)| := by
        rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree
          (squarefree_of_dvd_prodPrimes hdP), Int.cast_one, mul_one]
    _ = |selbergWeights s d * μ d| := (abs_mul _ _).symm
    _ = selbergWeights s d * μ d := abs_of_nonneg (selbergWeights_mul_mu_nonneg s d hdP)
    _ ≤ 1 := hle
private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ d : ℕ, ¬(d : ℝ) ^ 2 ≤ y → w d = 0) {d : ℕ} (hd : ¬(d : ℝ) ≤ y)
    (d1 d2 : ℕ) (h : d = d1.lcm d2) (hle : d1 ≤ d2) : w d1 * w d2 = 0 := by
  by_cases hyp : (d2 : ℝ) ^ 2 ≤ y
  swap
  · rw [hw d2 hyp, mul_zero]
  exfalso
  apply hd
  have hy0 : (0 : ℝ) ≤ y := le_trans (sq_nonneg _) hyp
  rcases Nat.eq_zero_or_pos d1 with h0 | h1_pos
  · rw [h, h0, Nat.lcm_zero_left, Nat.cast_zero]
    exact hy0
  have h2_pos : 0 < d2 := lt_of_lt_of_le h1_pos hle
  have hdvd : d ∣ d1 * d2 := by
    rw [h]
    exact Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1)
  have hle_nat : d ≤ d1 * d2 := Nat.le_of_dvd (Nat.mul_pos h1_pos h2_pos) hdvd
  calc (d : ℝ) ≤ ((d1 * d2 : ℕ) : ℝ) := by exact_mod_cast hle_nat
    _ ≤ (d2 : ℝ) ^ 2 := by
        push_cast
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg d2)
    _ ≤ y := hyp
theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬(d : ℝ) ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬(d : ℝ) ≤ y) :
    lambdaSquared w d = 0 := by
  unfold lambdaSquared
  apply Finset.sum_eq_zero
  intro d1 _
  apply Finset.sum_eq_zero
  intro d2 _
  split_ifs with h
  · rcases le_total d1 d2 with hle | hle
    · exact lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
    · rw [mul_comm]
      exact lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
        (h.trans (Nat.lcm_comm d1 d2)) hle
  · rfl
theorem selbergMuPlus_eq_zero (d : ℕ) (hd : ¬(d : ℝ) ≤ s.level) : selbergMuPlus s d = 0 :=
  lambdaSquared_eq_zero_of_support (selbergWeights s) s.level
    (fun _ h => selbergWeights_eq_zero s _ h) d hd
theorem cardDistinctFactors_eq_card_primeFactors (n : ℕ) : ω n = #n.primeFactors := by
  rw [ArithmeticFunction.cardDistinctFactors_apply]
  exact (List.card_toFinset _).symm
theorem card_lcm_fibre {n : ℕ} (hn : Squarefree n) {d1 : ℕ} (hd1 : d1 ∣ n) :
    #{d2 ∈ n.divisors | n = d1.lcm d2} = #d1.divisors := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have hc : d1 * (n / d1) = n := Nat.mul_div_cancel' hd1
  set c := n / d1 with hc_def
  have hd10 : d1 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hc
    exact hn0 hc.symm
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, mul_zero] at hc
    exact hn0 hc.symm
  have hcop : d1.Coprime c := coprime_of_squarefree_mul (by rw [hc]; exact hn)
  have hcd2 : ∀ d2 ∈ {d2 ∈ n.divisors | n = d1.lcm d2}, c ∣ d2 := by
    intro d2 hd2
    rw [mem_filter, Nat.mem_divisors] at hd2
    have hn_dvd : n ∣ d1 * d2 := by
      rw [hd2.2]
      exact Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1)
    rw [← hc] at hn_dvd
    exact (mul_dvd_mul_iff_left hd10).mp hn_dvd
  apply Finset.card_bij' (fun d2 _ => d2 / c) (fun a _ => a * c)
  ·
    intro d2 hd2
    have hcd := hcd2 d2 hd2
    rw [mem_filter, Nat.mem_divisors] at hd2
    have hd2n : d2 ∣ n := hd2.1.1
    rw [Nat.mem_divisors]
    refine ⟨?_, hd10⟩
    have : d2 / c * c ∣ d1 * c := by
      rw [Nat.div_mul_cancel hcd, hc]
      exact hd2n
    exact (mul_dvd_mul_iff_right hc0).mp this
  ·
    intro a ha
    rw [Nat.mem_divisors] at ha
    have hacn : a * c ∣ n := by
      rw [← hc]
      exact mul_dvd_mul_right ha.1 c
    rw [mem_filter, Nat.mem_divisors]
    refine ⟨⟨hacn, hn0⟩, ?_⟩
    apply Nat.dvd_antisymm
    · rw [← hc]
      apply hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left d1 (a * c))
      exact (dvd_mul_left c a).trans (Nat.dvd_lcm_right _ _)
    · exact Nat.lcm_dvd hd1 hacn
  ·
    intro d2 hd2
    exact Nat.div_mul_cancel (hcd2 d2 hd2)
  ·
    intro a _
    exact Nat.mul_div_cancel a (Nat.pos_of_ne_zero hc0)
theorem sum_sum_ite_lcm_eq {n : ℕ} (hn : Squarefree n) :
    (∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (1 : ℝ) else 0) =
      3 ^ ω n := by
  calc (∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (1 : ℝ) else 0)
      = ∑ d1 ∈ n.divisors, ((ArithmeticFunction.sigma 0 d1 : ℕ) : ℝ) := by
        refine sum_congr rfl fun d1 hd1 => ?_
        rw [Finset.sum_boole, card_lcm_fibre hn (dvd_of_mem_divisors hd1),
          ArithmeticFunction.sigma_zero_apply]
    _ = ∑ d1 ∈ n.divisors,
          ((ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) d1 := by
        exact sum_congr rfl fun d1 _ => by rw [ArithmeticFunction.natCoe_apply]
    _ = ∏ p ∈ n.primeFactors,
          (1 + ((ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) :
            ArithmeticFunction ℝ) p) :=
        (ArithmeticFunction.isMultiplicative_sigma.natCast.prodPrimeFactors_one_add_of_squarefree
          hn).symm
    _ = ∏ _p ∈ n.primeFactors, (3 : ℝ) := by
        refine prod_congr rfl fun p hp => ?_
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        rw [ArithmeticFunction.natCoe_apply,
          show ArithmeticFunction.sigma 0 p = 2 by
            rw [← pow_one p, ArithmeticFunction.sigma_zero_apply_prime_pow hp']]
        norm_num
    _ = 3 ^ ω n := by
        rw [prod_const, cardDistinctFactors_eq_card_primeFactors]
theorem selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors s.prodPrimes) :
    |selbergMuPlus s n| ≤ (3 : ℝ) ^ ω n := by
  calc |selbergMuPlus s n|
      = |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors,
          if n = d1.lcm d2 then selbergWeights s d1 * selbergWeights s d2 else 0| := rfl
    _ ≤ ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors,
          if n = d1.lcm d2 then selbergWeights s d1 * selbergWeights s d2 else 0| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors,
          |if n = d1.lcm d2 then selbergWeights s d1 * selbergWeights s d2 else 0| :=
        sum_le_sum fun d1 _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (1 : ℝ) else 0 := by
        refine sum_le_sum fun d1 _ => sum_le_sum fun d2 _ => ?_
        rw [apply_ite abs, abs_zero]
        split_ifs
        · rw [abs_mul]
          exact mul_le_one₀ (selberg_bound_weights s d1) (abs_nonneg _)
            (selberg_bound_weights s d2)
        · exact le_refl 0
    _ = (3 : ℝ) ^ ω n := sum_sum_ite_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn)
theorem selberg_bound_errSum :
    s.errSum (selbergMuPlus s) ≤
      ∑ d ∈ divisors s.prodPrimes,
        if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0 := by
  unfold errSum
  apply sum_le_sum
  intro d hd
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (selberg_bound_muPlus s d hd) (abs_nonneg _)
  · rw [selbergMuPlus_eq_zero s d h, abs_zero, zero_mul]
theorem selberg_bound :
    s.siftedSum ≤
      s.totalMass / selbergBoundingSum s +
        ∑ d ∈ divisors s.prodPrimes,
          if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0 := by
  calc s.siftedSum
      ≤ s.totalMass * s.mainSum (selbergMuPlus s) + s.errSum (selbergMuPlus s) :=
        siftedSum_le_mainSum_errSum_of_upperMoebius _ (upperMoebius_selbergMuPlus s)
    _ ≤ _ := by
        apply _root_.add_le_add
        · rw [mainSum_selbergMuPlus s, div_eq_mul_inv]
        · exact selberg_bound_errSum s
end
end Carmichael
end
section
namespace Carmichael
noncomputable section
open Finset Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega
lemma geom_sum_range_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ k ∈ range n, x ^ k ≤ (1 - x)⁻¹ := by
  have hne : x ≠ 1 := ne_of_lt h1
  have hpos : 0 < 1 - x := by linarith
  rw [geom_sum_eq hne, show (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) by
    rw [div_eq_div_iff (by linarith) hpos.ne']; ring]
  rw [div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
  have := pow_nonneg h0 n
  linarith
lemma geom_sum_Icc_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ k ∈ Icc 1 n, x ^ k ≤ x * (1 - x)⁻¹ := by
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have hins : range (n + 1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have h00 : (0 : ℕ) ∉ Icc 1 n := by simp
  have hb := geom_sum_range_le h0 h1 (n + 1)
  rw [hins, sum_insert h00, pow_zero] at hb
  have heq : x * (1 - x)⁻¹ = (1 - x)⁻¹ - 1 := by
    field_simp
    ring
  rw [heq]
  linarith
lemma comp_mult_map_prod {α : Type*} (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hfm : ∀ a b : ℕ, f (a * b) = f a * f b) (s : Finset α) (g : α → ℕ) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hf1
  | cons a s ha ih => rw [prod_cons, prod_cons, hfm, ih]
lemma sum_le_prod_sum_pow (Q : Finset ℕ) (K : Finset ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ n : ℕ, 0 ≤ f n) (hf1 : f 1 = 1) (hfm : ∀ a b : ℕ, f (a * b) = f a * f b)
    (A : Finset ℕ) (hA0 : ∀ n ∈ A, n ≠ 0) (hAQ : ∀ n ∈ A, n.primeFactors ⊆ Q)
    (hAK : ∀ n ∈ A, ∀ p ∈ Q, n.factorization p ∈ K) :
    ∑ n ∈ A, f n ≤ ∏ p ∈ Q, ∑ k ∈ K, f (p ^ k) := by
  classical
  rw [Finset.prod_sum]
  have hrepr : ∀ n ∈ A, n = ∏ p ∈ Q, p ^ n.factorization p := by
    intro n hn
    have h1 : (n.factorization.prod fun p k => p ^ k) = n :=
      Nat.prod_factorization_pow_eq_self (hA0 n hn)
    rw [Finsupp.prod, Nat.support_factorization] at h1
    calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := h1.symm
      _ = ∏ p ∈ Q, p ^ n.factorization p := by
          apply Finset.prod_subset (hAQ n hn)
          intro p _ hp
          rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
          rw [hp, pow_zero]
  have hval : ∀ n ∈ A,
      f n = ∏ x ∈ Q.attach, f (x.1 ^ n.factorization x.1) := by
    intro n hn
    conv_lhs => rw [hrepr n hn]
    rw [comp_mult_map_prod f hf1 hfm,
      ← Finset.prod_attach Q (fun p => f (p ^ n.factorization p))]
  calc ∑ n ∈ A, f n
      = ∑ n ∈ A, ∏ x ∈ Q.attach,
          f (x.1 ^ (fun p (_ : p ∈ Q) => n.factorization p) x.1 x.2) :=
        sum_congr rfl fun n hn => hval n hn
    _ = ∑ e ∈ A.image (fun n => fun p (_ : p ∈ Q) => n.factorization p),
          ∏ x ∈ Q.attach, f (x.1 ^ e x.1 x.2) := by
        rw [Finset.sum_image]
        intro n₁ h₁ n₂ h₂ he
        apply Nat.eq_of_factorization_eq (hA0 _ h₁) (hA0 _ h₂)
        intro p
        by_cases hp : p ∈ Q
        · exact congrFun (congrFun he p) hp
        · have hz : ∀ n₀, n₀ ∈ A → n₀.factorization p = 0 := by
            intro n₀ h₀
            by_contra hc
            exact hp (hAQ _ h₀ (by
              rw [← Nat.support_factorization]
              exact Finsupp.mem_support_iff.mpr hc))
          rw [hz _ h₁, hz _ h₂]
    _ ≤ ∑ e ∈ Q.pi (fun _ => K), ∏ x ∈ Q.attach, f (x.1 ^ e x.1 x.2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · rw [Finset.image_subset_iff]
          intro n hn
          rw [Finset.mem_pi]
          intro p hp
          exact hAK n hn p hp
        · intro e _ _
          exact Finset.prod_nonneg fun x _ => hf0 _
lemma card_divisors_le_two_pow_cardFactors {n : ℕ} (hn : n ≠ 0) :
    #n.divisors ≤ 2 ^ Ω n := by
  rw [Nat.card_divisors hn, cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro p _
  exact Nat.succ_le_of_lt Nat.lt_two_pow_self
lemma card_pair_fiber_le (I : Finset ℕ) {j : ℕ} (hj : j ≠ 0) :
    #((I ×ˢ I).filter (fun q => q.1 * q.2 = j)) ≤ 2 ^ Ω j := by
  calc #((I ×ˢ I).filter (fun q => q.1 * q.2 = j))
      ≤ #(Nat.divisorsAntidiagonal j) := by
        apply Finset.card_le_card
        intro q hq
        rw [mem_filter] at hq
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨hq.2, hj⟩
    _ = #j.divisors := by rw [← Nat.map_div_right_divisors, Finset.card_map]
    _ ≤ 2 ^ Ω j := card_divisors_le_two_pow_cardFactors hj
lemma prod_one_sub_inv_primeFactors {K : ℕ} (hK : K ≠ 0) :
    ∏ p ∈ K.primeFactors, (1 - (p : ℝ)⁻¹) = (Nat.totient K : ℝ) / K := by
  have hprime : ∀ p ∈ K.primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have hppos : ∀ p ∈ K.primeFactors, (0 : ℝ) < (p : ℝ) := by
    intro p hp
    exact_mod_cast (hprime p hp).pos
  have hsubcast : ((∏ p ∈ K.primeFactors, (p - 1) : ℕ) : ℝ)
      = ∏ p ∈ K.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (hprime p hp).one_lt.le, Nat.cast_one]
  have hcast : (Nat.totient K : ℝ) * ∏ p ∈ K.primeFactors, (p : ℝ)
      = (K : ℝ) * ∏ p ∈ K.primeFactors, ((p : ℝ) - 1) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors K)
    simp only [Nat.cast_mul] at h
    rw [hsubcast] at h
    rw [Nat.cast_prod] at h
    exact h
  have hprodpos : (0 : ℝ) < ∏ p ∈ K.primeFactors, (p : ℝ) :=
    Finset.prod_pos hppos
  have hstep : ∏ p ∈ K.primeFactors, (1 - (p : ℝ)⁻¹)
      = (∏ p ∈ K.primeFactors, ((p : ℝ) - 1)) / ∏ p ∈ K.primeFactors, (p : ℝ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h0 : (p : ℝ) ≠ 0 := (hppos p hp).ne'
    field_simp
  have hK0 : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hK
  rw [hstep, div_eq_div_iff hprodpos.ne' hK0.ne']
  linarith [hcast]
lemma card_Icc_filter_mod (t : ℕ) {d r : ℕ} (hd : 0 < d) (hr : r < d) :
    |(#((Icc 1 t).filter (fun n => n % d = r)) : ℝ) - t / d| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  ·
    have hset : (Icc 1 t).filter (fun n => n % d = 0)
        = (Icc 1 (t / d)).image (· * d) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h3
        exact ⟨n / d, ⟨(Nat.one_le_div_iff hd).mpr (Nat.le_of_dvd (by omega) hdvd),
          Nat.div_le_div_right h2⟩, Nat.div_mul_cancel hdvd⟩
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, Nat.mul_mod_left q d⟩
        · have : 1 * 1 ≤ q * d := Nat.mul_le_mul hq1 hd
          omega
        · calc q * d ≤ t / d * d := Nat.mul_le_mul_right d hq2
            _ ≤ t := Nat.div_mul_le_self t d
    rw [hset, Finset.card_image_of_injective _
      (fun a b hab => Nat.eq_of_mul_eq_mul_right hd hab), Nat.card_Icc,
      Nat.add_sub_cancel]
    have key : (t : ℝ) = d * ((t / d : ℕ) : ℝ) + ((t % d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod t d).symm
    have hmod : ((t % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt t hd
    have hmod0 : (0 : ℝ) ≤ ((t % d : ℕ) : ℝ) := by positivity
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, div_le_iff₀ hdR]
      nlinarith
    · rw [sub_le_iff_le_add]
      have hcd : ((t / d : ℕ) : ℝ) ≤ (t : ℝ) / d := Nat.cast_div_le
      linarith
  · by_cases hrt : r ≤ t
    ·
      have hset : (Icc 1 t).filter (fun n => n % d = r)
          = (range ((t - r) / d + 1)).image (fun q => q * d + r) := by
        ext n
        simp only [mem_filter, mem_Icc, mem_image, mem_range]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨n / d, ?_, ?_⟩
          · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]
            have := Nat.div_add_mod' n d
            omega
          · have := Nat.div_add_mod' n d
            omega
        · rintro ⟨q, hq, rfl⟩
          rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd] at hq
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      rw [hset, Finset.card_image_of_injective _
        (fun a b hab => Nat.eq_of_mul_eq_mul_right hd (by omega : a * d = b * d)),
        Finset.card_range]
      have key : ((t - r : ℕ) : ℝ)
          = d * (((t - r) / d : ℕ) : ℝ) + (((t - r) % d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod (t - r) d).symm
      have hsub : ((t - r : ℕ) : ℝ) = (t : ℝ) - r := Nat.cast_sub hrt
      have hmod : (((t - r) % d : ℕ) : ℝ) < d := by
        exact_mod_cast Nat.mod_lt _ hd
      have hmod0 : (0 : ℝ) ≤ (((t - r) % d : ℕ) : ℝ) := by positivity
      have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hrd : (r : ℝ) < d := by exact_mod_cast hr
      rw [hsub] at key
      rw [abs_le]
      constructor
      · rw [neg_le_sub_iff_le_add, div_le_iff₀ hdR]
        push_cast
        nlinarith
      · rw [sub_le_iff_le_add]
        push_cast
        have hQ : (((t - r) / d : ℕ) : ℝ) ≤ (t : ℝ) / d := by
          rw [le_div_iff₀ hdR]
          nlinarith
        linarith
    ·
      have hset : (Icc 1 t).filter (fun n => n % d = r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn
        rw [mem_Icc] at hn
        intro hc
        have h1 : n % d ≤ n := Nat.mod_le n d
        omega
      rw [hset]
      simp only [Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity), div_le_one hdR]
      exact_mod_cast (by omega : t ≤ d)
lemma dvd_quad_iff_of_modEq (m : ℕ) {d r n : ℕ} (h : r ≡ n [MOD d]) :
    d ∣ r * (m * r + 1) ↔ d ∣ n * (m * n + 1) := by
  have h2 : r * (m * r + 1) ≡ n * (m * n + 1) [MOD d] :=
    h.mul ((h.mul_left m).add_right 1)
  constructor
  · intro hd
    exact Nat.modEq_zero_iff_dvd.mp (h2.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  · intro hd
    exact Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr hd))
def rootCount (m d : ℕ) : ℕ := #((range d).filter (fun r => d ∣ r * (m * r + 1)))
lemma rootCount_one (m : ℕ) : rootCount m 1 = 1 := by
  simp [rootCount, Finset.range_one]
lemma rootCount_prime {m p : ℕ} (hp : p.Prime) (hpm : ¬p ∣ m) : rootCount m p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpm
  have hsol : ∀ x : ZMod p, x * ((m : ZMod p) * x + 1) = 0 ↔
      x = 0 ∨ x = -(m : ZMod p)⁻¹ := by
    intro x
    rw [_root_.mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right
        have hmx : (m : ZMod p) * x = -1 := by linear_combination h
        calc x = (m : ZMod p)⁻¹ * ((m : ZMod p) * x) := by
              rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
          _ = -(m : ZMod p)⁻¹ := by rw [hmx]; ring
    · rintro (h | h)
      · exact Or.inl h
      · right
        rw [h, mul_neg, mul_inv_cancel₀ hm0]
        ring
  have hcard : rootCount m p
      = #(Finset.univ.filter (fun x : ZMod p => x * ((m : ZMod p) * x + 1) = 0)) := by
    unfold rootCount
    apply Finset.card_bij (fun (r : ℕ) _ => (Nat.cast r : ZMod p))
    · intro r hr
      rw [mem_filter, mem_range] at hr
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hz : ((r * (m * r + 1) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hr.2
      push_cast at hz
      exact hz
    · intro r₁ hr₁ r₂ hr₂ he
      rw [mem_filter, mem_range] at hr₁ hr₂
      have := congrArg ZMod.val he
      rwa [ZMod.val_cast_of_lt hr₁.1, ZMod.val_cast_of_lt hr₂.1] at this
    · intro x hx
      rw [mem_filter] at hx
      refine ⟨x.val, ?_, ?_⟩
      · rw [mem_filter, mem_range]
        refine ⟨ZMod.val_lt x, ?_⟩
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_val, ZMod.cast_id]
        exact hx.2
      · rw [ZMod.natCast_val, ZMod.cast_id]
  rw [hcard,
    show Finset.univ.filter (fun x : ZMod p => x * ((m : ZMod p) * x + 1) = 0)
      = {0, -(m : ZMod p)⁻¹} by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        exact hsol x]
  rw [Finset.card_insert_of_notMem, Finset.card_singleton]
  rw [mem_singleton]
  intro hc
  have h1 : (m : ZMod p)⁻¹ = 0 := neg_eq_zero.mp hc.symm
  exact hm0 (inv_eq_zero.mp h1)
lemma rootCount_mul (m : ℕ) {d₁ d₂ : ℕ} (h : Nat.Coprime d₁ d₂)
    (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    rootCount m (d₁ * d₂) = rootCount m d₁ * rootCount m d₂ := by
  unfold rootCount
  rw [← Finset.card_product]
  have hD : 0 < d₁ * d₂ := Nat.mul_pos h₁ h₂
  rw [show ((range d₁).filter (fun r => d₁ ∣ r * (m * r + 1))) ×ˢ
      ((range d₂).filter (fun r => d₂ ∣ r * (m * r + 1)))
      = ((range d₁) ×ˢ (range d₂)).filter
        (fun q => d₁ ∣ q.1 * (m * q.1 + 1) ∧ d₂ ∣ q.2 * (m * q.2 + 1)) by
    ext q
    simp only [mem_product, mem_filter, mem_range]
    tauto]
  apply Finset.card_bij (fun r _ => ((r % d₁ : ℕ), (r % d₂ : ℕ)))
  · intro r hr
    rw [mem_filter, mem_range] at hr
    rw [mem_filter, mem_product, mem_range, mem_range]
    refine ⟨⟨Nat.mod_lt r h₁, Nat.mod_lt r h₂⟩, ?_, ?_⟩
    · rw [dvd_quad_iff_of_modEq m (Nat.mod_modEq r d₁)]
      exact dvd_trans (Dvd.intro d₂ rfl) hr.2
    · rw [dvd_quad_iff_of_modEq m (Nat.mod_modEq r d₂)]
      exact dvd_trans (Dvd.intro_left d₁ rfl) hr.2
  · intro r₁ hr₁ r₂ hr₂ he
    rw [mem_filter, mem_range] at hr₁ hr₂
    have he1 : r₁ % d₁ = r₂ % d₁ := congrArg Prod.fst he
    have he2 : r₁ % d₂ = r₂ % d₂ := congrArg Prod.snd he
    have hmod : r₁ ≡ r₂ [MOD d₁ * d₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨he1, he2⟩
    calc r₁ = r₁ % (d₁ * d₂) := (Nat.mod_eq_of_lt hr₁.1).symm
      _ = r₂ % (d₁ * d₂) := hmod
      _ = r₂ := Nat.mod_eq_of_lt hr₂.1
  · intro q hq
    rw [mem_filter, mem_product, mem_range, mem_range] at hq
    obtain ⟨⟨hq1, hq2⟩, hd1, hd2⟩ := hq
    obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder h q.1 q.2
    refine ⟨x % (d₁ * d₂), ?_, ?_⟩
    · rw [mem_filter, mem_range]
      refine ⟨Nat.mod_lt x hD, ?_⟩
      have hxq1 : x % (d₁ * d₂) ≡ q.1 [MOD d₁] :=
        ((Nat.mod_modEq x (d₁ * d₂)).of_dvd (Dvd.intro d₂ rfl)).trans hx1
      have hxq2 : x % (d₁ * d₂) ≡ q.2 [MOD d₂] :=
        ((Nat.mod_modEq x (d₁ * d₂)).of_dvd (Dvd.intro_left d₁ rfl)).trans hx2
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd h
      · rw [dvd_quad_iff_of_modEq m hxq1.symm] at hd1
        exact hd1
      · rw [dvd_quad_iff_of_modEq m hxq2.symm] at hd2
        exact hd2
    · have hxq1 : x % (d₁ * d₂) ≡ q.1 [MOD d₁] :=
        ((Nat.mod_modEq x (d₁ * d₂)).of_dvd (Dvd.intro d₂ rfl)).trans hx1
      have hxq2 : x % (d₁ * d₂) ≡ q.2 [MOD d₂] :=
        ((Nat.mod_modEq x (d₁ * d₂)).of_dvd (Dvd.intro_left d₁ rfl)).trans hx2
      have e1 : x % (d₁ * d₂) % d₁ = q.1 := by
        have := hxq1
        unfold Nat.ModEq at this
        rwa [Nat.mod_eq_of_lt hq1] at this
      have e2 : x % (d₁ * d₂) % d₂ = q.2 := by
        have := hxq2
        unfold Nat.ModEq at this
        rwa [Nat.mod_eq_of_lt hq2] at this
      rw [e1, e2]
lemma rootCount_prod (m : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ ¬p ∣ m) :
    rootCount m (∏ p ∈ s, p) = 2 ^ #s := by
  induction s using Finset.cons_induction with
  | empty => simpa using rootCount_one m
  | cons a s ha ih =>
    have hap : a.Prime := (hs a (mem_cons_self a s)).1
    have hsp : ∀ p ∈ s, p.Prime ∧ ¬p ∣ m := fun p hp => hs p (mem_cons_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hap (hsp p hp).1).mpr (by rintro rfl; exact ha hp)
    have hprod_pos : 0 < ∏ p ∈ s, p :=
      Finset.prod_pos fun p hp => (hsp p hp).1.pos
    rw [prod_cons, rootCount_mul m hcop hap.pos hprod_pos,
      rootCount_prime hap (hs a (mem_cons_self a s)).2, ih hsp,
      Finset.card_cons, pow_succ]
    ring
def twinPrimeSet (m z : ℕ) : Finset ℕ :=
  (range (z + 1)).filter (fun p => p.Prime ∧ ¬p ∣ 2 * m)
def twinProdPrimes (m z : ℕ) : ℕ := ∏ p ∈ twinPrimeSet m z, p
lemma mem_twinPrimeSet {m z p : ℕ} :
    p ∈ twinPrimeSet m z ↔ p ≤ z ∧ p.Prime ∧ ¬p ∣ 2 * m := by
  rw [twinPrimeSet, mem_filter, mem_range, Nat.lt_succ_iff]
lemma twinPrimeSet_prime {m z p : ℕ} (hp : p ∈ twinPrimeSet m z) : p.Prime :=
  (mem_twinPrimeSet.mp hp).2.1
lemma twinProdPrimes_squarefree (m z : ℕ) : Squarefree (twinProdPrimes m z) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => ?_) fun p hp => (twinPrimeSet_prime hp).squarefree
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (twinPrimeSet_prime hp) (twinPrimeSet_prime hq)).mpr hpq
lemma mem_twinPrimeSet_of_dvd {m z p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ twinProdPrimes m z) : p ∈ twinPrimeSet m z := by
  rw [twinProdPrimes] at hdvd
  obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
  rwa [Nat.prime_dvd_prime_iff_eq hp (twinPrimeSet_prime hq) |>.mp hpq]
lemma three_le_of_mem_twinPrimeSet {m z p : ℕ} (hp : p ∈ twinPrimeSet m z) :
    3 ≤ p := by
  obtain ⟨-, hpp, hpm⟩ := mem_twinPrimeSet.mp hp
  rcases hpp.two_le.lt_or_eq with h | h
  · omega
  · exact absurd (h ▸ Dvd.intro m rfl) hpm
def twinSieve (m z t : ℕ) (hz : 1 ≤ z) : SelbergSieve where
  support := (Icc 1 t).image (fun n => n * (m * n + 1))
  prodPrimes := twinProdPrimes m z
  prodPrimes_squarefree := twinProdPrimes_squarefree m z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := t
  nu := ArithmeticFunction.prodPrimeFactors (fun p => 2 / (p : ℝ))
  nu_mult := by arith_mult
  nu_pos_of_prime := by
    intro p hp _
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  nu_lt_one_of_prime := by
    intro p hp hdvd
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton]
    have h3 : 3 ≤ p := three_le_of_mem_twinPrimeSet (mem_twinPrimeSet_of_dvd hp hdvd)
    rw [div_lt_one (by positivity)]
    exact_mod_cast h3
  level := ((z : ℕ) : ℝ) ^ 2
  one_le_level := by
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    nlinarith
variable {m z t : ℕ}
@[simp] lemma twinSieve_level (hz : 1 ≤ z) :
    (twinSieve m z t hz).level = ((z : ℕ) : ℝ) ^ 2 := rfl
@[simp] lemma twinSieve_totalMass (hz : 1 ≤ z) :
    (twinSieve m z t hz).totalMass = (t : ℝ) := rfl
lemma twinSieve_nu_apply_prime (hz : 1 ≤ z) {p : ℕ} (hp : p.Prime) :
    (twinSieve m z t hz).nu p = 2 / (p : ℝ) := by
  show (ArithmeticFunction.prodPrimeFactors (fun p => 2 / (p : ℝ))) p = 2 / (p : ℝ)
  rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
    Finset.prod_singleton]
lemma twinSieve_nu_eq (hz : 1 ≤ z) {d : ℕ} (hd : d ∣ twinProdPrimes m z) :
    (twinSieve m z t hz).nu d = (2 : ℝ) ^ (#d.primeFactors) / d := by
  have hsq : Squarefree d := (twinProdPrimes_squarefree m z).squarefree_of_dvd hd
  have h1 : ∏ p ∈ d.primeFactors, (twinSieve m z t hz).nu p = (twinSieve m z t hz).nu d :=
    prod_primeFactors_nu (s := (twinSieve m z t hz).toBoundingSieve) hd
  rw [← h1]
  have h2 : ∀ p ∈ d.primeFactors, (twinSieve m z t hz).nu p = 2 / (p : ℝ) := by
    intro p hp
    exact twinSieve_nu_apply_prime hz (Nat.prime_of_mem_primeFactors hp)
  rw [Finset.prod_congr rfl h2, Finset.prod_div_distrib, Finset.prod_const,
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
lemma quadMap_strictMono (m : ℕ) : StrictMono (fun n : ℕ => n * (m * n + 1)) := by
  intro a b hab
  simp only
  have h1 : m * a + 1 ≤ m * b + 1 := by
    have := Nat.mul_le_mul (le_refl m) hab.le
    omega
  calc a * (m * a + 1) < b * (m * a + 1) :=
        mul_lt_mul_of_pos_right hab (by omega)
    _ ≤ b * (m * b + 1) := Nat.mul_le_mul le_rfl h1
lemma twinSieve_multSum (hz : 1 ≤ z) (d : ℕ) :
    (twinSieve m z t hz).multSum d
      = ∑ n ∈ Icc 1 t, if d ∣ n * (m * n + 1) then (1 : ℝ) else 0 := by
  show (∑ k ∈ (Icc 1 t).image (fun n => n * (m * n + 1)),
      if d ∣ k then (1 : ℝ) else 0) = _
  rw [Finset.sum_image]
  intro a _ b _ hab
  exact (quadMap_strictMono m).injective hab
lemma twinSieve_siftedSum (hz : 1 ≤ z) :
    (twinSieve m z t hz).siftedSum
      = ∑ n ∈ Icc 1 t,
          if Nat.Coprime (twinProdPrimes m z) (n * (m * n + 1)) then (1 : ℝ) else 0 := by
  show (∑ k ∈ (Icc 1 t).image (fun n => n * (m * n + 1)),
      if Nat.Coprime (twinProdPrimes m z) k then (1 : ℝ) else 0) = _
  rw [Finset.sum_image]
  intro a _ b _ hab
  exact (quadMap_strictMono m).injective hab
lemma count_le_siftedSum_add (hm : 1 ≤ m) (hz : 1 ≤ z) :
    ((#((Icc 1 t).filter (fun q => q.Prime ∧ (m * q + 1).Prime))) : ℝ)
      ≤ (twinSieve m z t hz).siftedSum + z := by
  classical
  set T := (Icc 1 t).filter (fun q => q.Prime ∧ (m * q + 1).Prime) with hT
  set T' := T.filter (fun q => z < q) with hT'
  have hsplit : T ⊆ T' ∪ Icc 1 z := by
    intro q hq
    rcases le_or_gt q z with h | h
    · refine mem_union_right _ (mem_Icc.mpr ⟨?_, h⟩)
      have := (mem_filter.mp hq).2.1.two_le
      omega
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, h⟩)
  have hcard : #T ≤ #T' + z := by
    calc #T ≤ #(T' ∪ Icc 1 z) := Finset.card_le_card hsplit
      _ ≤ #T' + #(Icc 1 z) := Finset.card_union_le _ _
      _ = #T' + z := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hsurvive : (#T' : ℝ) ≤ (twinSieve m z t hz).siftedSum := by
    rw [twinSieve_siftedSum hz]
    have hsub : ∀ n ∈ T', (if Nat.Coprime (twinProdPrimes m z) (n * (m * n + 1))
        then (1 : ℝ) else 0) = 1 := by
      intro q hq
      rw [mem_filter, hT, mem_filter] at hq
      obtain ⟨⟨hqIcc, hqp, hmqp⟩, hqz⟩ := hq
      rw [if_pos]
      apply Nat.coprime_of_dvd
      intro k hk hkP hkq
      have hkset := mem_twinPrimeSet_of_dvd hk hkP
      have hkz : k ≤ z := (mem_twinPrimeSet.mp hkset).1
      rcases (Nat.Prime.dvd_mul hk).mp hkq with h | h
      · have : k = q := (Nat.prime_dvd_prime_iff_eq hk hqp).mp h
        omega
      · have : k = m * q + 1 := (Nat.prime_dvd_prime_iff_eq hk hmqp).mp h
        have hq1 : 1 ≤ q := (mem_Icc.mp hqIcc).1
        nlinarith
    calc (#T' : ℝ) = ∑ n ∈ T', (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ n ∈ T', if Nat.Coprime (twinProdPrimes m z) (n * (m * n + 1))
            then (1 : ℝ) else 0 := (Finset.sum_congr rfl hsub).symm
      _ ≤ ∑ n ∈ Icc 1 t, if Nat.Coprime (twinProdPrimes m z) (n * (m * n + 1))
            then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq
            exact (mem_filter.mp ((mem_filter.mp hq).1)).1
          · intro q _ _
            positivity
  have hcast : (#T : ℝ) ≤ (#T' : ℝ) + z := by exact_mod_cast hcard
  linarith
lemma rootCount_of_dvd_twinProdPrimes {d : ℕ} (hd : d ∣ twinProdPrimes m z) :
    rootCount m d = 2 ^ (#d.primeFactors) := by
  have hsq : Squarefree d := (twinProdPrimes_squarefree m z).squarefree_of_dvd hd
  have hrepr : d = ∏ p ∈ d.primeFactors, p :=
    (Nat.prod_primeFactors_of_squarefree hsq).symm
  conv_lhs => rw [hrepr]
  apply rootCount_prod
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpP : p ∣ twinProdPrimes m z := (Nat.dvd_of_mem_primeFactors hp).trans hd
  have hset := mem_twinPrimeSet.mp (mem_twinPrimeSet_of_dvd hpp hpP)
  exact ⟨hpp, fun hc => hset.2.2 (hc.trans (dvd_mul_left m 2))⟩
lemma two_pow_card_primeFactors_le {d : ℕ} (hsq : Squarefree d) :
    2 ^ (#d.primeFactors) ≤ d := by
  calc 2 ^ (#d.primeFactors) = ∏ _p ∈ d.primeFactors, 2 := by
        rw [Finset.prod_const]
    _ ≤ ∏ p ∈ d.primeFactors, p :=
        Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ = d := Nat.prod_primeFactors_of_squarefree hsq
lemma three_pow_card_primeFactors_le {d : ℕ} (hsq : Squarefree d) :
    3 ^ (#d.primeFactors) ≤ d ^ 2 := by
  calc 3 ^ (#d.primeFactors) = ∏ _p ∈ d.primeFactors, 3 := by
        rw [Finset.prod_const]
    _ ≤ ∏ p ∈ d.primeFactors, p ^ 2 := by
        apply Finset.prod_le_prod'
        intro p hp
        have := (Nat.prime_of_mem_primeFactors hp).two_le
        nlinarith
    _ = (∏ p ∈ d.primeFactors, p) ^ 2 := by rw [Finset.prod_pow]
    _ = d ^ 2 := by rw [Nat.prod_primeFactors_of_squarefree hsq]
lemma twinSieve_abs_rem_le (hz : 1 ≤ z) {d : ℕ} (hd : d ∣ twinProdPrimes m z) :
    |(twinSieve m z t hz).rem d| ≤ (d : ℝ) := by
  classical
  have hsq : Squarefree d := (twinProdPrimes_squarefree m z).squarefree_of_dvd hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hfib : ∀ n : ℕ, n ∈ Icc 1 t → n % d ∈ range d :=
    fun n _ => mem_range.mpr (Nat.mod_lt n hd0)
  have hmult : (twinSieve m z t hz).multSum d
      = ∑ r ∈ (range d).filter (fun r => d ∣ r * (m * r + 1)),
          (#((Icc 1 t).filter (fun n => n % d = r)) : ℝ) := by
    rw [twinSieve_multSum hz,
      ← Finset.sum_fiberwise_of_maps_to hfib
        (fun n => if d ∣ n * (m * n + 1) then (1 : ℝ) else 0)]
    rw [Finset.sum_filter]
    refine sum_congr rfl fun r _ => ?_
    have hinner : ∀ n ∈ (Icc 1 t).filter (fun n => n % d = r),
        (if d ∣ n * (m * n + 1) then (1 : ℝ) else 0)
          = (if d ∣ r * (m * r + 1) then (1 : ℝ) else 0) := by
      intro n hn
      have hr : n % d = r := (mem_filter.mp hn).2
      have hcong : r ≡ n [MOD d] := hr ▸ Nat.mod_modEq n d
      exact if_congr (dvd_quad_iff_of_modEq m hcong).symm rfl rfl
    rw [Finset.sum_congr rfl hinner]
    split_ifs with h
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    · rw [Finset.sum_const, smul_zero]
  have hnut : (twinSieve m z t hz).nu d * (twinSieve m z t hz).totalMass
      = ∑ _r ∈ (range d).filter (fun r => d ∣ r * (m * r + 1)), ((t : ℝ) / d) := by
    rw [Finset.sum_const, twinSieve_totalMass, twinSieve_nu_eq hz hd]
    have hcard : #((range d).filter (fun r => d ∣ r * (m * r + 1)))
        = 2 ^ (#d.primeFactors) := rootCount_of_dvd_twinProdPrimes hd
    rw [hcard, nsmul_eq_mul]
    push_cast
    have hdR : ((d : ℝ)) ≠ 0 := by positivity
    field_simp
  have hrem : (twinSieve m z t hz).rem d
      = ∑ r ∈ (range d).filter (fun r => d ∣ r * (m * r + 1)),
          ((#((Icc 1 t).filter (fun n => n % d = r)) : ℝ) - (t : ℝ) / d) := by
    rw [rem, hmult, hnut, Finset.sum_sub_distrib]
  rw [hrem]
  calc |∑ r ∈ (range d).filter (fun r => d ∣ r * (m * r + 1)),
        ((#((Icc 1 t).filter (fun n => n % d = r)) : ℝ) - (t : ℝ) / d)|
      ≤ ∑ r ∈ (range d).filter (fun r => d ∣ r * (m * r + 1)),
          |(#((Icc 1 t).filter (fun n => n % d = r)) : ℝ) - (t : ℝ) / d| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ (range d).filter (fun r => d ∣ r * (m * r + 1)), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        have hrd : r < d := mem_range.mp (mem_filter.mp hr).1
        exact card_Icc_filter_mod t hd0 hrd
    _ ≤ (d : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        show ((rootCount m d : ℕ) : ℝ) ≤ (d : ℝ)
        rw [rootCount_of_dvd_twinProdPrimes hd]
        exact_mod_cast two_pow_card_primeFactors_le hsq
lemma twinSieve_errSum_le (hz : 1 ≤ z) :
    (∑ d ∈ divisors (twinSieve m z t hz).prodPrimes,
      if (d : ℝ) ≤ (twinSieve m z t hz).level then
        (3 : ℝ) ^ ω d * |(twinSieve m z t hz).rem d| else 0)
      ≤ ((z : ℕ) : ℝ) ^ 8 := by
  classical
  rw [show (twinSieve m z t hz).prodPrimes = twinProdPrimes m z from rfl]
  simp only [twinSieve_level]
  have hzR : (0 : ℝ) ≤ (z : ℝ) := by positivity
  calc (∑ d ∈ divisors (twinProdPrimes m z),
      if (d : ℝ) ≤ ((z : ℕ) : ℝ) ^ 2 then
        (3 : ℝ) ^ (ω d) * |(twinSieve m z t hz).rem d| else 0)
      ≤ ∑ d ∈ divisors (twinProdPrimes m z),
          (if (d : ℝ) ≤ ((z : ℕ) : ℝ) ^ 2 then ((z : ℝ) ^ 2) ^ 3 else 0) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hd
        have hsq : Squarefree d := (twinProdPrimes_squarefree m z).squarefree_of_dvd hdvd
        split_ifs with h
        · have h3 : (3 : ℝ) ^ (ω d) ≤ (d : ℝ) ^ 2 := by
            rw [cardDistinctFactors_eq_card_primeFactors]
            exact_mod_cast three_pow_card_primeFactors_le hsq
          have hrem : |(twinSieve m z t hz).rem d| ≤ (d : ℝ) :=
            twinSieve_abs_rem_le hz hdvd
          have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
          calc (3 : ℝ) ^ (ω d) * |(twinSieve m z t hz).rem d|
              ≤ (d : ℝ) ^ 2 * (d : ℝ) := by
                apply mul_le_mul h3 hrem (abs_nonneg _) (by positivity)
            _ = (d : ℝ) ^ 3 := by ring
            _ ≤ ((z : ℝ) ^ 2) ^ 3 := by
                apply pow_le_pow_left₀ hd0 h
        · exact le_refl 0
    _ = (#((divisors (twinProdPrimes m z)).filter
          (fun d : ℕ => (d : ℝ) ≤ ((z : ℕ) : ℝ) ^ 2)) : ℝ) * ((z : ℝ) ^ 2) ^ 3 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((z : ℝ) ^ 2) * ((z : ℝ) ^ 2) ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsub : (divisors (twinProdPrimes m z)).filter
            (fun d : ℕ => (d : ℝ) ≤ ((z : ℕ) : ℝ) ^ 2) ⊆ Icc 1 (z ^ 2) := by
          intro d hd
          rw [mem_filter, Nat.mem_divisors] at hd
          rw [mem_Icc]
          constructor
          · exact Nat.pos_of_ne_zero fun hc =>
              hd.1.2 (by simpa [hc] using hd.1.1)
          · exact_mod_cast hd.2
        calc (#((divisors (twinProdPrimes m z)).filter
              (fun d : ℕ => (d : ℝ) ≤ ((z : ℕ) : ℝ) ^ 2)) : ℝ)
            ≤ (#(Icc 1 (z ^ 2)) : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ = ((z : ℝ)) ^ 2 := by
              rw [Nat.card_Icc, Nat.add_sub_cancel]
              push_cast
              ring
    _ = ((z : ℕ) : ℝ) ^ 8 := by ring
def radd (j : ℕ) : ℕ := ∏ p ∈ j.primeFactors, p
lemma radd_dvd_self (j : ℕ) : radd j ∣ j := Nat.prod_primeFactors_dvd j
lemma primeFactors_radd (j : ℕ) : (radd j).primeFactors = j.primeFactors :=
  Nat.primeFactors_prod_primeFactors j
def nuC (j : ℕ) : ℝ := 2 ^ (Ω j) / j
lemma nuC_nonneg (j : ℕ) : 0 ≤ nuC j := by
  unfold nuC
  positivity
lemma nuC_one : nuC 1 = 1 := by simp [nuC]
lemma nuC_mul (a b : ℕ) : nuC (a * b) = nuC a * nuC b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [nuC]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [nuC]
  unfold nuC
  rw [cardFactors_mul ha hb, pow_add, Nat.cast_mul]
  ring
lemma nuC_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    nuC (p ^ k) = (2 / (p : ℝ)) ^ k := by
  unfold nuC
  rw [cardFactors_apply_prime_pow hp, Nat.cast_pow, div_pow]
def coprimeSet (m w : ℕ) : Finset ℕ :=
  (Icc 1 w).filter (fun i => Nat.Coprime i (2 * m))
lemma mem_coprimeSet {m w i : ℕ} :
    i ∈ coprimeSet m w ↔ (1 ≤ i ∧ i ≤ w) ∧ Nat.Coprime i (2 * m) := by
  rw [coprimeSet, mem_filter, mem_Icc]
lemma primeFactors_subset_twinPrimeSet {w j : ℕ} (hw : w ≤ z)
    (hj : j ∈ coprimeSet m w) : j.primeFactors ⊆ twinPrimeSet m z := by
  intro p hp
  obtain ⟨⟨hj1, hjw⟩, hcop⟩ := mem_coprimeSet.mp hj
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpj := Nat.dvd_of_mem_primeFactors hp
  rw [mem_twinPrimeSet]
  refine ⟨le_trans (le_trans (Nat.le_of_dvd (by omega) hpj) hjw) hw, hpp, ?_⟩
  intro hdvd
  have hgcd : p ∣ Nat.gcd j (2 * m) := Nat.dvd_gcd hpj hdvd
  rw [Nat.Coprime] at hcop
  rw [hcop] at hgcd
  exact hpp.ne_one (Nat.dvd_one.mp hgcd)
lemma fiber_sum_le_selbergTerms (hz : 1 ≤ z) {l : ℕ} (hl : l ∣ twinProdPrimes m z) :
    ∑ j ∈ (coprimeSet m z).filter (fun j => radd j = l), nuC j
      ≤ (twinSieve m z t hz).selbergTerms l := by
  have hlp : ∀ p ∈ l.primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have hl3 : ∀ p ∈ l.primeFactors, 3 ≤ p := fun p hp =>
    three_le_of_mem_twinPrimeSet (mem_twinPrimeSet_of_dvd (hlp p hp)
      ((Nat.dvd_of_mem_primeFactors hp).trans hl))
  have h1 : ∑ j ∈ (coprimeSet m z).filter (fun j => radd j = l), nuC j
      ≤ ∏ p ∈ l.primeFactors, ∑ k ∈ Icc 1 z, nuC (p ^ k) := by
    apply sum_le_prod_sum_pow _ _ _ nuC_nonneg nuC_one nuC_mul
    · intro j hj
      have := (mem_coprimeSet.mp (mem_filter.mp hj).1).1.1
      omega
    · intro j hj
      obtain ⟨-, hrad⟩ := mem_filter.mp hj
      rw [← hrad, primeFactors_radd]
    · intro j hj p hp
      obtain ⟨hjJ, hrad⟩ := mem_filter.mp hj
      obtain ⟨⟨hj1, hjz⟩, -⟩ := mem_coprimeSet.mp hjJ
      rw [← hrad, primeFactors_radd] at hp
      rw [mem_Icc]
      constructor
      · exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
          (by omega) (Nat.dvd_of_mem_primeFactors hp)
      · have := Nat.factorization_lt p (show j ≠ 0 by omega)
        omega
  have h2 : ∏ p ∈ l.primeFactors, ∑ k ∈ Icc 1 z, nuC (p ^ k)
      ≤ ∏ p ∈ l.primeFactors, (2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹ := by
    apply Finset.prod_le_prod
    · intro p _
      exact Finset.sum_nonneg fun k _ => nuC_nonneg _
    · intro p hp
      have h3p := hl3 p hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by
        have : 0 < p := by omega
        exact_mod_cast this
      have hx0 : (0 : ℝ) ≤ 2 / p := by positivity
      have hx1 : (2 : ℝ) / p < 1 := by
        rw [div_lt_one hp0]
        exact_mod_cast (by omega : 2 < p)
      calc ∑ k ∈ Icc 1 z, nuC (p ^ k) = ∑ k ∈ Icc 1 z, (2 / (p : ℝ)) ^ k :=
            sum_congr rfl fun k _ => nuC_prime_pow (hlp p hp) k
        _ ≤ (2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹ := geom_sum_Icc_le hx0 hx1 z
  have h3 : (twinSieve m z t hz).selbergTerms l
      = ∏ p ∈ l.primeFactors, (2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹ := by
    rw [selbergTerms_apply,
      ← prod_primeFactors_nu (s := (twinSieve m z t hz).toBoundingSieve) hl,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [twinSieve_nu_apply_prime hz (hlp p hp)]
  rw [h3]
  exact le_trans h1 h2
lemma sum_nuC_le_selbergBoundingSum (hz : 1 ≤ z) :
    ∑ j ∈ coprimeSet m z, nuC j ≤ selbergBoundingSum (twinSieve m z t hz) := by
  have hP0 : twinProdPrimes m z ≠ 0 := (twinProdPrimes_squarefree m z).ne_zero
  have hmaps : ∀ j ∈ coprimeSet m z, radd j ∈ divisors (twinProdPrimes m z) := by
    intro j hj
    rw [Nat.mem_divisors]
    exact ⟨Finset.prod_dvd_prod_of_subset _ _ _
      (primeFactors_subset_twinPrimeSet le_rfl hj), hP0⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps nuC]
  apply Finset.sum_le_sum
  intro l hl
  obtain ⟨hldvd, -⟩ := Nat.mem_divisors.mp hl
  by_cases hcond : ((l : ℕ) : ℝ) ^ 2 ≤ (twinSieve m z t hz).level
  · rw [if_pos hcond]
    exact fiber_sum_le_selbergTerms hz hldvd
  · rw [if_neg hcond]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j hj
    exfalso
    apply hcond
    obtain ⟨hjJ, hrad⟩ := mem_filter.mp hj
    obtain ⟨⟨hj1, hjz⟩, -⟩ := mem_coprimeSet.mp hjJ
    have hlz : l ≤ z := by
      have h1 : radd j ≤ j := Nat.le_of_dvd (by omega) (radd_dvd_self j)
      omega
    rw [twinSieve_level]
    have : ((l : ℕ) : ℝ) ≤ ((z : ℕ) : ℝ) := by exact_mod_cast hlz
    have hl0 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := by positivity
    exact pow_le_pow_left₀ hl0 this 2
lemma sq_sum_inv_le_sum_nuC (m z : ℕ) :
    (∑ i ∈ coprimeSet m z.sqrt, (i : ℝ)⁻¹) ^ 2 ≤ ∑ j ∈ coprimeSet m z, nuC j := by
  classical
  set w := z.sqrt with hw
  set I := coprimeSet m w with hI
  have hmaps : ∀ q ∈ I ×ˢ I, q.1 * q.2 ∈ coprimeSet m z := by
    intro q hq
    rw [mem_product] at hq
    obtain ⟨h1, h2⟩ := hq
    obtain ⟨⟨h11, h12⟩, h1c⟩ := mem_coprimeSet.mp h1
    obtain ⟨⟨h21, h22⟩, h2c⟩ := mem_coprimeSet.mp h2
    rw [mem_coprimeSet]
    refine ⟨⟨?_, ?_⟩, Nat.Coprime.mul_left h1c h2c⟩
    · have := Nat.mul_le_mul h11 h21
      omega
    · calc q.1 * q.2 ≤ w * w := Nat.mul_le_mul h12 h22
        _ ≤ z := Nat.sqrt_le z
  have hexp : (∑ i ∈ I, (i : ℝ)⁻¹) ^ 2
      = ∑ q ∈ I ×ˢ I, ((q.1 * q.2 : ℕ) : ℝ)⁻¹ := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine sum_congr rfl fun q _ => ?_
    rw [Nat.cast_mul, mul_inv]
  rw [hexp, ← Finset.sum_fiberwise_of_maps_to hmaps
    (fun q : ℕ × ℕ => ((q.1 * q.2 : ℕ) : ℝ)⁻¹)]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨⟨hj1, hjz⟩, -⟩ := mem_coprimeSet.mp hj
  have hj0 : j ≠ 0 := by omega
  calc ∑ q ∈ (I ×ˢ I).filter (fun q => q.1 * q.2 = j), ((q.1 * q.2 : ℕ) : ℝ)⁻¹
      = ∑ _q ∈ (I ×ˢ I).filter (fun q => q.1 * q.2 = j), ((j : ℕ) : ℝ)⁻¹ := by
        refine sum_congr rfl fun q hq => ?_
        rw [(mem_filter.mp hq).2]
    _ = (#((I ×ˢ I).filter (fun q => q.1 * q.2 = j)) : ℝ) * ((j : ℕ) : ℝ)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (Ω j) * ((j : ℕ) : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_pair_fiber_le I hj0
    _ = nuC j := by rw [nuC, div_eq_mul_inv]
def smoothPart (m n : ℕ) : ℕ := ∏ p ∈ (2 * m).primeFactors, p ^ n.factorization p
lemma factorization_prod_pow_apply (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ Q, p ^ e p).factorization q = if q ∈ Q then e q else 0 := by
  classical
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hQ p hp).ne_zero),
    Finset.sum_apply']
  have hstep : ∀ p ∈ Q, ((p ^ e p).factorization) q = if p = q then e p else 0 := by
    intro p hp
    rw [(hQ p hp).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq' Q q e]
lemma smoothPart_ne_zero (m n : ℕ) : smoothPart m n ≠ 0 := by
  rw [smoothPart]
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
lemma smoothPart_dvd (m : ℕ) {n : ℕ} (hn : n ≠ 0) : smoothPart m n ∣ n := by
  have hQ : ∀ p ∈ (2 * m).primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  rw [← Nat.factorization_le_iff_dvd (smoothPart_ne_zero m n) hn, Finsupp.le_def]
  intro q
  rw [smoothPart, factorization_prod_pow_apply _ hQ]
  split_ifs
  · exact le_refl _
  · exact Nat.zero_le _
lemma smoothPart_primeFactors_subset (m n : ℕ) :
    (smoothPart m n).primeFactors ⊆ (2 * m).primeFactors := by
  intro q hq
  have h0 : (smoothPart m n).factorization q ≠ 0 := by
    rw [← Nat.support_factorization] at hq
    exact Finsupp.mem_support_iff.mp hq
  rw [smoothPart, factorization_prod_pow_apply _
    (fun p hp => Nat.prime_of_mem_primeFactors hp)] at h0
  by_contra hc
  rw [if_neg hc] at h0
  exact h0 rfl
lemma coprime_div_smoothPart (hm : 1 ≤ m) {n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime (n / smoothPart m n) (2 * m) := by
  have hQ : ∀ p ∈ (2 * m).primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have hdvd := smoothPart_dvd m hn
  have hb0 : n / smoothPart m n ≠ 0 := by
    have h1 : smoothPart m n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    have h2 := Nat.div_pos h1 (Nat.pos_of_ne_zero (smoothPart_ne_zero m n))
    omega
  apply Nat.coprime_of_dvd
  intro k hk hkdvd hk2m
  have hkQ : k ∈ (2 * m).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hk, hk2m, by omega⟩
  have hfact : (n / smoothPart m n).factorization k = 0 := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, smoothPart,
      factorization_prod_pow_apply _ hQ, if_pos hkQ]
    omega
  have := hk.factorization_pos_of_dvd hb0 hkdvd
  omega
lemma coprime_harmonic_ge (hm : 1 ≤ m) {w : ℕ} (hw : 1 ≤ w) :
    (Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ) * Real.log w
      ≤ ∑ i ∈ coprimeSet m w, (i : ℝ)⁻¹ := by
  classical
  set Q := (2 * m).primeFactors with hQdef
  have h2m0 : 2 * m ≠ 0 := by omega
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set A := (Icc 1 w).filter (fun a => a.primeFactors ⊆ Q) with hA
  set L := ∑ i ∈ coprimeSet m w, (i : ℝ)⁻¹ with hL
  have hLnonneg : 0 ≤ L := Finset.sum_nonneg fun i _ => by positivity
  have hkey : ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹ ≤ (∑ a ∈ A, (a : ℝ)⁻¹) * L := by
    have hφmem : ∀ n ∈ Icc 1 w,
        (smoothPart m n, n / smoothPart m n) ∈ A ×ˢ coprimeSet m w := by
      intro n hn
      obtain ⟨hn1, hnw⟩ := mem_Icc.mp hn
      have hn0 : n ≠ 0 := by omega
      have hdvd := smoothPart_dvd m hn0
      rw [mem_product]
      constructor
      · rw [hA, mem_filter, mem_Icc]
        refine ⟨⟨Nat.pos_of_ne_zero (smoothPart_ne_zero m n),
          le_trans (Nat.le_of_dvd (by omega) hdvd) hnw⟩,
          smoothPart_primeFactors_subset m n⟩
      · rw [mem_coprimeSet]
        have hbdvd : n / smoothPart m n ∣ n := Nat.div_dvd_of_dvd hdvd
        have hb0 : n / smoothPart m n ≠ 0 := by
          have h1 : smoothPart m n ≤ n := Nat.le_of_dvd (by omega) hdvd
          have h2 := Nat.div_pos h1 (Nat.pos_of_ne_zero (smoothPart_ne_zero m n))
          omega
        exact ⟨⟨Nat.pos_of_ne_zero hb0,
          le_trans (Nat.le_of_dvd (by omega) hbdvd) hnw⟩,
          coprime_div_smoothPart hm hn0⟩
    have hinj : ∀ n₁ ∈ Icc 1 w, ∀ n₂ ∈ Icc 1 w,
        (smoothPart m n₁, n₁ / smoothPart m n₁)
          = (smoothPart m n₂, n₂ / smoothPart m n₂) → n₁ = n₂ := by
      intro n₁ h₁ n₂ h₂ he
      have hn₁ : n₁ ≠ 0 := by have := (mem_Icc.mp h₁).1; omega
      have hn₂ : n₂ ≠ 0 := by have := (mem_Icc.mp h₂).1; omega
      have e1 : smoothPart m n₁ = smoothPart m n₂ := congrArg Prod.fst he
      have e2 : n₁ / smoothPart m n₁ = n₂ / smoothPart m n₂ := congrArg Prod.snd he
      calc n₁ = smoothPart m n₁ * (n₁ / smoothPart m n₁) :=
            (Nat.mul_div_cancel' (smoothPart_dvd m hn₁)).symm
        _ = smoothPart m n₂ * (n₂ / smoothPart m n₂) := by rw [e2, e1]
        _ = n₂ := Nat.mul_div_cancel' (smoothPart_dvd m hn₂)
    calc ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹
        = ∑ n ∈ Icc 1 w, ((smoothPart m n : ℕ) : ℝ)⁻¹
            * ((n / smoothPart m n : ℕ) : ℝ)⁻¹ := by
          refine sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
          rw [← mul_inv, ← Nat.cast_mul,
            Nat.mul_div_cancel' (smoothPart_dvd m hn0)]
      _ = ∑ q ∈ (Icc 1 w).image (fun n => (smoothPart m n, n / smoothPart m n)),
            ((q.1 : ℕ) : ℝ)⁻¹ * ((q.2 : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ q ∈ A ×ˢ coprimeSet m w, ((q.1 : ℕ) : ℝ)⁻¹ * ((q.2 : ℕ) : ℝ)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · rw [Finset.image_subset_iff]
            exact hφmem
          · intro q _ _
            positivity
      _ = (∑ a ∈ A, (a : ℝ)⁻¹) * L := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_product' _ _ (fun i j : ℕ => ((i : ℕ) : ℝ)⁻¹ * ((j : ℕ) : ℝ)⁻¹)
  have hAle : ∑ a ∈ A, (a : ℝ)⁻¹ ≤ ∏ p ∈ Q, (1 - (p : ℝ)⁻¹)⁻¹ := by
    refine le_trans (sum_le_prod_sum_pow Q (range (w + 1))
      (fun n : ℕ => (n : ℝ)⁻¹) (fun n => by positivity) (by simp)
      (fun a b => by push_cast; rw [mul_inv]) A ?_ ?_ ?_) ?_
    · intro a ha
      have := (mem_Icc.mp (mem_filter.mp ha).1).1
      omega
    · intro a ha
      exact (mem_filter.mp ha).2
    · intro a ha p _
      have ha0 : a ≠ 0 := by
        have := (mem_Icc.mp (mem_filter.mp ha).1).1
        omega
      have haw := (mem_Icc.mp (mem_filter.mp ha).1).2
      rw [mem_range]
      have := Nat.factorization_lt p ha0
      omega
    · apply Finset.prod_le_prod
      · intro p _
        exact Finset.sum_nonneg fun k _ => by positivity
      · intro p hp
        have hp2 : 2 ≤ p := (hQp p hp).two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by
          have : 0 < p := by omega
          exact_mod_cast this
        have hx1 : ((p : ℝ))⁻¹ < 1 := by
          rw [inv_lt_one₀ hp0]
          exact_mod_cast (by omega : 1 < p)
        calc ∑ k ∈ range (w + 1), (((p ^ k : ℕ) : ℝ))⁻¹
            = ∑ k ∈ range (w + 1), ((p : ℝ)⁻¹) ^ k := by
              refine sum_congr rfl fun k _ => ?_
              rw [Nat.cast_pow, inv_pow]
          _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ := geom_sum_range_le (by positivity) hx1 _
  have hprod : ∏ p ∈ Q, (1 - (p : ℝ)⁻¹)⁻¹
      = ((Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ))⁻¹ := by
    rw [Finset.prod_inv_distrib, prod_one_sub_inv_primeFactors h2m0]
  have hHw : Real.log w ≤ ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹ := by
    have h1 : ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹ = ((harmonic w : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    rw [h1]
    have h2 := log_le_harmonic_floor (w : ℝ) (by positivity)
    rwa [Nat.floor_natCast] at h2
  have hφpos : (0 : ℝ) < (Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ) := by
    have h1 : 0 < Nat.totient (2 * m) := Nat.totient_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
    have h3 : (0 : ℝ) < (Nat.totient (2 * m) : ℝ) := by exact_mod_cast h1
    positivity
  have hHL : ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹
      ≤ ((Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ))⁻¹ * L := by
    calc ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹ ≤ (∑ a ∈ A, (a : ℝ)⁻¹) * L := hkey
      _ ≤ ((Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ))⁻¹ * L :=
          mul_le_mul_of_nonneg_right (hAle.trans_eq hprod) hLnonneg
  calc (Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ) * Real.log w
      ≤ (Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ)
          * (((Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ))⁻¹ * L) :=
        mul_le_mul_of_nonneg_left (le_trans hHw hHL) hφpos.le
    _ = L := by
        rw [← mul_assoc, mul_inv_cancel₀ hφpos.ne', one_mul]
lemma selbergBoundingSum_ge (hm : 1 ≤ m) (hz : 1 ≤ z) :
    ((Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ) * Real.log (z.sqrt : ℝ)) ^ 2
      ≤ selbergBoundingSum (twinSieve m z t hz) := by
  have hw1 : 1 ≤ z.sqrt := Nat.le_sqrt.mpr (by omega)
  have hβ := coprime_harmonic_ge hm (w := z.sqrt) hw1
  have hφ0 : (0 : ℝ) ≤ (Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ) := by positivity
  have hlog0 : (0 : ℝ) ≤ Real.log (z.sqrt : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hw1)
  calc ((Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ) * Real.log (z.sqrt : ℝ)) ^ 2
      ≤ (∑ i ∈ coprimeSet m z.sqrt, (i : ℝ)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hφ0 hlog0) hβ 2
    _ ≤ ∑ j ∈ coprimeSet m z, nuC j := sq_sum_inv_le_sum_nuC m z
    _ ≤ selbergBoundingSum (twinSieve m z t hz) := sum_nuC_le_selbergBoundingSum hz
lemma totient_le_totient_two_mul (m : ℕ) (hm : 1 ≤ m) :
    Nat.totient m ≤ Nat.totient (2 * m) := by
  apply Nat.le_of_dvd
  · exact Nat.totient_pos.mpr (by omega)
  · exact Nat.totient_dvd_of_dvd (dvd_mul_left m 2)
lemma log_le_mul_log_succ_of_lt_pow {a b k : ℕ} (ha : 0 < a) (h : a < (b + 1) ^ k) :
    Real.log a ≤ (k : ℕ) * Real.log ((b : ℝ) + 1) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have h1 : Real.log a ≤ Real.log (((b + 1) ^ k : ℕ) : ℝ) :=
    Real.log_le_log ha0 (by exact_mod_cast h.le)
  have h2 : (((b + 1) ^ k : ℕ) : ℝ) = ((b : ℝ) + 1) ^ k := by push_cast; ring
  rw [h2, Real.log_pow] at h1
  exact h1
lemma log_succ_le_two_log {w : ℕ} (hw : 2 ≤ w) :
    Real.log ((w : ℝ) + 1) ≤ 2 * Real.log w := by
  have hwR : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have h1 : ((w : ℝ) + 1) ≤ (w : ℝ) ^ 2 := by nlinarith
  have h2 : Real.log ((w : ℝ) + 1) ≤ Real.log ((w : ℝ) ^ 2) :=
    Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  calc Real.log ((w : ℝ) + 1) ≤ ((2 : ℕ) : ℝ) * Real.log w := h2
    _ = 2 * Real.log w := by norm_num
lemma log_succ_le_self (b : ℕ) : Real.log ((b : ℝ) + 1) ≤ (b : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (b : ℝ) + 1 by positivity)
  linarith
set_option maxHeartbeats 1600000 in
theorem twin_type_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ t₀ : ℕ, ∀ m t : ℕ, 1 ≤ m → t₀ ≤ t →
      ((#((Finset.Icc 1 t).filter (fun q => q.Prime ∧ (m * q + 1).Prime))) : ℝ)
        ≤ C₀ * ((m : ℝ) / (Nat.totient m)) ^ 2 * t / (Real.log t) ^ 2 := by
  refine ⟨16416, by norm_num, 2 ^ 64, ?_⟩
  intro m t hm ht
  set t1 := t.sqrt with ht1
  set t2 := t1.sqrt with ht2
  set t3 := t2.sqrt with ht3
  set z := t3.sqrt with hzdef
  set w := z.sqrt with hwdef
  have b1 : t < (t1 + 1) ^ 2 := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' t
  have b2 : t1 < (t2 + 1) ^ 2 := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' t1
  have b3 : t2 < (t3 + 1) ^ 2 := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' t2
  have b4 : t3 < (z + 1) ^ 2 := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' t3
  have b5 : z < (w + 1) ^ 2 := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' z
  have sq1 : z ^ 2 ≤ t3 := Nat.sqrt_le' t3
  have sq2 : t3 ^ 2 ≤ t2 := Nat.sqrt_le' t2
  have sq3 : t2 ^ 2 ≤ t1 := Nat.sqrt_le' t1
  have sq0 : t1 ^ 2 ≤ t := Nat.sqrt_le' t
  have hwz : w ≤ z := Nat.sqrt_le_self z
  clear_value w z t3 t2 t1
  have hC4 : t < (t2 + 1) ^ 4 := by
    calc t < (t1 + 1) ^ 2 := b1
      _ ≤ ((t2 + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left b2 2
      _ = (t2 + 1) ^ 4 := by ring
  have hB : t < (w + 1) ^ 32 := by
    calc t < (t2 + 1) ^ 4 := hC4
      _ ≤ ((t3 + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left b3 4
      _ = (t3 + 1) ^ 8 := by ring
      _ ≤ ((z + 1) ^ 2) ^ 8 := Nat.pow_le_pow_left b4 8
      _ = (z + 1) ^ 16 := by ring
      _ ≤ ((w + 1) ^ 2) ^ 16 := Nat.pow_le_pow_left b5 16
      _ = (w + 1) ^ 32 := by ring
  have hw2 : 2 ≤ w := by
    by_contra hc
    have h1 : (w + 1) ^ 32 ≤ 2 ^ 32 := Nat.pow_le_pow_left (by omega) 32
    have h2 : (2 : ℕ) ^ 32 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have hz1 : 1 ≤ z := by omega
  have ht2pos : 2 ≤ t := by
    have h2 : (2 : ℕ) ≤ 2 ^ 64 := by norm_num
    omega
  have hA : z ^ 8 ≤ t1 := by
    calc z ^ 8 = (z ^ 2) ^ 4 := by ring
      _ ≤ t3 ^ 4 := Nat.pow_le_pow_left sq1 4
      _ = (t3 ^ 2) ^ 2 := by ring
      _ ≤ t2 ^ 2 := Nat.pow_le_pow_left sq2 2
      _ ≤ t1 := sq3
  have hzt1 : z ≤ t1 := le_trans (Nat.le_self_pow (by norm_num) z) hA
  have hlog64 : Real.log t ≤ 64 * Real.log w := by
    calc Real.log t ≤ (32 : ℕ) * Real.log ((w : ℝ) + 1) :=
          log_le_mul_log_succ_of_lt_pow (by omega) hB
      _ ≤ (32 : ℕ) * (2 * Real.log w) :=
          mul_le_mul_of_nonneg_left (log_succ_le_two_log hw2) (by norm_num)
      _ = 64 * Real.log w := by push_cast; ring
  have hlog4t2 : Real.log t ≤ 4 * (t2 : ℝ) := by
    calc Real.log t ≤ (4 : ℕ) * Real.log ((t2 : ℝ) + 1) :=
          log_le_mul_log_succ_of_lt_pow (by omega) hC4
      _ ≤ (4 : ℕ) * (t2 : ℝ) :=
          mul_le_mul_of_nonneg_left (log_succ_le_self t2) (by norm_num)
      _ = 4 * (t2 : ℝ) := by push_cast; ring
  have hz8R : ((z : ℕ) : ℝ) ^ 8 ≤ (t1 : ℝ) := by exact_mod_cast hA
  have hzt1R : ((z : ℕ) : ℝ) ≤ (t1 : ℝ) := by exact_mod_cast hzt1
  have ht1tR : ((t1 : ℕ) : ℝ) ^ 2 ≤ (t : ℝ) := by exact_mod_cast sq0
  have ht2t1R : ((t2 : ℕ) : ℝ) ^ 2 ≤ (t1 : ℝ) := by exact_mod_cast sq3
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2pos
  clear b1 b2 b3 b4 b5 hC4 hB hA sq0 sq1 sq2 sq3 hwz hzt1 ht
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog_sq : (Real.log t) ^ 2 ≤ 16 * (t1 : ℝ) := by
    have h1 : (Real.log t) ^ 2 ≤ (4 * (t2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogt_pos.le hlog4t2 2
    nlinarith [ht2t1R]
  have hcount := count_le_siftedSum_add (t := t) hm hz1
  have hsel := selberg_bound (twinSieve m z t hz1)
  have herr := twinSieve_errSum_le (m := m) (t := t) hz1
  set S := selbergBoundingSum (twinSieve m z t hz1) with hSdef
  have hSpos : 0 < S := selbergBoundingSum_pos _
  set γ : ℝ := (Nat.totient m : ℝ) / m * Real.log t / 128 with hγdef
  have hφm_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hγpos : 0 < γ := by
    rw [hγdef]
    positivity
  have hw1R : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
  have hlogw_nonneg : 0 ≤ Real.log w := Real.log_nonneg hw1R
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * m)
  have hSγ : γ ^ 2 ≤ S := by
    have hβ := selbergBoundingSum_ge (t := t) (z := z) hm hz1
    rw [← hwdef] at hβ
    have hγβ : γ ≤ (Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ) * Real.log (w : ℝ) := by
      have hfrac : (Nat.totient m : ℝ) / ((2 * m : ℕ) : ℝ)
          ≤ (Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ) := by
        gcongr
        exact_mod_cast totient_le_totient_two_mul m hm
      have hlogw_ge : Real.log t / 64 ≤ Real.log w := by linarith
      calc γ = ((Nat.totient m : ℝ) / ((2 * m : ℕ) : ℝ)) * (Real.log t / 64) := by
            rw [hγdef]
            push_cast
            ring
        _ ≤ ((Nat.totient (2 * m) : ℝ) / ((2 * m : ℕ) : ℝ)) * Real.log w := by
            apply mul_le_mul hfrac hlogw_ge (by positivity) (by positivity)
    exact le_trans (pow_le_pow_left₀ hγpos.le hγβ 2) hβ
  have hupper : (twinSieve m z t hz1).siftedSum
      ≤ (t : ℝ) / S + ((z : ℕ) : ℝ) ^ 8 :=
    le_trans hsel (add_le_add (le_of_eq rfl) herr)
  have hmain : (t : ℝ) / S ≤ (t : ℝ) / γ ^ 2 := by
    gcongr
  have hγident : (t : ℝ) / γ ^ 2
      = 16384 * ((m : ℝ) / (Nat.totient m)) ^ 2 * t / (Real.log t) ^ 2 := by
    rw [hγdef]
    field_simp
    ring
  have hmain' : (t : ℝ) / S
      ≤ 16384 * ((m : ℝ) / (Nat.totient m)) ^ 2 * t / (Real.log t) ^ 2 :=
    hγident ▸ hmain
  have ht1_nonneg : (0 : ℝ) ≤ (t1 : ℝ) := by positivity
  have h2t1 : 2 * (t1 : ℝ)
      ≤ 32 * ((m : ℝ) / (Nat.totient m)) ^ 2 * t / (Real.log t) ^ 2 := by
    have hX1 : (1 : ℝ) ≤ ((m : ℝ) / (Nat.totient m)) ^ 2 := by
      have h1 : (Nat.totient m : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
      have h2 : (1 : ℝ) ≤ (m : ℝ) / (Nat.totient m) := (one_le_div hφm_pos).mpr h1
      nlinarith
    have hstep : 2 * (t1 : ℝ) ≤ 32 * t / (Real.log t) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hlog_sq
        (by positivity : (0 : ℝ) ≤ 2 * (t1 : ℝ)), ht1tR]
    calc 2 * (t1 : ℝ) ≤ 32 * t / (Real.log t) ^ 2 := hstep
      _ ≤ 32 * ((m : ℝ) / (Nat.totient m)) ^ 2 * t / (Real.log t) ^ 2 := by
          gcongr ?_ / _
          nlinarith [hX1, (by positivity : (0 : ℝ) ≤ (t : ℝ))]
  calc ((#((Finset.Icc 1 t).filter (fun q => q.Prime ∧ (m * q + 1).Prime))) : ℝ)
      ≤ (twinSieve m z t hz1).siftedSum + z := hcount
    _ ≤ ((t : ℝ) / S + ((z : ℕ) : ℝ) ^ 8) + z := by linarith [hupper]
    _ ≤ (t : ℝ) / S + 2 * (t1 : ℝ) := by linarith [hz8R, hzt1R]
    _ ≤ 16384 * ((m : ℝ) / (Nat.totient m)) ^ 2 * t / (Real.log t) ^ 2
          + 32 * ((m : ℝ) / (Nat.totient m)) ^ 2 * t / (Real.log t) ^ 2 := by
        linarith [hmain', h2t1]
    _ = 16416 * ((m : ℝ) / (Nat.totient m)) ^ 2 * t / (Real.log t) ^ 2 := by
        ring
end
end Carmichael
end
section
namespace Carmichael
open Filter
open Classical in
theorem smooth_shifted_weak :
    ∃ E : ℝ, 0 < E ∧ E ≤ 1/2 ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ x₁ : ℕ, ∀ x : ℕ, x₁ ≤ x →
      γ * (primePi x : ℝ) ≤
        (((Finset.range (x + 1)).filter (fun p => p.Prime ∧
          ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) - E))).card : ℝ) := by
  obtain ⟨C₀, hC₀, t₀, htwin⟩ := twin_type_bound
  set E : ℝ := min (1/2) (1/(200 * Real.exp 3 * C₀)) with hEdef
  have hEpos : 0 < E := lt_min (by norm_num) (by positivity)
  have hE2 : E ≤ 1/2 := min_le_left _ _
  have hE1 : E ≤ 1/(200 * Real.exp 3 * C₀) := min_le_right _ _
  have key : ∀ᶠ x : ℕ in atTop, (1/2 : ℝ) * (primePi x : ℝ) ≤
      (((Finset.range (x + 1)).filter (fun p => p.Prime ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) - E))).card : ℝ) := by
    have h1E : (0:ℝ) < 1 - E := by linarith
    filter_upwards [eventually_ge_atTop 2,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (max 4 (1/E)),
      ((tendsto_rpow_atTop h1E).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (t₀ : ℝ),
      chebyshev_lower] with x hx2 hlogx hpowx hhalfx hchebx
    simp only [Function.comp_apply] at hlogx hpowx hhalfx
    have hx0 : 0 < x := by omega
    have hx0R : (0:ℝ) < (x:ℝ) := by exact_mod_cast hx0
    have hx1R : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx0
    have hlog4 : (4:ℝ) ≤ Real.log x := le_trans (le_max_left _ _) hlogx
    have hlogpos : (0:ℝ) < Real.log x := by linarith
    have hLne : Real.log x ≠ 0 := ne_of_gt hlogpos
    have hlogE1 : (1:ℝ) ≤ E * Real.log x := by
      have h := le_trans (le_max_right (4:ℝ) (1/E)) hlogx
      have h2 := mul_le_mul_of_nonneg_left h hEpos.le
      rwa [one_div, mul_inv_cancel₀ hEpos.ne'] at h2
    set M : ℕ := ⌊(x:ℝ) ^ E⌋₊ with hMdef
    have hxE1 : (1:ℝ) ≤ (x:ℝ) ^ E := by
      have h := Real.rpow_le_rpow_of_exponent_le hx1R hEpos.le
      rwa [Real.rpow_zero] at h
    have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hxE1)
    have hMle : (M:ℝ) ≤ (x:ℝ) ^ E := Nat.floor_le (Real.rpow_nonneg hx0R.le _)
    have hMhalf : (M:ℝ) ≤ (x:ℝ) ^ ((1:ℝ)/2) :=
      hMle.trans (Real.rpow_le_rpow_of_exponent_le hx1R hE2)
    have ht₀m : ∀ m : ℕ, 1 ≤ m → m ≤ M → t₀ ≤ x / m := by
      intro m hm1 hmM
      have hmR : (m:ℝ) ≤ (x:ℝ) ^ ((1:ℝ)/2) :=
        le_trans (by exact_mod_cast hmM) hMhalf
      have hxx : (x:ℝ) ^ ((1:ℝ)/2) * (x:ℝ) ^ ((1:ℝ)/2) = x := by
        rw [← Real.rpow_add hx0R, show (1:ℝ)/2 + 1/2 = 1 by norm_num, Real.rpow_one]
      have hprod : (t₀:ℝ) * m ≤ (x:ℝ) := by
        have h := mul_le_mul hhalfx hmR (by positivity) (Real.rpow_nonneg hx0R.le _)
        linarith
      have hnat : t₀ * m ≤ x := by exact_mod_cast hprod
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hnat
    set Sbad : Finset ℕ := (Finset.range (x + 1)).filter (fun p => p.Prime ∧
      ¬ ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) - E)) with hSb
    have hbad_sub : Sbad ⊆ (Finset.Icc 1 M).biUnion (fun m =>
        ((Finset.Icc 1 (x / m)).filter (fun q => q.Prime ∧ (m * q + 1).Prime)).image
          (fun q => m * q + 1)) := by
      intro p hp
      simp only [hSb, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨hpx, hpp, hG⟩ := hp
      push Not at hG
      obtain ⟨q, hq, hqd, hqbig⟩ := hG
      have hp2 : 2 ≤ p := hpp.two_le
      have hq2 : 2 ≤ q := hq.two_le
      have hqle : q ≤ p - 1 := Nat.le_of_dvd (by omega) hqd
      set m : ℕ := (p - 1) / q with hmdef
      have hmq : m * q = p - 1 := Nat.div_mul_cancel hqd
      have hm1 : 1 ≤ m := (Nat.one_le_div_iff (by omega)).mpr hqle
      have hmqx : m * q ≤ x := by rw [hmq]; omega
      have hpeq : m * q + 1 = p := by rw [hmq]; omega
      have hm0R : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm1
      have hmqxR : (m:ℝ) * q ≤ (x:ℝ) := by exact_mod_cast hmqx
      have hxeq : (x:ℝ) ^ E * (x:ℝ) ^ ((1:ℝ) - E) = x := by
        rw [← Real.rpow_add hx0R, show E + ((1:ℝ) - E) = 1 by ring, Real.rpow_one]
      have hpow_pos : (0:ℝ) < (x:ℝ) ^ ((1:ℝ) - E) := Real.rpow_pos_of_pos hx0R _
      have hmE : (m:ℝ) < (x:ℝ) ^ E := by
        have h1 : (m:ℝ) * ((x:ℝ) ^ ((1:ℝ) - E)) < (m:ℝ) * q :=
          mul_lt_mul_of_pos_left hqbig hm0R
        have h2 : (m:ℝ) * ((x:ℝ) ^ ((1:ℝ) - E)) < (x:ℝ) ^ E * (x:ℝ) ^ ((1:ℝ) - E) := by
          rw [hxeq]; linarith
        exact lt_of_mul_lt_mul_right h2 hpow_pos.le
      have hmM : m ≤ M := Nat.le_floor hmE.le
      have hqt : q ≤ x / m :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmqx)
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmM⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨q, ?_, hpeq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hqt⟩, hq, ?_⟩
      rw [hpeq]; exact hpp
    have hbad_card : Sbad.card ≤ ∑ m ∈ Finset.Icc 1 M,
        ((Finset.Icc 1 (x / m)).filter (fun q => q.Prime ∧ (m * q + 1).Prime)).card := by
      calc Sbad.card
          ≤ ((Finset.Icc 1 M).biUnion (fun m =>
              ((Finset.Icc 1 (x / m)).filter (fun q => q.Prime ∧ (m * q + 1).Prime)).image
                (fun q => m * q + 1))).card := Finset.card_le_card hbad_sub
        _ ≤ ∑ m ∈ Finset.Icc 1 M, (((Finset.Icc 1 (x / m)).filter
            (fun q => q.Prime ∧ (m * q + 1).Prime)).image (fun q => m * q + 1)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ m ∈ Finset.Icc 1 M, ((Finset.Icc 1 (x / m)).filter
            (fun q => q.Prime ∧ (m * q + 1).Prime)).card :=
            Finset.sum_le_sum (fun m _ => Finset.card_image_le)
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        (((Finset.Icc 1 (x / m)).filter (fun q => q.Prime ∧ (m * q + 1).Prime)).card : ℝ)
          ≤ 16 * C₀ * ((x:ℝ) / (Real.log x)^2) * (((m:ℝ) / (Nat.totient m))^2 / m) := by
      intro m hm
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
      have hm0 : 0 < m := hm1
      have hm0R : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm0
      have hmne : (m:ℝ) ≠ 0 := hm0R.ne'
      refine (htwin m (x / m) hm1 (ht₀m m hm1 hmM)).trans ?_
      have htm : ((x / m : ℕ):ℝ) * m ≤ (x:ℝ) := by
        exact_mod_cast Nat.div_mul_le_self x m
      have hmxE : (m:ℝ) ≤ (x:ℝ) ^ E := le_trans (by exact_mod_cast hmM) hMle
      have hxlt : x < m * (x / m) + m := by
        conv_lhs => rw [← Nat.div_add_mod x m]
        exact Nat.add_lt_add_left (Nat.mod_lt x hm0) _
      have hxltR : (x:ℝ) < (m:ℝ) * ((x / m : ℕ):ℝ) + m := by exact_mod_cast hxlt
      have hdiv : (x:ℝ) ^ ((1:ℝ) - E) ≤ (x:ℝ) / m := by
        rw [le_div_iff₀ hm0R]
        calc (x:ℝ) ^ ((1:ℝ) - E) * m
            ≤ (x:ℝ) ^ ((1:ℝ) - E) * (x:ℝ) ^ E :=
              mul_le_mul_of_nonneg_left hmxE (Real.rpow_nonneg hx0R.le _)
          _ = x := by
              rw [← Real.rpow_add hx0R, show (1:ℝ) - E + E = 1 by ring, Real.rpow_one]
      have hxm : (x:ℝ) / m < ((x / m : ℕ):ℝ) + 1 := by
        rw [div_lt_iff₀ hm0R]
        linarith [hxltR]
      have htlb : (x:ℝ) ^ ((1:ℝ) - E) / 2 ≤ ((x / m : ℕ):ℝ) := by
        linarith [hpowx, hdiv, hxm]
      have hlogt : (1/4) * Real.log x ≤ Real.log ((x / m : ℕ):ℝ) := by
        have h2pos : (0:ℝ) < (x:ℝ) ^ ((1:ℝ) - E) / 2 := by positivity
        have hlt := Real.log_le_log h2pos htlb
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx0R] at hlt
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
          linarith
        have hEnn : (0:ℝ) ≤ (1/2 - E) * Real.log x :=
          mul_nonneg (by linarith) hlogpos.le
        linarith
      have hlogt_pos : (0:ℝ) < Real.log ((x / m : ℕ):ℝ) := by linarith
      have hsq : (1/16) * (Real.log x)^2 ≤ (Real.log ((x / m : ℕ):ℝ))^2 := by
        nlinarith [mul_self_le_mul_self
          (by linarith : (0:ℝ) ≤ 1/4 * Real.log x) hlogt]
      have h1 : ((x / m : ℕ):ℝ) / (Real.log ((x / m : ℕ):ℝ))^2
          ≤ 16 * x / ((m:ℝ) * (Real.log x)^2) := by
        rw [div_le_div_iff₀ (pow_pos hlogt_pos 2) (mul_pos hm0R (pow_pos hlogpos 2))]
        nlinarith [mul_le_mul_of_nonneg_right htm (sq_nonneg (Real.log x)),
          mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ (x:ℝ))]
      have hR0 : (0:ℝ) ≤ ((m:ℝ) / (Nat.totient m))^2 := sq_nonneg _
      calc C₀ * ((m:ℝ) / (Nat.totient m))^2 * ((x / m : ℕ):ℝ)
            / (Real.log ((x / m : ℕ):ℝ))^2
          = (C₀ * ((m:ℝ) / (Nat.totient m))^2)
            * (((x / m : ℕ):ℝ) / (Real.log ((x / m : ℕ):ℝ))^2) := by ring
        _ ≤ (C₀ * ((m:ℝ) / (Nat.totient m))^2) * (16 * x / ((m:ℝ) * (Real.log x)^2)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₀.le hR0)
        _ = 16 * C₀ * ((x:ℝ) / (Real.log x)^2) * (((m:ℝ) / (Nat.totient m))^2 / m) := by
            field_simp
    have hK0 : (0:ℝ) ≤ 16 * C₀ * ((x:ℝ) / (Real.log x)^2) :=
      mul_nonneg (mul_nonneg (by norm_num) hC₀.le) (div_nonneg hx0R.le (sq_nonneg _))
    have hbadR : (Sbad.card : ℝ) ≤
        16 * C₀ * ((x:ℝ) / (Real.log x)^2) * (Real.exp 3 * (1 + Real.log M)) := by
      have hcast : (Sbad.card : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M,
          (((Finset.Icc 1 (x / m)).filter (fun q => q.Prime ∧ (m * q + 1).Prime)).card : ℝ) := by
        exact_mod_cast hbad_card
      calc (Sbad.card : ℝ)
          ≤ ∑ m ∈ Finset.Icc 1 M, (((Finset.Icc 1 (x / m)).filter
              (fun q => q.Prime ∧ (m * q + 1).Prime)).card : ℝ) := hcast
        _ ≤ ∑ m ∈ Finset.Icc 1 M,
            16 * C₀ * ((x:ℝ) / (Real.log x)^2) * (((m:ℝ) / (Nat.totient m))^2 / m) :=
            Finset.sum_le_sum hterm
        _ = 16 * C₀ * ((x:ℝ) / (Real.log x)^2) *
            ∑ m ∈ Finset.Icc 1 M, ((m:ℝ) / (Nat.totient m))^2 / m := by
            rw [← Finset.mul_sum]
        _ ≤ 16 * C₀ * ((x:ℝ) / (Real.log x)^2) * (Real.exp 3 * (1 + Real.log M)) :=
            mul_le_mul_of_nonneg_left (sum_sq_div_totient_sq_le M hM1) hK0
    have hlogM : 1 + Real.log M ≤ 2 * E * Real.log x := by
      have hMpos : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM1
      have h := Real.log_le_log hMpos hMle
      rw [Real.log_rpow hx0R] at h
      linarith
    have hbadR2 : (Sbad.card : ℝ) ≤ 32 * C₀ * Real.exp 3 * E * ((x:ℝ) / Real.log x) := by
      refine hbadR.trans ?_
      have h1 : Real.exp 3 * (1 + Real.log M) ≤ Real.exp 3 * (2 * E * Real.log x) :=
        mul_le_mul_of_nonneg_left hlogM (Real.exp_pos 3).le
      have h2 := mul_le_mul_of_nonneg_left h1 hK0
      refine h2.trans_eq ?_
      field_simp
      ring
    have hxL : (x:ℝ) / Real.log x ≤ 3 * (primePi x : ℝ) := by
      have h : (x:ℝ) / Real.log x = 3 * ((x:ℝ) / (3 * Real.log x)) := by
        field_simp
      rw [h]
      linarith [hchebx]
    have hbadPi : (Sbad.card : ℝ) ≤ (1/2) * (primePi x : ℝ) := by
      have hC₀ne : C₀ ≠ 0 := hC₀.ne'
      have hexpne : Real.exp 3 ≠ 0 := (Real.exp_pos 3).ne'
      have h96 : 96 * C₀ * Real.exp 3 * E ≤ 1/2 := by
        have hc : (0:ℝ) ≤ 96 * C₀ * Real.exp 3 :=
          mul_nonneg (mul_nonneg (by norm_num) hC₀.le) (Real.exp_pos 3).le
        calc 96 * C₀ * Real.exp 3 * E
            ≤ 96 * C₀ * Real.exp 3 * (1/(200 * Real.exp 3 * C₀)) :=
              mul_le_mul_of_nonneg_left hE1 hc
          _ = 96/200 := by
              field_simp
          _ ≤ 1/2 := by norm_num
      calc (Sbad.card : ℝ)
          ≤ 32 * C₀ * Real.exp 3 * E * ((x:ℝ) / Real.log x) := hbadR2
        _ ≤ 32 * C₀ * Real.exp 3 * E * (3 * (primePi x : ℝ)) :=
            mul_le_mul_of_nonneg_left hxL (by positivity)
        _ = (96 * C₀ * Real.exp 3 * E) * (primePi x : ℝ) := by ring
        _ ≤ (1/2) * (primePi x : ℝ) :=
            mul_le_mul_of_nonneg_right h96 (Nat.cast_nonneg _)
    set Sgood : Finset ℕ := (Finset.range (x + 1)).filter (fun p => p.Prime ∧
      ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) - E)) with hSg
    have hsub : (Finset.range (x + 1)).filter Nat.Prime ⊆ Sgood ∪ Sbad := by
      intro p hp
      rw [Finset.mem_filter] at hp
      by_cases hG : ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) - E)
      · exact Finset.mem_union_left _
          (by rw [hSg]; exact Finset.mem_filter.mpr ⟨hp.1, hp.2, hG⟩)
      · exact Finset.mem_union_right _
          (by rw [hSb]; exact Finset.mem_filter.mpr ⟨hp.1, hp.2, hG⟩)
    have hsplit : primePi x ≤ Sgood.card + Sbad.card := by
      calc primePi x = ((Finset.range (x + 1)).filter Nat.Prime).card := rfl
        _ ≤ (Sgood ∪ Sbad).card := Finset.card_le_card hsub
        _ ≤ Sgood.card + Sbad.card := Finset.card_union_le _ _
    have hsplitR : (primePi x : ℝ) ≤ (Sgood.card : ℝ) + (Sbad.card : ℝ) := by
      exact_mod_cast hsplit
    linarith [hbadPi, hsplitR]
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp key
  exact ⟨E, hEpos, hE2, 1/2, by norm_num, x₁, fun x hx => hx₁ x hx⟩
end Carmichael
end
theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3.H2 :=
  Carmichael.smooth_shifted_weak
