import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1

/-!
# Reduction of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2` (AGP prime production)

`H1` is Alford–Granville–Pomerance, Ann. of Math. 1994, Theorem 3.1 at `B = 21/100`, with the
reciprocal-sum bound `3/160`. `H2` is a weak supply of primes `p ≤ x` whose shift `p - 1` is
`x^(1-E)`-smooth, for some `E ∈ (0, 1/2]`, in positive proportion. `main` runs Steps 2–3 of the
construction: a set `Q` of `T` primes `q` with `q - 1` smooth gives the modulus `L = ∏ Q`; `H1`
gives a shift `k` and a pool of primes `d k + 1` (`d ∣ L`) larger than `λ(L)(1 + log L)`, which
bounds the van Emde Boas–Kruyswijk constant of `(ℤ/L)ˣ`.

Attribution: the mathematics and nearly all of the Lean code below are the work of the GitHub
user jdb19937, repository https://github.com/jdb19937/carmichael (commit 90765b6f, modules Defs,
Step2E, Step3E, ExtractionE and their dependencies; Mertens is third-party, Apache 2.0, ported
from PrimeNumberTheoremAnd via anthropics/zeta-23-lean), used with the author permission. For
this file its definitions are expanded inline (reductions declare only the hypotheses); the
lemmas `pool_ge_NstarE` (the first half of the author extraction step), `vebk_bound_le` and
`prime_production` were added by the submitter.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3

/-- AGP Theorem 3.1 at `B = 21/100`. -/
def H1 : Prop :=
  ∃ D : ℝ, ∃ z₃ : ℕ, ∀ x L : ℕ, z₃ < x → 1 < L → Squarefree L →
    (∀ q : ℕ, q.Prime → q ∣ L → (q : ℝ) ≤ (x : ℝ) ^ ((79 : ℝ) / 200)) →
    (∑ q ∈ L.primeFactors, (1 : ℝ) / q) ≤ 3 / 160 →
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ (x : ℝ) ^ ((79 : ℝ) / 100) ∧ k.Coprime L ∧
      (2 : ℝ) ^ (-D - 2) / Real.log x *
        ((L.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (x : ℝ) ^ ((21 : ℝ) / 100))).card : ℝ)
      ≤ ((L.divisors.filter (fun d => d * k + 1 ≤ x ∧ (d * k + 1).Prime)).card : ℝ)

open Classical in
/-- A positive proportion of primes `p ≤ x` have `p - 1` free of prime factors above `x^(1-E)`. -/
def H2 : Prop :=
  ∃ E : ℝ, 0 < E ∧ E ≤ 1 / 2 ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ x₁ : ℕ, ∀ x : ℕ, x₁ ≤ x →
    γ * (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) ≤
      (((Finset.range (x + 1)).filter (fun p => p.Prime ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) - E))).card : ℝ)

open Classical

section
namespace Carmichael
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
lemma primePi_eq_primeCounting (z : ℕ) : (((Finset.range ((z : ℕ) + 1)).filter Nat.Prime).card : ℕ) = Nat.primeCounting z := by
  rw [← Nat.primesLE_eq_filter_range, Nat.primesLE_card_eq_primeCounting]
theorem chebyshev_lower :
    ∀ᶠ z : ℕ in Filter.atTop, (z : ℝ) / (3 * Real.log z) ≤ ((((Finset.range ((z : ℕ) + 1)).filter Nat.Prime).card : ℕ) : ℝ) := by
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
open Filter Finset
private lemma log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]
    simp
  · have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr h
    have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      conv_lhs => rw [← Real.sq_sqrt hx]
      rw [Real.log_pow]
      norm_num
    have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos hs
    linarith
private lemma tendsto_ell2_m2 : Tendsto (fun (n : ℕ) => (Real.log (Real.log (n : ℝ)) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
private lemma tendsto_ell3_m2 : Tendsto (fun (n : ℕ) => (Real.log (Real.log (Real.log (n : ℝ))) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_ell2_m2
private lemma tendsto_zreal_m2 (C₁ : ℝ) (h1000 : (1000 : ℝ) ≤ C₁) :
    Tendsto (fun n : ℕ => C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ tendsto_ell3_m2
  filter_upwards [tendsto_ell2_m2.eventually_ge_atTop 1,
    tendsto_ell3_m2.eventually_ge_atTop 0] with n h2 h3
  have hC : (0 : ℝ) < C₁ := lt_of_lt_of_le (by norm_num) h1000
  have hCℓ₂ : C₁ * 1 ≤ C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) := mul_le_mul_of_nonneg_left h2 hC.le
  have h1 : (1 : ℝ) ≤ C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) := by linarith
  have := mul_le_mul_of_nonneg_right h1 h3
  linarith
private lemma zscale_eventually_ge (C₁ : ℝ) (h1000 : (1000 : ℝ) ≤ C₁) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m ≤ (⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) := by
  filter_upwards [(tendsto_zreal_m2 C₁ h1000).eventually_ge_atTop (m : ℝ)] with n h
  have h2 : (m : ℝ) ≤ ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) := h.trans (Nat.le_ceil _)
  exact_mod_cast h2
open Classical in
theorem step2_succeedsE (C₁ γ E : ℝ) (x₁ : ℕ)
    (hE : 0 < E) (hE2 : E ≤ 1 / 2) (hγ : 0 < γ)
    (h48 : 48 ≤ C₁ * γ) (h1000 : (1000 : ℝ) ≤ C₁)
    (hsmooth : ∀ x : ℕ, x₁ ≤ x →
      γ * ((((Finset.range ((x : ℕ) + 1)).filter Nat.Prime).card : ℕ) : ℝ) ≤
        (((Finset.range (x + 1)).filter (fun p => p.Prime ∧
          ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) - E))).card : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, (⌈(3 : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ))⌉₊ : ℕ) ≤ (((Finset.range ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) + 1)).filter (fun q₈ => q₈.Prime ∧ (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((99 : ℝ) / 100) < (q₈ : ℝ) ∧ (∀ q₉ : ℕ, q₉.Prime → q₉ ∣ ((q₈ - 1) : ℕ) → q₉ ≤ (((⌈(((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ)) : ℕ) : Prop)) : Finset ℕ)).card := by
  have hC₁ : (0 : ℝ) < C₁ := lt_of_lt_of_le (by norm_num) h1000
  have hγC₁' : (48 : ℝ) ≤ C₁ * γ := h48
  obtain ⟨z₀', hz₀'⟩ := Filter.eventually_atTop.mp chebyshev_lower
  have hlog_rpow : ∀ᶠ u : ℝ in atTop,
      2 * C₁ * Real.log u ≤ u ^ ((1 : ℝ) / 99) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 99)).def
      (by positivity : (0 : ℝ) < 1 / (2 * C₁))
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with u hu hu1
    have hu0 : (0 : ℝ) ≤ u := by linarith
    have hlog0 : (0 : ℝ) ≤ Real.log u := Real.log_nonneg hu1
    have hr0 : (0 : ℝ) ≤ u ^ ((1 : ℝ) / 99) := Real.rpow_nonneg hu0 _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hr0] at hu
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2 * C₁)
    calc 2 * C₁ * Real.log u
        ≤ 2 * C₁ * (1 / (2 * C₁) * u ^ ((1 : ℝ) / 99)) := this
      _ = u ^ ((1 : ℝ) / 99) := by field_simp
  filter_upwards [tendsto_ell2_m2.eventually_ge_atTop 1,
    tendsto_ell2_m2.eventually hlog_rpow,
    tendsto_ell3_m2.eventually_ge_atTop 1,
    tendsto_ell3_m2.eventually_ge_atTop (8 * C₁),
    zscale_eventually_ge C₁ h1000 x₁,
    zscale_eventually_ge C₁ h1000 z₀',
    zscale_eventually_ge C₁ h1000 2] with n h1 h2 h3 h4 hx₁ hz₀ hz2
  have hℓ₂0 : (0 : ℝ) ≤ (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) := by linarith
  have hℓ₃0 : (0 : ℝ) ≤ (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) := by linarith
  have hC₁ℓ₂ : C₁ * 1 ≤ C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) := mul_le_mul_of_nonneg_left h1 hC₁.le
  have hCℓ' : (1 : ℝ) ≤ C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) := by linarith [h1000]
  have hCℓ : (1 : ℝ) ≤ C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) := by
    have := mul_le_mul_of_nonneg_right hCℓ' hℓ₃0
    linarith
  have hzlb : C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) ≤ ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hzub : ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ≤ C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ))).le
  have hz1 : (1 : ℝ) < ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) := by
    have h2' : (2 : ℝ) ≤ ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) := by exact_mod_cast hz2
    linarith
  have hzpos : (0 : ℝ) < ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) := by linarith
  have hlogzpos : 0 < Real.log ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) := Real.log_pos hz1
  have hlogz : Real.log ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ≤ 2 * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) := by
    have hstep : ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ≤ (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (2 * C₁ * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) := by nlinarith
    have hpos2 : (0 : ℝ) < 2 * C₁ * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) := by nlinarith
    have hlog1 : Real.log ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ)
        ≤ Real.log ((Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (2 * C₁ * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ))) := Real.log_le_log hzpos hstep
    rw [Real.log_mul (by linarith) (ne_of_gt hpos2)] at hlog1
    have hlog2 : Real.log ((Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ)) = (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) := rfl
    have hlog3 : Real.log (2 * C₁ * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) ≤ 2 * Real.sqrt (2 * C₁ * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) :=
      log_le_two_sqrt hpos2.le
    have hsq : Real.sqrt (2 * C₁ * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) ≤ (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) / 2 := by
      have h' : 2 * C₁ * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) ≤ ((Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) / 2) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right h4 hℓ₃0]
      calc Real.sqrt (2 * C₁ * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) ≤ Real.sqrt (((Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) / 2) ^ 2) :=
            Real.sqrt_le_sqrt h'
        _ = (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) / 2 := Real.sqrt_sq (by linarith)
    linarith
  have hrpz : ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100) ≤ (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) := by
    have hℓ₂pos : (0 : ℝ) < (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) := by linarith
    have hll : 2 * C₁ * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ) ≤ (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) ^ ((1 : ℝ) / 99) := h2
    have hz2C : ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ≤ 2 * (C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) := by linarith
    have hb0 : (0 : ℝ) ≤ 2 * (C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) := by
      have := mul_nonneg (mul_nonneg hC₁.le hℓ₂0) hℓ₃0
      linarith
    have step2 : 2 * (C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) ≤ (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) ^ ((100 : ℝ) / 99) := by
      have hshape : 2 * (C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) = (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (2 * C₁ * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) := by
        ring
      have h100 : (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) ^ ((100 : ℝ) / 99) = (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) ^ ((1 : ℝ) / 99) := by
        rw [show (100 : ℝ) / 99 = 1 + 1 / 99 by norm_num, Real.rpow_add hℓ₂pos, Real.rpow_one]
      rw [hshape, h100]
      exact mul_le_mul_of_nonneg_left hll (by linarith)
    have step4 : ((Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) ^ ((100 : ℝ) / 99)) ^ ((99 : ℝ) / 100) = (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) := by
      rw [← Real.rpow_mul hℓ₂pos.le, show (100 : ℝ) / 99 * (99 / 100) = 1 by norm_num, Real.rpow_one]
    calc ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100)
        ≤ (2 * (C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ))) ^ ((99 : ℝ) / 100) :=
          Real.rpow_le_rpow (by positivity) hz2C (by norm_num)
      _ ≤ ((Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) ^ ((100 : ℝ) / 99)) ^ ((99 : ℝ) / 100) :=
          Real.rpow_le_rpow hb0 step2 (by norm_num)
      _ = (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) := step4
  have hzdiv : C₁ / 2 * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ)
      ≤ ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) / Real.log ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) := by
    rw [le_div_iff₀ hlogzpos]
    have e1 : C₁ / 2 * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * Real.log ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ)
        ≤ C₁ / 2 * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (2 * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogz (mul_nonneg (by linarith) hℓ₂0)
    nlinarith
  have hzdiv3 : C₁ / 6 * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ)
      ≤ ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) / (3 * Real.log ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ)) := by
    rw [mul_comm (3 : ℝ), ← div_div]
    linarith
  obtain ⟨S, hS1, hS2⟩ : ∃ S : Finset ℕ,
      γ * ((((Finset.range ((((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) + 1)).filter Nat.Prime).card : ℕ) : ℝ) ≤ (S.card : ℝ) ∧
      ∀ p ∈ S, p < (⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) + 1 ∧ p.Prime ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 →
          (q : ℝ) ≤ ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((1 : ℝ) - E) := by
    refine ⟨_, hsmooth ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) hx₁, ?_⟩
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact hp
  have hsub : S ⊆ ((Finset.range ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) + 1)).filter (fun q₈ => q₈.Prime ∧ (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((99 : ℝ) / 100) < (q₈ : ℝ) ∧ (∀ q₉ : ℕ, q₉.Prime → q₉ ∣ ((q₈ - 1) : ℕ) → q₉ ≤ (((⌈(((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ)) : ℕ) : Prop)) : Finset ℕ)
      ∪ Finset.range (⌊((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100)⌋₊ + 1) := by
    intro p hp
    obtain ⟨hpz, hpp, hps⟩ := hS2 p hp
    by_cases hbig : ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100) < (p : ℝ)
    · apply Finset.mem_union_left
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hpz, hpp, hbig, ?_⟩
      intro q hq hqd
      have hy : (q : ℝ) ≤ ((⌈(((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) : ℝ) := (hps q hq hqd).trans (Nat.le_ceil _)
      exact_mod_cast hy
    · apply Finset.mem_union_right
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor (not_lt.mp hbig)
  have hcard : S.card ≤ (((Finset.range ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) + 1)).filter (fun q₈ => q₈.Prime ∧ (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((99 : ℝ) / 100) < (q₈ : ℝ) ∧ (∀ q₉ : ℕ, q₉.Prime → q₉ ∣ ((q₈ - 1) : ℕ) → q₉ ≤ (((⌈(((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ)) : ℕ) : Prop)) : Finset ℕ)).card
      + (⌊((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100)⌋₊ + 1) := by
    have hu := Finset.card_union_le (((Finset.range ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) + 1)).filter (fun q₈ => q₈.Prime ∧ (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((99 : ℝ) / 100) < (q₈ : ℝ) ∧ (∀ q₉ : ℕ, q₉.Prime → q₉ ∣ ((q₈ - 1) : ℕ) → q₉ ≤ (((⌈(((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ)) : ℕ) : Prop)) : Finset ℕ))
      (Finset.range (⌊((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100)⌋₊ + 1))
    rw [Finset.card_range] at hu
    exact (Finset.card_le_card hsub).trans hu
  have hkey : γ * ((((Finset.range ((((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) + 1)).filter Nat.Prime).card : ℕ) : ℝ)
      ≤ ((((Finset.range ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) + 1)).filter (fun q₈ => q₈.Prime ∧ (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((99 : ℝ) / 100) < (q₈ : ℝ) ∧ (∀ q₉ : ℕ, q₉.Prime → q₉ ∣ ((q₈ - 1) : ℕ) → q₉ ≤ (((⌈(((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ)) : ℕ) : Prop)) : Finset ℕ)).card : ℝ)
        + ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100) + 1 := by
    have hcardR : (S.card : ℝ) ≤ ((((Finset.range ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) + 1)).filter (fun q₈ => q₈.Prime ∧ (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((99 : ℝ) / 100) < (q₈ : ℝ) ∧ (∀ q₉ : ℕ, q₉.Prime → q₉ ∣ ((q₈ - 1) : ℕ) → q₉ ≤ (((⌈(((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ)) : ℕ) : Prop)) : Finset ℕ)).card : ℝ)
        + (⌊((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100)⌋₊ : ℝ) + 1 := by
      exact_mod_cast hcard
    have hfl : ((⌊((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100)⌋₊ : ℕ) : ℝ)
        ≤ ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  have hcheb3 := hz₀' ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) hz₀
  have hπ8 : (8 : ℝ) * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) ≤ γ * ((((Finset.range ((((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) + 1)).filter Nat.Prime).card : ℕ) : ℝ) := by
    have hg1 : γ * (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) / (3 * Real.log ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ)))
        ≤ γ * ((((Finset.range ((((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) + 1)).filter Nat.Prime).card : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hcheb3 hγ.le
    have hg2 : γ * (C₁ / 6 * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ))
        ≤ γ * (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) / (3 * Real.log ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hzdiv3 hγ.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hγC₁') hℓ₂0]
  have hTle : ((⌈(3 : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ))⌉₊ : ℕ) : ℝ) ≤ 3 * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) + 1 := by
    have h := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 3 * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ))
    exact h.le
  have hfin : ((⌈(3 : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ))⌉₊ : ℕ) : ℝ) ≤ ((((Finset.range ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) + 1)).filter (fun q₈ => q₈.Prime ∧ (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((99 : ℝ) / 100) < (q₈ : ℝ) ∧ (∀ q₉ : ℕ, q₉.Prime → q₉ ∣ ((q₈ - 1) : ℕ) → q₉ ≤ (((⌈(((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ)) : ℕ) : Prop)) : Finset ℕ)).card : ℝ) := by
    linarith
  exact_mod_cast hfin
end Carmichael
end
section
section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
end
end
section
namespace Mertens
open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    (∑ d₉ ∈ Finset.Ioc 0 ⌊(x : ℝ)⌋₊, (ArithmeticFunction.vonMangoldt d₉ : ℝ) / (d₉ : ℝ) - Real.log (x : ℝ) : ℝ)  ≥ -2 := by
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by positivity)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    (∑ d₉ ∈ Finset.Ioc 0 ⌊(x : ℝ)⌋₊, (ArithmeticFunction.vonMangoldt d₉ : ℝ) / (d₉ : ℝ) - Real.log (x : ℝ) : ℝ) ≤ log 4 + 4 := by
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]
end Mertens
end
section
namespace Carmichael
open scoped ArithmeticFunction
theorem primeRecipSum_sub_le {w z : ℕ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∑ p₉ ∈ (Finset.range ((z : ℕ) + 1)).filter Nat.Prime, (1 : ℝ) / p₉ : ℝ) - (∑ p₉ ∈ (Finset.range ((w : ℕ) + 1)).filter Nat.Prime, (1 : ℝ) / p₉ : ℝ) ≤
      (Real.log z - Real.log w + 2 * (Real.log 4 + 4)) / Real.log w := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
  have hlogw : 0 < Real.log w :=
    Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  have hsub : (Finset.range (w + 1)).filter Nat.Prime ⊆
      (Finset.range (z + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (by
      intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega)
  have hdiff : (Finset.range (z + 1)).filter Nat.Prime \
      (Finset.range (w + 1)).filter Nat.Prime = (Finset.Ioc w z).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : ¬ p < w + 1 := fun h => h3 ⟨h, h2⟩
      exact ⟨⟨by omega, by omega⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h3⟩, fun h => absurd h.1 (by omega)⟩
  have hsplit : (∑ p₉ ∈ (Finset.range ((z : ℕ) + 1)).filter Nat.Prime, (1 : ℝ) / p₉ : ℝ) - (∑ p₉ ∈ (Finset.range ((w : ℕ) + 1)).filter Nat.Prime, (1 : ℝ) / p₉ : ℝ)
      = ∑ p ∈ (Finset.Ioc w z).filter Nat.Prime, (1 : ℝ) / p := by
    rw [← Finset.sum_sdiff_eq_sub hsub, hdiff]
  have h2 : ∀ p ∈ (Finset.Ioc w z).filter Nat.Prime,
      (1 : ℝ) / p ≤ (Λ p / p) / Real.log w := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hwp, hpz⟩, hprime⟩ := hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hcast : (w : ℝ) ≤ p := by exact_mod_cast hwp.le
    have hlogp : Real.log w ≤ Real.log p := by gcongr
    rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
    have hne : Real.log w ≠ 0 := ne_of_gt hlogw
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp0
    calc (1 : ℝ) / p = (Real.log w / p) / Real.log w := by field_simp
      _ ≤ (Real.log p / p) / Real.log w := by gcongr
  have h3 : ∑ p ∈ (Finset.Ioc w z).filter Nat.Prime, Λ p / (p : ℝ)
      ≤ ∑ n ∈ Finset.Ioc w z, Λ n / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
  have h4 : ∑ n ∈ Finset.Ioc w z, Λ n / (n : ℝ)
      = (∑ n ∈ Finset.Ioc 0 z, Λ n / (n : ℝ))
        - ∑ n ∈ Finset.Ioc 0 w, Λ n / (n : ℝ) := by
    have := Finset.sum_Ioc_consecutive (fun n : ℕ => Λ n / (n : ℝ)) (Nat.zero_le w) hwz
    linarith
  have hMz := Mertens.sum_mangoldt_div_eq_log hz1
  have hMw := Mertens.sum_mangoldt_div_eq_log hw1
  simp only [Nat.floor_natCast] at hMz hMw
  obtain ⟨hMz1, hMz2⟩ := abs_le.mp hMz
  obtain ⟨hMw1, hMw2⟩ := abs_le.mp hMw
  have hbound : ∑ n ∈ Finset.Ioc w z, Λ n / (n : ℝ)
      ≤ Real.log z - Real.log w + 2 * (Real.log 4 + 4) := by
    rw [h4]; linarith
  calc (∑ p₉ ∈ (Finset.range ((z : ℕ) + 1)).filter Nat.Prime, (1 : ℝ) / p₉ : ℝ) - (∑ p₉ ∈ (Finset.range ((w : ℕ) + 1)).filter Nat.Prime, (1 : ℝ) / p₉ : ℝ)
      = ∑ p ∈ (Finset.Ioc w z).filter Nat.Prime, (1 : ℝ) / p := hsplit
    _ ≤ ∑ p ∈ (Finset.Ioc w z).filter Nat.Prime, (Λ p / p) / Real.log w :=
        Finset.sum_le_sum h2
    _ = (∑ p ∈ (Finset.Ioc w z).filter Nat.Prime, Λ p / (p : ℝ)) / Real.log w := by
        rw [Finset.sum_div]
    _ ≤ (∑ n ∈ Finset.Ioc w z, Λ n / (n : ℝ)) / Real.log w := by gcongr
    _ ≤ (Real.log z - Real.log w + 2 * (Real.log 4 + 4)) / Real.log w := by gcongr
end Carmichael
end
section
namespace Carmichael
open Filter Finset
private lemma tendsto_ell2_m6 : Tendsto (fun (n : ℕ) => (Real.log (Real.log (n : ℝ)) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
private lemma tendsto_ell3_m6 : Tendsto (fun (n : ℕ) => (Real.log (Real.log (Real.log (n : ℝ))) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_ell2_m6
private lemma tendsto_zreal_m6 (C₁ : ℝ) (h1000 : (1000 : ℝ) ≤ C₁) :
    Tendsto (fun n : ℕ => C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ tendsto_ell3_m6
  filter_upwards [tendsto_ell2_m6.eventually_ge_atTop 1,
    tendsto_ell3_m6.eventually_ge_atTop 0] with n h2 h3
  have hC : (0 : ℝ) < C₁ := by linarith
  have hCℓ₂ : C₁ * 1 ≤ C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) := mul_le_mul_of_nonneg_left h2 hC.le
  have h1 : (1 : ℝ) ≤ C₁ * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) := by linarith
  have := mul_le_mul_of_nonneg_right h1 h3
  linarith
private lemma tendsto_zcast (C₁ : ℝ) (h1000 : (1000 : ℝ) ≤ C₁) :
    Tendsto (fun n : ℕ => ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _) (tendsto_zreal_m6 C₁ h1000)
private lemma tendsto_zrpow (C₁ : ℝ) (h1000 : (1000 : ℝ) ≤ C₁) :
    Tendsto (fun n : ℕ => ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).comp (tendsto_zcast C₁ h1000)
private lemma prod_primes_squarefree (S : Finset ℕ) :
    (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    exact squarefree_one
  | @insert a s ha ih =>
    intro h
    have hap : a.Prime := h a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hap (hs p hp)).mpr fun he => ha (he ▸ hp)
    rw [Finset.prod_insert ha]
    exact (Nat.squarefree_mul hcop).mpr ⟨hap.squarefree, ih hs⟩
private lemma eventually_quad_le_exp (K : ℝ) :
    ∀ᶠ u : ℝ in atTop, K * u ^ 2 ≤ Real.exp (0.8 * u) := by
  have hcomp : Tendsto (fun u : ℝ => 0.8 * u) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  filter_upwards [hcomp.eventually
      ((Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop (2 * |K| + 1)),
    eventually_gt_atTop (0 : ℝ)] with u hu hu0
  have h2 : (0 : ℝ) < (0.8 * u) ^ 2 := by positivity
  rw [le_div_iff₀ h2] at hu
  nlinarith [hu, sq_nonneg u, abs_nonneg K, le_abs_self K,
    mul_nonneg (sub_nonneg.mpr (le_abs_self K)) (sq_nonneg u),
    mul_nonneg (abs_nonneg K) (sq_nonneg u)]
set_option maxHeartbeats 4000000 in
theorem step3_haltsE (C₁ D E : ℝ) (z₃ : ℕ)
    (hE : 0 < E) (hE2 : E ≤ 1 / 2) (h1000 : (1000 : ℝ) ≤ C₁)
    (hpigeon : ∀ x L : ℕ, z₃ < x → 1 < L → Squarefree L →
      (∀ q : ℕ, q.Prime → q ∣ L → (q : ℝ) ≤ (x : ℝ) ^ ((79 : ℝ) / 200)) →
      (∑ q ∈ L.primeFactors, (1 : ℝ) / q) ≤ 3 / 160 →
      ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ (x : ℝ) ^ ((79 : ℝ) / 100) ∧ k.Coprime L ∧
        (2 : ℝ) ^ (-D - 2) / Real.log x *
          ((L.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (x : ℝ) ^ ((21 : ℝ) / 100))).card : ℝ)
        ≤ ((L.divisors.filter (fun d => d * k + 1 ≤ x ∧ (d * k + 1).Prime)).card : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ Q ⊆ ((Finset.range ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) + 1)).filter (fun q₈ => q₈.Prime ∧ (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((99 : ℝ) / 100) < (q₈ : ℝ) ∧ (∀ q₉ : ℕ, q₉.Prime → q₉ ∣ ((q₈ - 1) : ℕ) → q₉ ≤ (((⌈(((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ)) : ℕ) : Prop)) : Finset ℕ), Q.card = (⌈(3 : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ))⌉₊ : ℕ) →
      ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) ^ ((79 : ℝ) / 100) ∧
        k.Coprime ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) ∧
        (Real.log n) ^ (1.2 : ℝ) ≤ ((((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).card : ℝ) := by
  classical
  have hC : (1000 : ℝ) ≤ C₁ := h1000
  have hc₀pos : (0 : ℝ) < (2 : ℝ) ^ (-D - 2) := Real.rpow_pos_of_pos (by norm_num) _
  filter_upwards [eventually_ge_atTop 3,
    tendsto_ell2_m6.eventually_ge_atTop 50,
    tendsto_ell2_m6.eventually_ge_atTop (z₃ : ℝ),
    tendsto_ell3_m6.eventually_ge_atTop 139,
    tendsto_ell3_m6.eventually_ge_atTop (Real.log (2 * C₁)),
    tendsto_ell3_m6.eventually_ge_atTop 11000,
    (tendsto_zrpow C₁ h1000).eventually_ge_atTop 3,
    tendsto_ell2_m6.eventually (eventually_quad_le_exp (120 / (2 : ℝ) ^ (-D - 2))),
    tendsto_ell2_m6.eventually (eventually_quad_le_exp (3 * C₁))]
    with n hn3 ha50 haz₃ hb139 hbC hb11000 hmw3 hquadD hquadC
  intro Q hQsub hQcard
  set a := (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) with hadef
  set b := (Real.log a : ℝ) with hbdef
  have hba : b = Real.log a := rfl
  have haeq : a = Real.log (Real.log (n : ℝ)) := rfl
  have hzdef : (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) = ⌈C₁ * a * b⌉₊ := rfl
  have hTdef : (⌈(3 : ℝ) * a⌉₊ : ℕ) = ⌈(3 : ℝ) * a⌉₊ := rfl
  have ha0 : (0 : ℝ) < a := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hb_le_a : b ≤ a := by
    have := Real.log_le_sub_one_of_pos ha0
    rw [hba]
    linarith
  have hzlbR : C₁ * a * b ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by
    rw [hzdef]; exact Nat.le_ceil _
  have hCa : (1000 : ℝ) * 50 ≤ C₁ * a := mul_le_mul hC ha50 (by norm_num) (by linarith)
  have hCab : (1000 : ℝ) * 50 * 139 ≤ C₁ * a * b :=
    mul_le_mul hCa hb139 (by norm_num) (le_trans (by norm_num) hCa)
  have hzposR : (0 : ℝ) < ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by linarith
  have hz1R : (1 : ℝ) < ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by linarith
  have hzubR : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ 2 * (C₁ * a * b) := by
    rw [hzdef]
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ C₁ * a * b by linarith)
    linarith
  have hCb : (1000 : ℝ) * 139 ≤ C₁ * b := mul_le_mul hC hb139 (by norm_num) (by linarith)
  have ha_le_Cab : a ≤ C₁ * a * b := by nlinarith [mul_le_mul_of_nonneg_left hCb ha0.le]
  have hlogz_lb : b ≤ Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by
    exact hba.trans_le (Real.log_le_log ha0 (le_trans ha_le_Cab hzlbR))
  have hlogz_pos : (0 : ℝ) < Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by linarith
  have hlogb_le : Real.log b ≤ b := by
    have := Real.log_le_sub_one_of_pos hb0
    linarith
  have h2C₁pos : (0 : ℝ) < 2 * C₁ := by linarith
  have hlogz_ub : Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ 3 * b := by
    calc Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ Real.log (2 * C₁ * (a * b)) := by
          apply Real.log_le_log hzposR
          calc ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ 2 * (C₁ * a * b) := hzubR
            _ = 2 * C₁ * (a * b) := by ring
      _ = Real.log (2 * C₁) + (Real.log a + Real.log b) := by
          rw [Real.log_mul (ne_of_gt h2C₁pos) (ne_of_gt (mul_pos ha0 hb0)), Real.log_mul (ne_of_gt ha0) (ne_of_gt hb0)]
      _ ≤ b + (b + b) := by
          have h2 : Real.log a = b := hba.symm
          linarith [hbC]
      _ = 3 * b := by ring
  have hT_lb : 3 * a ≤ ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) := by rw [hTdef]; exact Nat.le_ceil _
  have hT_ub : ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) ≤ 4 * a := by
    rw [hTdef]
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * a by linarith)
    linarith
  have hT1 : 1 ≤ (⌈(3 : ℝ) * a⌉₊ : ℕ) := by
    have h : (1 : ℝ) ≤ ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) := by linarith
    exact_mod_cast h
  have hQfacts : ∀ q ∈ Q, q.Prime ∧ q ≤ (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) ∧
      ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100) < (q : ℝ) := by
    intro q hq
    have hmem := hQsub hq
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    exact ⟨hmem.2.1, Nat.lt_succ_iff.mp hmem.1, hmem.2.2.1⟩
  have hQprime : ∀ q ∈ Q, q.Prime := fun q hq => (hQfacts q hq).1
  have hL2T : 2 ^ (⌈(3 : ℝ) * a⌉₊ : ℕ) ≤ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) := by
    rw [← hQcard]
    show 2 ^ Q.card ≤ ∏ q ∈ Q, q
    calc 2 ^ Q.card = ∏ _q ∈ Q, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ q ∈ Q, q := Finset.prod_le_prod' fun q hq => (hQprime q hq).two_le
  have hL1 : 1 < (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (⌈(3 : ℝ) * a⌉₊ : ℕ) := Nat.pow_le_pow_right (by norm_num) hT1
    omega
  have hLpos : 0 < (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) := by omega
  have hsqL : Squarefree ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) := prod_primes_squarefree Q hQprime
  have hPF : ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).primeFactors = Q := Nat.primeFactors_prod hQprime
  have hLzT : (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ≤ (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) ^ (⌈(3 : ℝ) * a⌉₊ : ℕ) := by
    rw [← hQcard]
    exact Finset.prod_le_pow_card Q (fun q => q) _ fun q hq => (hQfacts q hq).2.1
  have hL0R : (0 : ℝ) < ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) := by exact_mod_cast hLpos
  have hL1R : (1 : ℝ) ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) := by exact_mod_cast hLpos
  have hL2TR : (2 : ℝ) ^ (⌈(3 : ℝ) * a⌉₊ : ℕ) ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) := by exact_mod_cast hL2T
  have hx2 : 2 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) := by
    have h1 : (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) := Nat.le_self_pow (by norm_num) _
    omega
  have hxR : ((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℕ) : ℝ) = ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) ^ (5 : ℕ) := by
    show (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) = ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) ^ (5 : ℕ)
    push_cast
    ring
  have hlogx_pos : (0 : ℝ) < Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) := by
    apply Real.log_pos
    have h : (2 : ℝ) ≤ (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hx2
    linarith
  have hlogL_ub : Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) ≤ ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by
    have h1 : Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) ≤ Real.log (((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ (⌈(3 : ℝ) * a⌉₊ : ℕ)) := by
      apply Real.log_le_log hL0R
      exact_mod_cast hLzT
    rwa [Real.log_pow] at h1
  have hlogx_ub : Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) ≤ 60 * (a * b) := by
    have hlogx_eq : Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) = 5 * Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) := by
      rw [hxR, Real.log_pow]
      push_cast
      ring
    rw [hlogx_eq]
    have h1 : ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ 4 * a * (3 * b) :=
      mul_le_mul hT_ub hlogz_ub hlogz_pos.le (by linarith)
    linarith [hlogL_ub]
  set w := ⌊((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100)⌋₊ with hwdef
  have hrw_pos : (0 : ℝ) < ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100) :=
    Real.rpow_pos_of_pos hzposR _
  have hrw2 : (2 : ℝ) ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100) := by
    linarith [hmw3]
  have hwleR : (w : ℝ) ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100) := Nat.floor_le hrw_pos.le
  have hw2 : 2 ≤ w := Nat.le_floor (by exact_mod_cast hrw2)
  have hw_half : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100) / 2 ≤ (w : ℝ) := by
    have h1 := Nat.lt_floor_add_one (((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100))
    linarith
  have hz99_le_z : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100) ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hz1R.le
      (show (99 : ℝ) / 100 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hwz : w ≤ (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) := by
    have h : (w : ℝ) ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := le_trans hwleR hz99_le_z
    exact_mod_cast h
  have hlogw_lb : 197 / 200 * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ Real.log (w : ℝ) := by
    have h1 : Real.log (((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100) / 2) ≤ Real.log (w : ℝ) :=
      Real.log_le_log (div_pos hrw_pos two_pos) hw_half
    rw [Real.log_div (ne_of_gt hrw_pos) (by norm_num), Real.log_rpow hzposR] at h1
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith [hlogz_lb, hb139]
  have hlogw_pos : (0 : ℝ) < Real.log (w : ℝ) := by linarith [hlogw_lb, hlogz_pos]
  have hsum_Q : ∑ q ∈ Q, (1 : ℝ) / q ≤ 3 / 160 := by
    have hsub_ranges : (Finset.range (w + 1)).filter Nat.Prime ⊆
        (Finset.range ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) + 1)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (Nat.succ_le_succ hwz))
    have hQsub2 : Q ⊆ ((Finset.range ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) + 1)).filter Nat.Prime) \
        ((Finset.range (w + 1)).filter Nat.Prime) := by
      intro q hq
      obtain ⟨hqp, hqz, hq99⟩ := hQfacts q hq
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨by omega, hqp⟩, ?_⟩
      intro hmem
      rw [Finset.mem_filter, Finset.mem_range] at hmem
      have h1 : (q : ℝ) ≤ (w : ℝ) := by
        have h2 : q ≤ w := Nat.lt_succ_iff.mp hmem.1
        exact_mod_cast h2
      linarith [hwleR, hq99]
    have h1 : ∑ q ∈ Q, (1 : ℝ) / q ≤
        ∑ p ∈ ((Finset.range ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) + 1)).filter Nat.Prime) \
          ((Finset.range (w + 1)).filter Nat.Prime), (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hQsub2 (fun i _ _ => by positivity)
    have h2 : ∑ p ∈ ((Finset.range ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) + 1)).filter Nat.Prime) \
        ((Finset.range (w + 1)).filter Nat.Prime), (1 : ℝ) / p
        = (∑ p₉ ∈ (Finset.range ((((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ)) : ℕ) + 1)).filter Nat.Prime, (1 : ℝ) / p₉ : ℝ) - (∑ p₉ ∈ (Finset.range ((w : ℕ) + 1)).filter Nat.Prime, (1 : ℝ) / p₉ : ℝ) := by
      exact Finset.sum_sdiff_eq_sub hsub_ranges
    rw [h2] at h1
    have h3 : (∑ p₉ ∈ (Finset.range ((((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ)) : ℕ) + 1)).filter Nat.Prime, (1 : ℝ) / p₉ : ℝ) - (∑ p₉ ∈ (Finset.range ((w : ℕ) + 1)).filter Nat.Prime, (1 : ℝ) / p₉ : ℝ) ≤
        (Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) - Real.log (w : ℝ) + 2 * (Real.log 4 + 4)) /
          Real.log (w : ℝ) :=
      primeRecipSum_sub_le hw2 hwz
    have hlog4 : Real.log 4 < 1.39 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have h := Real.log_two_lt_d9
      push_cast
      linarith
    have hZ11000 : (11000 : ℝ) ≤ Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) :=
      le_trans hb11000 hlogz_lb
    have h4 : (Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) - Real.log (w : ℝ) + 2 * (Real.log 4 + 4)) /
        Real.log (w : ℝ) ≤ 3 / 160 := by
      rw [div_le_iff₀ hlogw_pos]
      linarith [hlogw_lb]
    linarith [h1, h3, h4]
  have hz₃x : z₃ < ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) := by
    have h1 : z₃ ≤ (⌈(3 : ℝ) * a⌉₊ : ℕ) := by
      have h : (z₃ : ℝ) ≤ ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) := by linarith [haz₃, ha0, hT_lb]
      exact_mod_cast h
    have h2 : (⌈(3 : ℝ) * a⌉₊ : ℕ) < 2 ^ (⌈(3 : ℝ) * a⌉₊ : ℕ) := Nat.lt_two_pow_self
    have h3 : (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) := Nat.le_self_pow (by norm_num) _
    omega
  have hxr310 : (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) ^ ((3 : ℝ) / 10) = ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [hxR, ← Real.rpow_natCast ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) 5, ← Real.rpow_mul hL0R.le]
    norm_num
  have h2Texp : ((2 : ℝ) ^ (⌈(3 : ℝ) * a⌉₊ : ℕ)) ^ ((3 : ℝ) / 2)
      = Real.exp (Real.log 2 * (((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * (3 / 2))) := by
    rw [← Real.rpow_natCast (2 : ℝ) ((⌈(3 : ℝ) * a⌉₊ : ℕ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_lb : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hzle_pow : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ)
      ≤ Real.exp (Real.log 2 * (((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * (3 / 2))) := by
    rw [← Real.exp_log hzposR]
    apply Real.exp_le_exp.mpr
    have h6 : (0.6931471803 : ℝ) * (3 * a * (3 / 2))
        ≤ Real.log 2 * (((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * (3 / 2)) :=
      mul_le_mul hlog2_lb.le (by linarith [hT_lb]) (by linarith [ha0])
        (le_trans (by norm_num) hlog2_lb.le)
    linarith [hlogz_ub, hb_le_a, ha0, h6]
  have hqbound310 : ∀ q : ℕ, q.Prime → q ∣ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) →
      (q : ℝ) ≤ (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) ^ ((3 : ℝ) / 10) := by
    intro q hqp hqd
    have hqQ : q ∈ Q := by
      rw [← hPF, Nat.mem_primeFactors]
      exact ⟨hqp, hqd, by omega⟩
    have hq_le_z : (q : ℝ) ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast (hQfacts q hqQ).2.1
    calc (q : ℝ) ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := hq_le_z
      _ ≤ Real.exp (Real.log 2 * (((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * (3 / 2))) := hzle_pow
      _ = ((2 : ℝ) ^ (⌈(3 : ℝ) * a⌉₊ : ℕ)) ^ ((3 : ℝ) / 2) := h2Texp.symm
      _ ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hL2TR (by norm_num)
      _ = (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) ^ ((3 : ℝ) / 10) := hxr310.symm
  have hx1R : (1 : ℝ) ≤ (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) := by
    have h : (1 : ℕ) ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) := by omega
    exact_mod_cast h
  have hqbound : ∀ q : ℕ, q.Prime → q ∣ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) →
      (q : ℝ) ≤ (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) ^ ((79 : ℝ) / 200) := by
    intro q hqp hqd
    calc (q : ℝ) ≤ (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) ^ ((3 : ℝ) / 10) := hqbound310 q hqp hqd
      _ ≤ (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) ^ ((79 : ℝ) / 200) :=
          Real.rpow_le_rpow_of_exponent_le hx1R (by norm_num)
  have hsumL : ∑ q ∈ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).primeFactors, (1 : ℝ) / q ≤ 3 / 160 := by
    rw [hPF]; exact hsum_Q
  obtain ⟨k, hk0, hkx, hkL, hcount⟩ :=
    hpigeon (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ)) ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) hz₃x hL1 hsqL hqbound hsumL
  refine ⟨k, hk0, hkx, hkL, ?_⟩
  have hfilter_all : ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter
      (fun d : ℕ => (d : ℝ) ≤ (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) ^ ((21 : ℝ) / 100)) = ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors := by
    apply Finset.filter_true_of_mem
    intro c hc
    have hdL : c ≤ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) := Nat.divisor_le hc
    have hx21 : (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) ^ ((21 : ℝ) / 100) = ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) ^ ((21 : ℝ) / 20) := by
      rw [hxR, ← Real.rpow_natCast ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) 5, ← Real.rpow_mul hL0R.le]
      norm_num
    have h1 : (c : ℝ) ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) := by exact_mod_cast hdL
    have h2 : ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) ^ ((21 : ℝ) / 20) := by
      nth_rewrite 1 [← Real.rpow_one ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num)
    rw [hx21]
    linarith
  have hdivcard : ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.card = 2 ^ (⌈(3 : ℝ) * a⌉₊ : ℕ) := by
    have h1 : ∀ p ∈ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).primeFactors, ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).factorization p + 1 = 2 := by
      intro p hp
      have h2 : ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).factorization p ≤ 1 := hsqL.natFactorization_le_one p
      have h3 : ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp
      omega
    calc ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.card
        = ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).primeFactors.prod (fun p => ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).factorization p + 1) :=
          Nat.card_divisors (by omega)
      _ = ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).primeFactors.prod (fun _ => 2) := Finset.prod_congr rfl h1
      _ = 2 ^ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).primeFactors.card := Finset.prod_const 2
      _ = 2 ^ (⌈(3 : ℝ) * a⌉₊ : ℕ) := by rw [hPF, hQcard]
  rw [hfilter_all, hdivcard] at hcount
  have hinj : Function.Injective (fun d : ℕ => d * k + 1) := by
    intro d₁ d₂ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_right hk0 (Nat.add_right_cancel h)
  have hpool_card : (((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).card
      = (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d => d * k + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d * k + 1).Prime ∧
          (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) < d * k + 1)).card := by
    exact Finset.card_image_of_injective _ hinj
  have hS₁subS₀ : (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d => d * k + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧
      (d * k + 1).Prime ∧ (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) < d * k + 1)) ⊆
      (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d => d * k + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d * k + 1).Prime)) := by
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, hd.2.1, hd.2.2.1⟩
  have hsdiff_sub : (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d => d * k + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧
      (d * k + 1).Prime)) \
      (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d => d * k + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧
      (d * k + 1).Prime ∧ (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) < d * k + 1)) ⊆
      Finset.range ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) + 1) := by
    intro d hd
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hd
    obtain ⟨⟨hdd, hdx, hdp⟩, hnot⟩ := hd
    have h1 : ¬ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) < d * k + 1) := fun hzlt => hnot ⟨hdd, hdx, hdp, hzlt⟩
    have h2 : d * k + 1 ≤ (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) := Nat.not_lt.mp h1
    have h3 : d ≤ d * k := Nat.le_mul_of_pos_right d hk0
    rw [Finset.mem_range]
    omega
  have hcard_split : (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d => d * k + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧
      (d * k + 1).Prime)).card ≤
      (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d => d * k + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧
      (d * k + 1).Prime ∧ (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) < d * k + 1)).card + ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) + 1) := by
    have h1 := Finset.card_le_card hsdiff_sub
    rw [Finset.card_range] at h1
    have h2 := Finset.card_sdiff_add_card_eq_card hS₁subS₀
    omega
  have hn1R : (1 : ℝ) < (n : ℝ) := by
    have h : (1 : ℕ) < n := by omega
    exact_mod_cast h
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos hn1R
  have hgoal_exp : (Real.log (n : ℝ)) ^ (1.2 : ℝ) = Real.exp (1.2 * a) := by
    rw [Real.rpow_def_of_pos hlogn_pos, ← haeq, mul_comm]
  have h2T_ge : Real.exp (2.07 * a) ≤ (2 : ℝ) ^ (⌈(3 : ℝ) * a⌉₊ : ℕ) := by
    have h1 : (2 : ℝ) ^ (⌈(3 : ℝ) * a⌉₊ : ℕ) = Real.exp (Real.log 2 * ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) ((⌈(3 : ℝ) * a⌉₊ : ℕ)), Real.rpow_def_of_pos (by norm_num)]
    rw [h1]
    apply Real.exp_le_exp.mpr
    have h6 : (0.6931471803 : ℝ) * (3 * a) ≤ Real.log 2 * ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) :=
      mul_le_mul hlog2_lb.le hT_lb (by linarith [ha0]) (le_trans (by norm_num) hlog2_lb.le)
    linarith [ha0]
  have hab_pos : (0 : ℝ) < a * b := mul_pos ha0 hb0
  have hquad87 : 120 / (2 : ℝ) ^ (-D - 2) * (a * b) ≤ Real.exp (0.87 * a) := by
    have hK0 : (0 : ℝ) ≤ 120 / (2 : ℝ) ^ (-D - 2) := by positivity
    have h1 : 120 / (2 : ℝ) ^ (-D - 2) * (a * b)
        ≤ 120 / (2 : ℝ) ^ (-D - 2) * a ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hK0
      nlinarith [hb_le_a, ha0]
    calc 120 / (2 : ℝ) ^ (-D - 2) * (a * b)
        ≤ 120 / (2 : ℝ) ^ (-D - 2) * a ^ 2 := h1
      _ ≤ Real.exp (0.8 * a) := hquadD
      _ ≤ Real.exp (0.87 * a) := Real.exp_le_exp.mpr (by linarith [ha0])
  have hzp1_exp : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) + 1 ≤ Real.exp (1.2 * a) := by
    have hC₁a_pos : (0 : ℝ) < C₁ * a := mul_pos (by linarith) ha0
    have h1a : C₁ * a * b ≤ C₁ * a * a :=
      mul_le_mul_of_nonneg_left hb_le_a hC₁a_pos.le
    have h1b : (1 : ℝ) ≤ C₁ * a * a := by nlinarith [hC, ha50]
    have h1 : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) + 1 ≤ 3 * C₁ * a ^ 2 := by
      nlinarith [hzubR, h1a, h1b]
    calc ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) + 1 ≤ 3 * C₁ * a ^ 2 := h1
      _ ≤ Real.exp (0.8 * a) := hquadC
      _ ≤ Real.exp (1.2 * a) := Real.exp_le_exp.mpr (by linarith [ha0])
  have hc₀logx_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-D - 2) / Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) :=
    div_nonneg hc₀pos.le hlogx_pos.le
  have hmain : Real.exp (1.2 * a) + (((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) + 1)
      ≤ (2 : ℝ) ^ (-D - 2) / Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) * ((2 : ℝ) ^ (⌈(3 : ℝ) * a⌉₊ : ℕ)) := by
    have h60ab_pos : (0 : ℝ) < 60 * (a * b) := by linarith [hab_pos]
    have h1 : (2 : ℝ) ^ (-D - 2) / (60 * (a * b))
        ≤ (2 : ℝ) ^ (-D - 2) / Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hc₀pos.le hlogx_pos hlogx_ub
    have h2 : (2 : ℝ) ^ (-D - 2) / (60 * (a * b)) * Real.exp (2.07 * a)
        ≤ (2 : ℝ) ^ (-D - 2) / Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) : ℝ) * ((2 : ℝ) ^ (⌈(3 : ℝ) * a⌉₊ : ℕ)) :=
      mul_le_mul h1 h2T_ge (Real.exp_nonneg _) hc₀logx_nonneg
    have h4 : Real.exp (2.07 * a) = Real.exp (0.87 * a) * Real.exp (1.2 * a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h5 : (2 : ℝ) ≤ (2 : ℝ) ^ (-D - 2) / (60 * (a * b)) * Real.exp (0.87 * a) := by
      have hc₀ne : (2 : ℝ) ^ (-D - 2) ≠ 0 := ne_of_gt hc₀pos
      have habne : a * b ≠ 0 := ne_of_gt hab_pos
      have h6 : (2 : ℝ) ^ (-D - 2) / (60 * (a * b))
          * (120 / (2 : ℝ) ^ (-D - 2) * (a * b)) = 2 := by
        field_simp
        norm_num
      have h8 : (2 : ℝ) ^ (-D - 2) / (60 * (a * b))
          * (120 / (2 : ℝ) ^ (-D - 2) * (a * b))
          ≤ (2 : ℝ) ^ (-D - 2) / (60 * (a * b)) * Real.exp (0.87 * a) :=
        mul_le_mul_of_nonneg_left hquad87 (div_nonneg hc₀pos.le h60ab_pos.le)
      linarith [h6, h8]
    have h7 : 2 * Real.exp (1.2 * a)
        ≤ (2 : ℝ) ^ (-D - 2) / (60 * (a * b)) * Real.exp (2.07 * a) := by
      rw [h4, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h5 (Real.exp_nonneg _)
    linarith [hzp1_exp, h2, h7]
  rw [hgoal_exp, hpool_card]
  have hcastT : ((2 ^ (⌈(3 : ℝ) * a⌉₊ : ℕ) : ℕ) : ℝ) = (2 : ℝ) ^ (⌈(3 : ℝ) * a⌉₊ : ℕ) := by push_cast; ring
  rw [hcastT] at hcount
  have hcast_split : ((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d => d * k + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧
      (d * k + 1).Prime)).card : ℝ) ≤
      ((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d => d * k + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧
      (d * k + 1).Prime ∧ (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) < d * k + 1)).card : ℝ)
      + (((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) + 1) := by
    exact_mod_cast hcard_split
  linarith [hcount, hmain, hcast_split]
end Carmichael
end
section
namespace Carmichael
namespace ZeroSum
open Finset
variable {G : Type*} [CommGroup G] [Fintype G]
end ZeroSum
end Carmichael
end
section
namespace Carmichael
open Filter
theorem eventually_log_sq_le_rpow {E : ℝ} (hE : 0 < E) :
    ∀ᶠ u : ℝ in atTop, (Real.log u) ^ 2 ≤ u ^ E := by
  have h := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < E / 2)).def
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with u hu hu1
  have hu0 : (0 : ℝ) ≤ u := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log u := Real.log_nonneg hu1
  have hr0 : (0 : ℝ) ≤ u ^ (E / 2) := Real.rpow_nonneg hu0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hr0, one_mul] at hu
  calc (Real.log u) ^ 2 ≤ (u ^ (E / 2)) ^ 2 := by nlinarith
    _ = u ^ E := by
        rw [← Real.rpow_natCast (u ^ (E / 2)) 2, ← Real.rpow_mul hu0]
        norm_num
end Carmichael
end
section
namespace Carmichael
open Filter Finset
private lemma pool_mem_facts {Q : Finset ℕ} {z k p : ℕ} (hp : p ∈ ((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (z : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)) :
    p.Prime ∧ z < p ∧ p ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) := by
  classical
  simp only [Finset.mem_image, Finset.mem_filter] at hp
  obtain ⟨d, ⟨-, h1, h2, h3⟩, rfl⟩ := hp
  exact ⟨h2, h3, h1⟩
private lemma pool_coprime {Q : Finset ℕ} {z k p : ℕ}
    (hQ : ∀ q ∈ Q, q ≤ z ∧ q.Prime) (hp : p ∈ ((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (z : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)) :
    p.Coprime ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) := by
  obtain ⟨hpp, hzp, -⟩ := pool_mem_facts hp
  rw [Nat.Prime.coprime_iff_not_dvd hpp]
  intro hdvd
  obtain ⟨q, hq, hpq⟩ := hpp.prime.exists_mem_finset_dvd hdvd
  have := (Nat.prime_dvd_prime_iff_eq hpp (hQ q hq).2).mp hpq
  have hqz := (hQ q hq).1
  omega
private lemma exponent_dvd_lambda {Q : Finset ℕ} (hQp : ∀ q ∈ Q, q.Prime)
    (hL : 2 ≤ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) :
    Monoid.exponent (ZMod ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)))ˣ ∣ ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) := by
  classical
  set L := (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) with hLdef
  have : NeZero L := ⟨by omega⟩
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro u
  set a := (u : ZMod L).val with ha
  have hcop : a.Coprime L := ZMod.val_coe_unit_coprime u
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h
    · exfalso
      rw [h0] at hcop
      have := (Nat.coprime_zero_left L).mp hcop
      omega
    · exact h
  have h1le : 1 ≤ a ^ ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) := Nat.one_le_pow _ _ (by omega)
  have hdvd : L ∣ a ^ ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) - 1 := by
    rw [hLdef]
    apply Finset.prod_primes_dvd
    · exact fun q hq => (hQp q hq).prime
    · intro q hq
      have : Fact (q.Prime) := ⟨hQp q hq⟩
      have hqL : q ∣ L := hLdef ▸ Finset.dvd_prod_of_mem _ hq
      have hqa : ¬ q ∣ a := by
        intro hd
        have hgcd : q ∣ Nat.gcd a L := Nat.dvd_gcd hd hqL
        rw [Nat.Coprime] at hcop
        rw [hcop] at hgcd
        exact (hQp q hq).one_lt.ne' (Nat.dvd_one.mp hgcd)
      have hane : (a : ZMod q) ≠ 0 := by
        rwa [Ne, ZMod.natCast_eq_zero_iff]
      have hfermat : (a : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hane
      obtain ⟨m, hm⟩ : (q - 1) ∣ ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) := Finset.dvd_lcm hq
      have hpow : (a : ZMod q) ^ ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) = 1 := by
        rw [hm, pow_mul, hfermat, one_pow]
      have hmod : a ^ ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) ≡ 1 [MOD q] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        exact hpow
      exact (Nat.modEq_iff_dvd' h1le).mp hmod.symm
  have hmodL : a ^ ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) ≡ 1 [MOD L] := ((Nat.modEq_iff_dvd' h1le).mpr hdvd).symm
  have hcast : ((a : ℕ) : ZMod L) = (u : ZMod L) := ZMod.natCast_rightInverse (u : ZMod L)
  have hupow : ((u : ZMod L)) ^ ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) = 1 := by
    calc (u : ZMod L) ^ ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) = ((a : ℕ) : ZMod L) ^ ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) := by rw [hcast]
      _ = ((a ^ ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℕ) : ZMod L) := by push_cast; ring
      _ = ((1 : ℕ) : ZMod L) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodL
      _ = 1 := Nat.cast_one
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact hupow
private lemma lambdaL_ne_zero {Q : Finset ℕ} (hQp : ∀ q ∈ Q, q.Prime) :
    ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) ≠ 0 := by
  classical
  rw [Finset.lcm_ne_zero_iff]
  intro q hq
  have := (hQp q hq).two_le
  omega
private lemma lambdaL_le_pow {Q : Finset ℕ} {y z : ℕ} (hz : 1 ≤ z)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≤ z ∧ (∀ q₉ : ℕ, q₉.Prime → q₉ ∣ ((q - 1) : ℕ) → q₉ ≤ (y : ℕ) : Prop)) :
    ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) ≤ z ^ (y + 1) := by
  classical
  set M : ℕ := ∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, p ^ (Nat.log p z) with hM
  have hMpos : 0 < M := Finset.prod_pos fun p hp =>
    pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hdvd : ((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) ∣ M := by
    apply Finset.lcm_dvd
    intro q hq
    obtain ⟨hqp, hqz, hsm⟩ := hQ q hq
    have hq1 : q - 1 ≠ 0 := by have := hqp.two_le; omega
    have hfact : ∏ p ∈ (q - 1).primeFactors, p ^ ((q - 1).factorization p) = q - 1 := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.prod_factorization_pow_eq_self hq1
    have hsub : (q - 1).primeFactors ⊆ (Finset.range (y + 1)).filter Nat.Prime := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      obtain ⟨hpp, hpdvd, -⟩ := hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hsm p hpp hpdvd), hpp⟩
    have hstep : (∏ p ∈ (q - 1).primeFactors, p ^ ((q - 1).factorization p)) ∣
        ∏ p ∈ (q - 1).primeFactors, p ^ (Nat.log p z) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      obtain ⟨hpp, hpdvd, -⟩ := hp
      apply pow_dvd_pow
      have hple : p ^ ((q - 1).factorization p) ≤ z :=
        le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (q - 1) p)) (by omega)
      exact (Nat.le_log_iff_pow_le hpp.one_lt (by omega)).mpr hple
    rw [← hfact, hM]
    exact hstep.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hMle : M ≤ z ^ (y + 1) := by
    calc M ≤ z ^ ((Finset.range (y + 1)).filter Nat.Prime).card :=
        Finset.prod_le_pow_card _ _ _ (fun p _ => Nat.pow_log_le_self p (by omega))
      _ ≤ z ^ (y + 1) := Nat.pow_le_pow_right hz
          (le_trans (Finset.card_filter_le _ _) (by simp))
  exact le_trans (Nat.le_of_dvd hMpos hdvd) hMle
private lemma log_Lmod_ge {Q : Finset ℕ} {z : ℕ} (hz : 1 ≤ z)
    (hQ : ∀ q ∈ Q, Real.sqrt z < (q : ℝ)) :
    (Q.card : ℝ) * (Real.log z / 2) ≤ Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) := by
  have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr (by exact_mod_cast hz)
  have hprod : (Real.sqrt z) ^ Q.card ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    calc (Real.sqrt z) ^ Q.card = ∏ _q ∈ Q, Real.sqrt z := (Finset.prod_const _).symm
      _ ≤ ∏ q ∈ Q, (q : ℝ) :=
        Finset.prod_le_prod (fun q _ => le_of_lt hsqrt_pos) (fun q hq => le_of_lt (hQ q hq))
  calc (Q.card : ℝ) * (Real.log z / 2) = (Q.card : ℝ) * Real.log (Real.sqrt z) := by
        rw [Real.log_sqrt (by positivity)]
    _ = Real.log ((Real.sqrt z) ^ Q.card) := (Real.log_pow _ _).symm
    _ ≤ Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) := Real.log_le_log (by positivity) hprod
private lemma log_Lmod_le {Q : Finset ℕ} {z : ℕ}
    (hQ : ∀ q ∈ Q, q ≤ z) (hQ1 : ∀ q ∈ Q, 1 ≤ q) :
    Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) ≤ (Q.card : ℝ) * Real.log z := by
  have hL1 : 1 ≤ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) := by
    exact Finset.one_le_prod' hQ1
  have hle : (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ≤ z ^ Q.card := by
    exact Finset.prod_le_pow_card _ _ _ hQ
  calc Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) ≤ Real.log ((z : ℝ) ^ Q.card) := by
        apply Real.log_le_log (by exact_mod_cast hL1)
        exact_mod_cast hle
    _ = (Q.card : ℝ) * Real.log z := Real.log_pow _ _
private lemma Nstar_le (Q : Finset ℕ) :
    ((⌈((((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℕ) : ℝ) * (1 + Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℕ) : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤ (((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℝ) * (1 + Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ))) + 2 := by
  have hnn : 0 ≤ (((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℝ) * (1 + Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ))) := by
    apply mul_nonneg (by positivity)
    have := Real.log_natCast_nonneg ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ))
    linarith
  have h := Nat.ceil_lt_add_one hnn
  rw [Nat.cast_add, Nat.cast_one]
  linarith
private lemma natLog_le_div {L n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (hcL : c ≤ Real.log ((L : ℝ) + 1)) :
    (Nat.log (L + 1) n : ℝ) ≤ Real.log n / c := by
  have hpow : (L + 1) ^ Nat.log (L + 1) n ≤ n := Nat.pow_log_le_self (L + 1) (by omega)
  have hpowR : ((L : ℝ) + 1) ^ Nat.log (L + 1) n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : (Nat.log (L + 1) n : ℝ) * Real.log ((L : ℝ) + 1) ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowR
  rw [le_div_iff₀ hc]
  calc (Nat.log (L + 1) n : ℝ) * c ≤ (Nat.log (L + 1) n : ℝ) * Real.log ((L : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hcL (by positivity)
    _ ≤ Real.log n := hlog
private lemma tendsto_ell2_atTop : Tendsto (fun n : ℕ => (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
private lemma tendsto_ell3_atTop : Tendsto (fun n : ℕ => (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_ell2_atTop
private lemma eventually_sq_le_exp :
    ∀ᶠ x : ℝ in atTop, 13 * x ^ 2 ≤ Real.exp (0.03 * x) := by
  filter_upwards [eventually_ge_atTop (10 ^ 8 : ℝ)] with x hx
  have hx0 : (0:ℝ) ≤ x := by linarith
  have h1 : 0.01 * x + 1 ≤ Real.exp (0.01 * x) := by
    have := Real.add_one_le_exp (0.01 * x)
    linarith
  have hsplit : Real.exp (0.03 * x) =
      Real.exp (0.01 * x) * Real.exp (0.01 * x) * Real.exp (0.01 * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h0 : (0:ℝ) ≤ 0.01 * x + 1 := by linarith
  have h2 : (0.01 * x + 1) * (0.01 * x + 1) ≤ Real.exp (0.01 * x) * Real.exp (0.01 * x) :=
    mul_le_mul h1 h1 h0 (le_trans h0 h1)
  have h3 : (0.01 * x + 1) * (0.01 * x + 1) * (0.01 * x + 1) ≤
      Real.exp (0.01 * x) * Real.exp (0.01 * x) * Real.exp (0.01 * x) :=
    mul_le_mul h2 h1 h0 (mul_nonneg (le_trans h0 h1) (le_trans h0 h1))
  rw [hsplit]
  nlinarith [h3, mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
set_option maxHeartbeats 1000000 in
private lemma star_boundE (C₁ E : ℝ) (hE : 0 < E) (hE2 : E ≤ 1 / 2)
    (h1000 : (1000 : ℝ) ≤ C₁) :
    ∀ᶠ n : ℕ in atTop,
      (Real.exp ((Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ)) / (1.5 * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) * (Real.log (Real.log (Real.log ((n : ℕ) : ℝ))) : ℝ)) + 1) *
          (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℝ) ^ ((⌈(((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1) *
            (1 + ((⌈(3 : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ))⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ))) + 2)
        ≤ Real.exp (1.2 * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ)) := by
  have hE4 : (0:ℝ) < E / 4 := by linarith
  have h3E4 : (0:ℝ) < 3 * E / 4 := by linarith
  have h1E4 : (0:ℝ) < 1 - E / 4 := by linarith
  filter_upwards [tendsto_ell2_atTop.eventually_ge_atTop 50,
    tendsto_ell3_atTop.eventually_ge_atTop 1,
    tendsto_ell3_atTop.eventually_ge_atTop (Real.log (2 * C₁)),
    tendsto_ell2_atTop.eventually (eventually_log_sq_le_rpow hE4),
    ((tendsto_rpow_atTop h3E4).comp
      tendsto_ell2_atTop).eventually_ge_atTop (1200 * C₁),
    ((tendsto_rpow_atTop h1E4).comp
      tendsto_ell2_atTop).eventually_ge_atTop 1200,
    tendsto_ell2_atTop.eventually eventually_sq_le_exp] with n ha50 hb1 hbC hbsq' h34' h14' hsq'
  set a := (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) with hadef
  set b := (Real.log a : ℝ) with hbdef
  have hba : b = Real.log a := rfl
  have hbsq : b ^ 2 ≤ a ^ (E / 4) := by rw [hba]; exact hbsq'
  have h34 : 1200 * C₁ ≤ a ^ (3 * E / 4) := h34'
  have h14 : (1200:ℝ) ≤ a ^ (1 - E / 4) := h14'
  have hsq : 13 * a ^ 2 ≤ Real.exp (0.03 * a) := hsq'
  have hzdef : (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) = ⌈C₁ * a * b⌉₊ := rfl
  have hTdef : (⌈(3 : ℝ) * a⌉₊ : ℕ) = ⌈(3:ℝ) * a⌉₊ := rfl
  have hydef : (⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) = ⌈((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((1:ℝ) - E)⌉₊ := rfl
  clear_value a b
  have ha0 : (0:ℝ) < a := by linarith
  have hb0 : (0:ℝ) < b := by linarith
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hCa : (1000:ℝ) * 50 ≤ C₁ * a := mul_le_mul h1000 ha50 (by norm_num) (by linarith)
  have hCab : (1000:ℝ) * 50 * 1 ≤ C₁ * a * b :=
    mul_le_mul hCa hb1 (by norm_num) (le_trans (by norm_num) hCa)
  have hzlow : C₁ * a * b ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by
    rw [hzdef]
    exact Nat.le_ceil _
  have hzpos : (0:ℝ) < ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le (by linarith) hzlow
  have hzup : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ 2 * (C₁ * a * b) := by
    rw [hzdef]
    have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ C₁ * a * b by linarith)
    linarith
  have hCb : (1000:ℝ) * 1 ≤ C₁ * b := mul_le_mul h1000 hb1 (by norm_num) (by linarith)
  have ha_le_Cab : a ≤ C₁ * a * b := by nlinarith [hCb, ha0]
  have hlogz_low : b ≤ Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by
    exact hba.trans_le (Real.log_le_log ha0 (le_trans ha_le_Cab hzlow))
  have hlogz_pos : 0 < Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le hb0 hlogz_low
  have hlogz_up : Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ 3 * b := by
    calc Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ Real.log (2 * C₁ * (a * b)) := by
          apply Real.log_le_log hzpos
          calc ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ 2 * (C₁ * a * b) := hzup
            _ = 2 * C₁ * (a * b) := by ring
      _ = Real.log (2 * C₁) + (Real.log a + Real.log b) := by
          rw [Real.log_mul (ne_of_gt (show (0:ℝ) < 2 * C₁ by linarith))
              (ne_of_gt (mul_pos ha0 hb0)), Real.log_mul (ne_of_gt ha0) (ne_of_gt hb0)]
      _ ≤ b + (b + b) := by
          have h2 : Real.log a = b := hba.symm
          have hlogb : Real.log b ≤ b := by
            have := Real.log_le_sub_one_of_pos hb0
            linarith
          linarith
      _ = 3 * b := by ring
  have hT_low : 3 * a ≤ ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) := by
    rw [hTdef]
    exact Nat.le_ceil _
  have hT_up : ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) ≤ 4 * a := by
    rw [hTdef]
    have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 3 * a by linarith)
    linarith
  have hy_up : ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) : ℝ) ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((1:ℝ) - E) + 1 := by
    rw [hydef]
    exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hzpos.le _)).le
  have hz1E : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((1:ℝ) - E) ≤ 2 * C₁ * (a ^ ((1:ℝ) - E) * b) := by
    have hz2 : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ 2 * C₁ * (a * b) := by linarith
    have hb1E : b ^ ((1:ℝ) - E) ≤ b := by
      calc b ^ ((1:ℝ) - E) ≤ b ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
        _ = b := Real.rpow_one b
    have hC1E : (2 * C₁) ^ ((1:ℝ) - E) ≤ 2 * C₁ := by
      calc (2 * C₁) ^ ((1:ℝ) - E) ≤ (2 * C₁) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 2 * C₁ := Real.rpow_one _
    calc ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((1:ℝ) - E)
        ≤ (2 * C₁ * (a * b)) ^ ((1:ℝ) - E) :=
          Real.rpow_le_rpow hzpos.le hz2 (by linarith)
      _ = (2 * C₁) ^ ((1:ℝ) - E) * (a ^ ((1:ℝ) - E) * b ^ ((1:ℝ) - E)) := by
          rw [Real.mul_rpow (by linarith) (mul_nonneg ha0.le hb0.le), Real.mul_rpow ha0.le hb0.le]
      _ ≤ 2 * C₁ * (a ^ ((1:ℝ) - E) * b) := by
          have h1 : a ^ ((1:ℝ) - E) * b ^ ((1:ℝ) - E) ≤ a ^ ((1:ℝ) - E) * b :=
            mul_le_mul_of_nonneg_left hb1E (Real.rpow_nonneg ha0.le _)
          have h2 : (0:ℝ) ≤ a ^ ((1:ℝ) - E) * b :=
            mul_nonneg (Real.rpow_nonneg ha0.le _) hb0.le
          have h3 : (0:ℝ) ≤ (2 * C₁) ^ ((1:ℝ) - E) := Real.rpow_nonneg (by linarith) _
          calc (2 * C₁) ^ ((1:ℝ) - E) * (a ^ ((1:ℝ) - E) * b ^ ((1:ℝ) - E))
              ≤ (2 * C₁) ^ ((1:ℝ) - E) * (a ^ ((1:ℝ) - E) * b) :=
                mul_le_mul_of_nonneg_left h1 h3
            _ ≤ 2 * C₁ * (a ^ ((1:ℝ) - E) * b) :=
                mul_le_mul_of_nonneg_right hC1E h2
  have hsum1 : a ^ ((1:ℝ) - E) * a ^ (E / 4) = a ^ (1 - 3 * E / 4) := by
    rw [← Real.rpow_add ha0]
    congr 1
    ring
  have hsplit1 : a ^ (3 * E / 4) * a ^ (1 - 3 * E / 4) = a := by
    rw [← Real.rpow_add ha0, show 3 * E / 4 + (1 - 3 * E / 4) = (1:ℝ) by ring, Real.rpow_one]
  have hsplit2 : a ^ (1 - E / 4) * a ^ (E / 4) = a := by
    rw [← Real.rpow_add ha0, show 1 - E / 4 + E / 4 = (1:ℝ) by ring, Real.rpow_one]
  have hb2 : b ≤ b ^ 2 := by nlinarith
  have hterm1 : 6 * C₁ * (a ^ ((1:ℝ) - E) * b ^ 2) ≤ 0.005 * a := by
    have ht1 : a ^ ((1:ℝ) - E) * b ^ 2 ≤ a ^ ((1:ℝ) - E) * a ^ (E / 4) :=
      mul_le_mul_of_nonneg_left hbsq (Real.rpow_nonneg ha0.le _)
    have h6C : 6 * C₁ ≤ 0.005 * a ^ (3 * E / 4) := by linarith
    calc 6 * C₁ * (a ^ ((1:ℝ) - E) * b ^ 2)
        ≤ 6 * C₁ * (a ^ ((1:ℝ) - E) * a ^ (E / 4)) :=
          mul_le_mul_of_nonneg_left ht1 (by linarith)
      _ = 6 * C₁ * a ^ (1 - 3 * E / 4) := by rw [hsum1]
      _ ≤ (0.005 * a ^ (3 * E / 4)) * a ^ (1 - 3 * E / 4) :=
          mul_le_mul_of_nonneg_right h6C (Real.rpow_nonneg ha0.le _)
      _ = 0.005 * a := by rw [mul_assoc, hsplit1]
  have hterm2 : 6 * b ≤ 0.005 * a := by
    have hbE : b ≤ a ^ (E / 4) := le_trans hb2 hbsq
    have h6 : (6:ℝ) ≤ 0.005 * a ^ (1 - E / 4) := by linarith
    calc 6 * b ≤ 6 * a ^ (E / 4) := by linarith
      _ ≤ (0.005 * a ^ (1 - E / 4)) * a ^ (E / 4) :=
          mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg ha0.le _)
      _ = 0.005 * a := by rw [mul_assoc, hsplit2]
  have hkey : (((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) : ℝ) + 1) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ 0.01 * a := by
    have h1 : ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) : ℝ) + 1 ≤ 2 * C₁ * (a ^ ((1:ℝ) - E) * b) + 2 := by
      linarith
    have hnnB : (0:ℝ) ≤ 2 * C₁ * (a ^ ((1:ℝ) - E) * b) + 2 := by
      have h : (0:ℝ) ≤ 2 * C₁ * (a ^ ((1:ℝ) - E) * b) :=
        mul_nonneg (show (0:ℝ) ≤ 2 * C₁ by linarith)
          (mul_nonneg (Real.rpow_nonneg ha0.le ((1:ℝ) - E)) hb0.le)
      linarith
    have h2 : (((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) : ℝ) + 1) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤
        (2 * C₁ * (a ^ ((1:ℝ) - E) * b) + 2) * (3 * b) :=
      mul_le_mul h1 hlogz_up hlogz_pos.le hnnB
    have hexpand : (2 * C₁ * (a ^ ((1:ℝ) - E) * b) + 2) * (3 * b) =
        6 * C₁ * (a ^ ((1:ℝ) - E) * b ^ 2) + 6 * b := by ring
    calc (((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) : ℝ) + 1) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ)
        ≤ (2 * C₁ * (a ^ ((1:ℝ) - E) * b) + 2) * (3 * b) := h2
      _ = 6 * C₁ * (a ^ ((1:ℝ) - E) * b ^ 2) + 6 * b := hexpand
      _ ≤ 0.005 * a + 0.005 * a := by linarith
      _ = 0.01 * a := by ring
  have hb_le_a : b ≤ a := by
    rw [hba]
    have := Real.log_le_sub_one_of_pos ha0
    linarith
  have hTlogz : ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ 4 * a * (3 * b) :=
    mul_le_mul hT_up hlogz_up hlogz_pos.le (by linarith)
  have hone_plus : 1 + ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ 13 * a ^ 2 := by
    nlinarith [hTlogz, mul_le_mul_of_nonneg_left hb_le_a ha0.le, ha50]
  have hfac_nn : (0:ℝ) ≤ 1 + ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by
    have := mul_nonneg (Nat.cast_nonneg ((⌈(3 : ℝ) * a⌉₊ : ℕ)) : (0:ℝ) ≤ ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ)) hlogz_pos.le
    linarith
  have hzy_exp : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1) =
      Real.exp ((((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1 : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1), Real.rpow_def_of_pos hzpos, mul_comm]
  have hzy_le : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1) ≤ Real.exp (0.01 * a) := by
    rw [hzy_exp]
    apply Real.exp_le_exp.mpr
    push_cast
    exact hkey
  have hP2 : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1) *
      (1 + ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ)) + 2 ≤ Real.exp (0.1 * a) := by
    have hfac_le : 1 + ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ≤ Real.exp (0.03 * a) :=
      le_trans hone_plus hsq
    have hmul : ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1) *
        (1 + ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ)) ≤
        Real.exp (0.01 * a) * Real.exp (0.03 * a) :=
      mul_le_mul hzy_le hfac_le hfac_nn (Real.exp_nonneg _)
    have hexp_sum : Real.exp (0.01 * a) * Real.exp (0.03 * a) = Real.exp (0.04 * a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_sum] at hmul
    have h6 : Real.exp (0.1 * a) = Real.exp (0.04 * a) * Real.exp (0.06 * a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h7 : (4:ℝ) ≤ Real.exp (0.06 * a) := by
      have := Real.add_one_le_exp (0.06 * a)
      linarith
    have h8 : (1:ℝ) ≤ Real.exp (0.04 * a) := Real.one_le_exp (by linarith)
    have h9 : Real.exp (0.04 * a) * 4 ≤ Real.exp (0.04 * a) * Real.exp (0.06 * a) :=
      mul_le_mul_of_nonneg_left h7 (Real.exp_nonneg _)
    rw [h6]
    linarith
  have hab50 : (50:ℝ) * 1 ≤ a * b := mul_le_mul ha50 hb1 zero_le_one (by linarith)
  have hP1 : Real.exp a / (1.5 * a * b) + 1 ≤ Real.exp (1.1 * a) := by
    have hd1 : (1:ℝ) ≤ 1.5 * a * b := by nlinarith [hab50]
    have hdiv : Real.exp a / (1.5 * a * b) ≤ Real.exp a :=
      div_le_self (Real.exp_nonneg a) hd1
    have hsplit : Real.exp (1.1 * a) = Real.exp (0.1 * a) * Real.exp a := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : (2:ℝ) ≤ Real.exp (0.1 * a) := by
      have := Real.add_one_le_exp (0.1 * a)
      linarith
    have h1e : (1:ℝ) ≤ Real.exp a := Real.one_le_exp (by linarith)
    have h9 : 2 * Real.exp a ≤ Real.exp (0.1 * a) * Real.exp a :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg a)
    rw [hsplit]
    linarith
  have hP1nn : (0:ℝ) ≤ Real.exp a / (1.5 * a * b) + 1 := by
    have h1 : (0:ℝ) ≤ 1.5 * a * b := by nlinarith [hab50]
    have := div_nonneg (Real.exp_nonneg a) h1
    linarith
  have hP2nn : (0:ℝ) ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1) *
      (1 + ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ)) + 2 := by
    have := mul_nonneg (pow_nonneg hzpos.le ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1)) hfac_nn
    linarith
  calc (Real.exp a / (1.5 * a * b) + 1) *
      (((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1) *
        (1 + ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ)) + 2)
      ≤ Real.exp (1.1 * a) * Real.exp (0.1 * a) :=
        mul_le_mul hP1 hP2 hP2nn (Real.exp_nonneg _)
    _ = Real.exp (1.2 * a) := by
        rw [← Real.exp_add]
        congr 1
        ring
end Carmichael
end
namespace Carmichael
open Filter
set_option maxHeartbeats 800000 in
theorem pool_ge_NstarE (C₁ E : ℝ) (hE : 0 < E) (hE2 : E ≤ 1 / 2)
    (h1000 : (1000 : ℝ) ≤ C₁) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ Q ⊆ ((Finset.range ((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) + 1)).filter (fun q₈ => q₈.Prime ∧ (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((99 : ℝ) / 100) < (q₈ : ℝ) ∧ (∀ q₉ : ℕ, q₉.Prime → q₉ ∣ ((q₈ - 1) : ℕ) → q₉ ≤ (((⌈(((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ)) : ℕ) : Prop)) : Finset ℕ), Q.card = (⌈(3 : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ))⌉₊ : ℕ) →
      ∀ k : ℕ, 0 < k → k.Coprime ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) →
      (Real.log n) ^ (1.2 : ℝ) ≤ ((((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).card : ℝ) →
      (⌈((((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℕ) : ℝ) * (1 + Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℕ) : ℝ))⌉₊ + 1 : ℕ) ≤ (((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈(C₁ : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).card := by
  classical
  filter_upwards [eventually_ge_atTop 2,
    tendsto_ell2_atTop.eventually_ge_atTop 50,
    tendsto_ell3_atTop.eventually_ge_atTop 1,
    star_boundE C₁ E hE hE2 h1000] with n hn2 ha50 hb1 hstar
  intro Q hQsub hQcard k hk hkcop hpool
  set a := (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) with hadef
  set b := (Real.log a : ℝ) with hbdef
  have hba : b = Real.log a := rfl
  have hzdef : (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) = ⌈C₁ * a * b⌉₊ := rfl
  have hTdef : (⌈(3 : ℝ) * a⌉₊ : ℕ) = ⌈(3:ℝ) * a⌉₊ := rfl
  clear_value a b
  have ha0 : (0:ℝ) < a := by linarith
  have hb0 : (0:ℝ) < b := by linarith
  have hCa : (1000:ℝ) * 50 ≤ C₁ * a := mul_le_mul h1000 ha50 (by norm_num) (by linarith)
  have hCab : (1000:ℝ) * 50 * 1 ≤ C₁ * a * b :=
    mul_le_mul hCa hb1 (by norm_num) (le_trans (by norm_num) hCa)
  have hz_real : C₁ * a * b ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by
    rw [hzdef]
    exact Nat.le_ceil _
  have hz1 : 1 ≤ (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) := by
    have h : (1:ℝ) ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := le_trans (by linarith) hz_real
    exact_mod_cast h
  have hCb : (1000:ℝ) * 1 ≤ C₁ * b := mul_le_mul h1000 hb1 (by norm_num) (by linarith)
  have ha_le_Cab : a ≤ C₁ * a * b := by nlinarith [hCb, ha0]
  have hlogz_low : b ≤ Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by
    exact hba.trans_le (Real.log_le_log ha0 (le_trans ha_le_Cab hz_real))
  have hT3a : 3 * a ≤ ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) := by
    rw [hTdef]
    exact Nat.le_ceil _
  have hT1 : 1 ≤ (⌈(3 : ℝ) * a⌉₊ : ℕ) := by
    have h : (1:ℝ) ≤ ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) := by linarith
    exact_mod_cast h
  have hQfacts : ∀ q ∈ Q, q.Prime ∧ q ≤ (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) ∧
      Real.sqrt ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ)) < (q : ℝ) ∧ (∀ q₉ : ℕ, q₉.Prime → q₉ ∣ ((q - 1) : ℕ) → q₉ ≤ (((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ)) : ℕ) : Prop) := by
    intro q hq
    have hmem := hQsub hq
    rw [Finset.mem_filter, Finset.mem_range] at hmem
    have hz2 : 1 ≤ (⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) := by
      have := hmem.2.1.two_le
      have := hmem.1
      omega
    have h1z : (1 : ℝ) ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) := by exact_mod_cast hz2
    refine ⟨hmem.2.1, by omega, ?_, hmem.2.2.2⟩
    calc Real.sqrt ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ)
        = ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
      _ ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((99 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le h1z (by norm_num)
      _ < (q : ℝ) := hmem.2.2.1
  have hQprime : ∀ q ∈ Q, q.Prime := fun q hq => (hQfacts q hq).1
  have hQne : Q.Nonempty := Finset.card_pos.mp (by rw [hQcard]; omega)
  have hL2 : 2 ≤ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) := by
    obtain ⟨q₀, hq₀⟩ := hQne
    calc 2 ≤ q₀ := (hQprime q₀ hq₀).two_le
      _ ≤ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) := by
        exact Finset.single_le_prod' (f := fun q => q)
          (fun q hq => (hQprime q hq).one_lt.le) hq₀
  have hLpos : (0:ℝ) < ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) := by
    have : (2:ℝ) ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) := by exact_mod_cast hL2
    linarith
  have hlogL_ge : 1.5 * a * b ≤ Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) := by
    have h := log_Lmod_ge hz1 (fun q hq => (hQfacts q hq).2.2.1)
    rw [hQcard] at h
    calc 1.5 * a * b = (3 * a) * (b / 2) := by ring
      _ ≤ ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * (Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ)) / 2) := by
        apply mul_le_mul hT3a (by linarith) (by linarith) (by positivity)
      _ ≤ Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) := h
  have hcpos : (0:ℝ) < 1.5 * a * b := by nlinarith
  have hlogL1_ge : 1.5 * a * b ≤ Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℝ) + 1) :=
    le_trans hlogL_ge (Real.log_le_log hLpos (by linarith))
  have hlam_le : (((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℝ) ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1) := by
    have h := lambdaL_le_pow hz1
      (fun q hq => ⟨(hQfacts q hq).1, (hQfacts q hq).2.1, (hQfacts q hq).2.2.2⟩)
    exact_mod_cast h
  have hlogL_le : Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) ≤ ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ)) := by
    have h := log_Lmod_le (fun q hq => (hQfacts q hq).2.1)
      (fun q hq => (hQprime q hq).one_lt.le)
    rwa [hQcard] at h
  have hNstar_le : ((⌈((((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℕ) : ℝ) * (1 + Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℕ) : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤ ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1) *
      (1 + ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ))) + 2 := by
    refine le_trans (Nstar_le Q) ?_
    have h0 : (0:ℝ) ≤ 1 + Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)) := by
      have := Real.log_natCast_nonneg ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ))
      linarith
    have h1 : (((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℝ) * (1 + Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ))) ≤
        ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1) *
          (1 + ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ))) :=
      mul_le_mul hlam_le (by linarith) h0 (by positivity)
    linarith
  have hn1 : 1 ≤ n := by omega
  have hlogn_pos : (0:ℝ) < Real.log n := by
    apply Real.log_pos
    have h : 1 < n := by omega
    exact_mod_cast h
  have hexp_a : Real.exp a = Real.log n := by
    rw [hadef]
    exact Real.exp_log hlogn_pos
  have hrpow : (Real.log n) ^ (1.2:ℝ) = Real.exp (1.2 * a) := by
    rw [Real.rpow_def_of_pos hlogn_pos, hadef]
    congr 1
    ring
  have hrle : (Nat.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) + 1) n : ℝ) ≤ Real.exp a / (1.5 * a * b) := by
    have h := natLog_le_div hn1 hcpos hlogL1_ge
    rwa [← hexp_a] at h
  have hbudget : (Nat.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) + 1) n + 1) * (⌈((((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℕ) : ℝ) * (1 + Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℕ) : ℝ))⌉₊ + 1 : ℕ) ≤ (((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).card := by
    have hP1nn : (0:ℝ) ≤ Real.exp a / (1.5 * a * b) + 1 := by
      have := div_nonneg (Real.exp_nonneg a) hcpos.le
      linarith
    have hcast : (((Nat.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) + 1) n + 1) * (⌈((((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℕ) : ℝ) * (1 + Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℕ) : ℝ))⌉₊ + 1 : ℕ) : ℕ) : ℝ) ≤
        ((((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).card : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_add (Nat.log _ _) 1, Nat.cast_one]
      calc ((Nat.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) + 1) n : ℝ) + 1) * ((⌈((((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℕ) : ℝ) * (1 + Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℕ) : ℝ))⌉₊ + 1 : ℕ) : ℝ)
          ≤ (Real.exp a / (1.5 * a * b) + 1) *
            (((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℝ) ^ ((⌈(((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) - (E : ℝ))⌉₊ : ℕ) + 1) *
              (1 + ((⌈(3 : ℝ) * a⌉₊ : ℕ) : ℝ) * Real.log ((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ))) + 2) :=
            mul_le_mul (by linarith) hNstar_le (Nat.cast_nonneg _) hP1nn
        _ ≤ Real.exp (1.2 * a) := hstar
        _ = (Real.log n) ^ (1.2:ℝ) := hrpow.symm
        _ ≤ ((((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈(C₁ : ℝ) * a * b⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).card : ℝ) := hpool
    exact_mod_cast hcast
  exact le_trans (Nat.le_mul_of_pos_left ((⌈((((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℕ) : ℝ) * (1 + Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℕ) : ℝ))⌉₊ + 1 : ℕ)) (Nat.succ_pos _)) hbudget
end Carmichael
namespace Carmichael
open Filter
lemma vebk_bound_le {L lam : ℕ} (hL : 2 ≤ L) (hexp : Monoid.exponent (ZMod L)ˣ ∣ lam)
    (hlam : lam ≠ 0) (c : ℝ) (hc : (lam : ℝ) * (1 + Real.log L) ≤ c) (hc0 : 0 ≤ c) :
    (Monoid.exponent (ZMod L)ˣ : ℝ) *
        (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤ c := by
  have : NeZero L := ⟨by omega⟩
  have hexp_ne : Monoid.exponent (ZMod L)ˣ ≠ 0 := by
    intro h0
    rw [h0] at hexp
    exact hlam (Nat.eq_zero_of_zero_dvd hexp)
  have hexp_pos : (0 : ℝ) < (Monoid.exponent (ZMod L)ˣ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hexp_ne
  have hexp_le : Monoid.exponent (ZMod L)ˣ ≤ lam := Nat.le_of_dvd (Nat.pos_of_ne_zero hlam) hexp
  have hcard_le : Nat.card (ZMod L)ˣ ≤ L := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact Nat.totient_le L
  have hcard_pos : 0 < Nat.card (ZMod L)ˣ := Nat.card_pos
  by_cases h0 : 0 ≤ 1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))
  · have hlog : Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))
        ≤ Real.log L := by
      apply Real.log_le_log (by positivity)
      calc (Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ)
          ≤ (Nat.card (ZMod L)ˣ : ℝ) := by
            apply div_le_self (by positivity)
            exact_mod_cast Nat.pos_of_ne_zero hexp_ne
        _ ≤ (L : ℝ) := by exact_mod_cast hcard_le
    calc (Monoid.exponent (ZMod L)ˣ : ℝ) *
          (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ)))
        ≤ (lam : ℝ) *
          (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ h0
          exact_mod_cast hexp_le
      _ ≤ (lam : ℝ) * (1 + Real.log L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ c := hc
  · have h0' := lt_of_not_ge h0
    have : (Monoid.exponent (ZMod L)ˣ : ℝ) *
        (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ))) < 0 :=
      mul_neg_of_pos_of_neg hexp_pos h0'
    linarith
open Classical in
theorem prime_production
    (hpig : ∃ D : ℝ, ∃ z₃ : ℕ, ∀ x L : ℕ, z₃ < x → 1 < L → Squarefree L →
      (∀ q : ℕ, q.Prime → q ∣ L → (q : ℝ) ≤ (x : ℝ) ^ ((79 : ℝ) / 200)) →
      (∑ q ∈ L.primeFactors, (1 : ℝ) / q) ≤ 3 / 160 →
      ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ (x : ℝ) ^ ((79 : ℝ) / 100) ∧ k.Coprime L ∧
        (2 : ℝ) ^ (-D - 2) / Real.log x *
          ((L.divisors.filter (fun d : ℕ => (d : ℝ) ≤ (x : ℝ) ^ ((21 : ℝ) / 100))).card : ℝ)
        ≤ ((L.divisors.filter (fun d => d * k + 1 ≤ x ∧ (d * k + 1).Prime)).card : ℝ))
    (hsm : ∃ E : ℝ, 0 < E ∧ E ≤ 1 / 2 ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ x₁ : ℕ, ∀ x : ℕ, x₁ ≤ x →
      γ * (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) ≤
        (((Finset.range (x + 1)).filter (fun p => p.Prime ∧
          ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) - E))).card : ℝ)) :
    ∀ M : ℕ, ∃ k L : ℕ, M < L ∧ Nat.Coprime k L ∧ ∃ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ ¬ p ∣ k * L ∧ k ∣ p - 1 ∧ (p - 1) ∣ k * L ∧ ¬ L ∣ p - 1) ∧
      (Monoid.exponent (ZMod L)ˣ : ℝ) *
          (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ)))
        ≤ (T.card : ℝ) := by
  classical
  obtain ⟨E, hE, hE2, γ, hγ, x₁, hx₁⟩ := hsm
  obtain ⟨D, z₃, hD⟩ := hpig
  have h1000 : (1000 : ℝ) ≤ max (48 / γ) 1000 := le_max_right _ _
  have h48 : (48 : ℝ) ≤ max (48 / γ) 1000 * γ := by
    have h := le_max_left (48 / γ) 1000
    have := (div_le_iff₀ hγ).1 h
    linarith
  intro M
  have hTev : ∀ᶠ n : ℕ in atTop, M < (⌈(3 : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ))⌉₊ : ℕ) := by
    have ht : Tendsto (fun n : ℕ => (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually_ge_atTop ((M : ℝ) + 1)] with n hn
    have h1 : (3 : ℝ) * (Real.log (Real.log ((n : ℕ) : ℝ)) : ℝ) ≤ ((⌈(3 : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ))⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have h2 : (M : ℝ) < ((⌈(3 : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ))⌉₊ : ℕ) : ℝ) := by linarith
    exact_mod_cast h2
  obtain ⟨n, h2, h3, h4, hTn⟩ :=
    ((step2_succeedsE _ γ E x₁ hE hE2 hγ h48 h1000 hx₁).and
      ((step3_haltsE _ D E z₃ hE hE2 h1000 hD).and
        ((pool_ge_NstarE _ E hE hE2 h1000).and hTev))).exists
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq h2
  obtain ⟨k, hk, -, hkL, hpool⟩ := h3 Q hQsub hQcard
  have hN := h4 Q hQsub hQcard k hk hkL hpool
  have hQfacts : ∀ q ∈ Q, q ≤ (⌈((max (48 / γ) 1000) : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ) ∧ q.Prime := by
    intro q hq
    have hmem := hQsub hq
    rw [Finset.mem_filter, Finset.mem_range] at hmem
    exact ⟨by omega, hmem.2.1⟩
  have hQprime : ∀ q ∈ Q, q.Prime := fun q hq => (hQfacts q hq).2
  have hL2T : 2 ^ Q.card ≤ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => (hQprime q hq).two_le)
  have hcardlt : Q.card < 2 ^ Q.card := Nat.lt_two_pow_self
  have hML : M < (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) := by omega
  have hL2 : 2 ≤ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) := by
    have : 2 ^ 1 ≤ 2 ^ Q.card := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨k, (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ), hML, hkL,
    (((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈((max (48 / γ) 1000) : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).filter (fun p => ¬ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ∣ p - 1), ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpP, hnot⟩ := hp
    have hcop := pool_coprime hQfacts hpP
    simp only [Finset.mem_image, Finset.mem_filter] at hpP
    obtain ⟨d, ⟨hdL, -, hpr, -⟩, rfl⟩ := hpP
    have hd : d ∣ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) := Nat.dvd_of_mem_divisors hdL
    refine ⟨hpr, ?_, ?_, ?_, hnot⟩
    · intro hdiv
      rcases (Nat.Prime.dvd_mul hpr).1 hdiv with h | h
      · rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0
          simp at hpr
        · have hle := Nat.le_of_dvd hk h
          have : k < d * k + 1 := by nlinarith
          omega
      · exact (Nat.Prime.coprime_iff_not_dvd hpr).1 hcop h
    · rw [Nat.add_sub_cancel]
      exact dvd_mul_left k d
    · rw [Nat.add_sub_cancel, mul_comm d k]
      exact Nat.mul_dvd_mul_left k hd
  · have hkey : ∀ x ∈ (((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈((max (48 / γ) 1000) : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).filter
        (fun p => (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ∣ p - 1), x = (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) * k + 1 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxP, hLx⟩ := hx
      simp only [Finset.mem_image, Finset.mem_filter] at hxP
      obtain ⟨d, ⟨hdL, -, -, -⟩, rfl⟩ := hxP
      have hd : d ∣ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) := Nat.dvd_of_mem_divisors hdL
      rw [Nat.add_sub_cancel] at hLx
      have hLd : (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ∣ d := Nat.Coprime.dvd_of_dvd_mul_right hkL.symm hLx
      rw [Nat.dvd_antisymm hd hLd]
    have hbad : ((((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈((max (48 / γ) 1000) : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).filter
        (fun p => (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ∣ p - 1)).card ≤ 1 := by
      apply Finset.card_le_one.2
      intro a ha b hb
      rw [hkey a ha, hkey b hb]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := ((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈((max (48 / γ) 1000) : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)) (fun p => (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ∣ p - 1)
    have hT : (⌈((((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℕ) : ℝ) * (1 + Real.log (((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) : ℕ) : ℝ))⌉₊ + 1 : ℕ) ≤ ((((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈((max (48 / γ) 1000) : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).filter
        (fun p => ¬ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ∣ p - 1)).card + 1 := by omega
    have hceil : (((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℝ) * (1 + Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ))) ≤
        (((((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈((max (48 / γ) 1000) : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).filter
          (fun p => ¬ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ∣ p - 1)).card : ℝ) := by
      have h1 : (((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℝ) * (1 + Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ))) ≤
          (⌈(((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℝ) * (1 + Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)))⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈(((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℝ) * (1 + Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)))⌉₊ ≤
          ((((((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)).divisors.filter (fun d₉ => d₉ * (k : ℕ) + 1 ≤ ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ^ 5 : ℕ) ∧ (d₉ * (k : ℕ) + 1).Prime ∧ (((⌈((max (48 / γ) 1000) : ℝ) * Real.log (Real.log ((n : ℕ) : ℝ)) * Real.log (Real.log (Real.log ((n : ℕ) : ℝ)))⌉₊ : ℕ)) : ℕ) < d₉ * (k : ℕ) + 1)).image (fun d₉ => d₉ * (k : ℕ) + 1) : Finset ℕ)).filter
            (fun p => ¬ (∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ) ∣ p - 1)).card := by
        have := hT
        omega
      calc (((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℝ) * (1 + Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)))
          ≤ (⌈(((Q : Finset ℕ).lcm (fun q₆ => q₆ - 1) : ℕ) : ℝ) * (1 + Real.log ((∏ q₇ ∈ (Q : Finset ℕ), q₇ : ℕ)))⌉₊ : ℝ) := h1
        _ ≤ _ := by exact_mod_cast h2
    exact vebk_bound_le hL2 (exponent_dvd_lambda hQprime hL2) (lambdaL_ne_zero hQprime) _ hceil
      (Nat.cast_nonneg _)
end Carmichael

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1.H2 :=
  fun h1 h2 => Carmichael.prime_production h1 h2

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3
