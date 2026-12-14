import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1

/-!
# Reduction of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3.H1.R1.H1.R1.H1.R1.H2` (parity-system count)

The step asks for a constant `Ct ≥ 1` with which every parity system of representative zeros near
`σ = 1` has at most `C_J(C_M)·X^{2−2σ}` elements (Theorem 8.3 of the zero-density blueprint). `main`
takes `Ct = 2 ^ (2 ^ 800)` and derives the count from four ingredients, each stated with `let`
abbreviations for the detector, the Gram entries and the representatives:
`H1` detection at every representative (for any `Ct ≥ 1` bounding `2^ω(m)` by `Ct·m^{1/800}`),
`H2` the Halász–Montgomery duality inequality for the detector, `H3` the bound on one row of the
Gram matrix (same `Ct` hypothesis), and `H4` the diagonal (Barban–Vehov) mean value.

Attribution: the mathematics and nearly all of the Lean code below are the work of the GitHub
user jdb19937, repository https://github.com/jdb19937/carmichael (commit 90765b6f, module
ZeroDensity and its dependencies), used with the author permission. For this file its definitions
are expanded inline (reductions declare only the hypotheses) and stated after the lemmas they use;
the constant `Ctau` is replaced by a parameter `Ct` with the one property the proofs use; the step
`cp_of` was added by the submitter.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1

open Classical

section
namespace Carmichael
namespace Detector
open Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  have h0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  rw [Nat.squarefree_iff_factorization_le_one h0]
  intro q
  rw [Nat.factorization_prod fun p hp => (hS p hp).ne_zero, Finset.sum_apply']
  calc ∑ p ∈ S, p.factorization q = ∑ p ∈ S, if p = q then 1 else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hS p hp).factorization, Finsupp.single_apply]
      _ ≤ 1 := by rw [Finset.sum_ite_eq']; split <;> simp
section LSeriesFactorisation
variable {N : ℕ} [NeZero N]
end LSeriesFactorisation
lemma continuous_windowIntegrand (n : ℕ) :
    Continuous fun η : ℝ => Real.exp (-(n : ℝ) / Real.exp η) :=
  Real.continuous_exp.comp
    (continuous_const.div Real.continuous_exp fun x => (Real.exp_pos x).ne')
lemma exp_sub_exp_le_Wwin {M0 X ell : ℝ} (hM0 : 0 < M0) (hX : 0 < X) (hell : 0 < ell)
    (n : ℕ) :
    Real.exp (-(n : ℝ) / X) - Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) ≤ ((1 / (ell : ℝ)) * (∫ η₉ in Real.log (X : ℝ)..(Real.log (X : ℝ) + (ell : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / (ell : ℝ)) * (∫ ξ₉ in Real.log (M0 : ℝ)..(Real.log (M0 : ℝ) + (ell : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun η : ℝ => Real.exp (-(n : ℝ) / Real.exp η))
      MeasureTheory.volume a b := fun a b => (continuous_windowIntegrand n).intervalIntegrable a b
  have h1 : ell * Real.exp (-(n : ℝ) / X)
      ≤ ∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η) := by
    have hmono : ∀ η ∈ Set.Icc (Real.log X) (Real.log X + ell),
        Real.exp (-(n : ℝ) / X) ≤ Real.exp (-(n : ℝ) / Real.exp η) := by
      intro η hη
      have hXη : X ≤ Real.exp η := by
        calc X = Real.exp (Real.log X) := (Real.exp_log hX).symm
          _ ≤ Real.exp η := Real.exp_le_exp.mpr hη.1
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hX hXη
    calc ell * Real.exp (-(n : ℝ) / X)
        = ∫ _η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / X) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ _ := intervalIntegral.integral_mono_on (by linarith)
            (intervalIntegrable_const) (hint _ _) hmono
  have h2 : (∫ ξ in Real.log M0..(Real.log M0 + ell), Real.exp (-(n : ℝ) / Real.exp ξ))
      ≤ ell * Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) := by
    have hmono : ∀ ξ ∈ Set.Icc (Real.log M0) (Real.log M0 + ell),
        Real.exp (-(n : ℝ) / Real.exp ξ) ≤ Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) := by
      intro ξ hξ
      have hMξ : Real.exp ξ ≤ M0 * Real.exp ell := by
        calc Real.exp ξ ≤ Real.exp (Real.log M0 + ell) := Real.exp_le_exp.mpr hξ.2
          _ = M0 * Real.exp ell := by rw [Real.exp_add, Real.exp_log hM0]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos ξ) hMξ
    calc (∫ ξ in Real.log M0..(Real.log M0 + ell), Real.exp (-(n : ℝ) / Real.exp ξ))
        ≤ ∫ _ξ in Real.log M0..(Real.log M0 + ell),
            Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) :=
          intervalIntegral.integral_mono_on (by linarith) (hint _ _)
            (intervalIntegrable_const) hmono
      _ = ell * Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  rw [sub_le_sub_iff]
  have e1 : Real.exp (-(n : ℝ) / X) ≤ (1 / ell)
      * ∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η) := by
    calc Real.exp (-(n : ℝ) / X) = (1 / ell) * (ell * Real.exp (-(n : ℝ) / X)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have e2 : (1 / ell)
      * (∫ ξ in Real.log M0..(Real.log M0 + ell), Real.exp (-(n : ℝ) / Real.exp ξ))
      ≤ Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) := by
    calc (1 / ell) * (∫ ξ in Real.log M0..(Real.log M0 + ell),
            Real.exp (-(n : ℝ) / Real.exp ξ))
        ≤ (1 / ell) * (ell * Real.exp (-(n : ℝ) / (M0 * Real.exp ell))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) := by field_simp
  linarith
lemma Wwin_pos {M0 X ell : ℝ} (hM0 : 0 < M0) (hell : 0 < ell)
    (hlt : M0 * Real.exp ell < X) {n : ℕ} (hn : 1 ≤ n) : 0 < ((1 / (ell : ℝ)) * (∫ η₉ in Real.log (X : ℝ)..(Real.log (X : ℝ) + (ell : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / (ell : ℝ)) * (∫ ξ₉ in Real.log (M0 : ℝ)..(Real.log (M0 : ℝ) + (ell : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) := by
  have hX : 0 < X := lt_trans (by positivity) hlt
  refine lt_of_lt_of_le ?_ (exp_sub_exp_le_Wwin hM0 hX hell n)
  rw [sub_pos]
  refine Real.exp_lt_exp.mpr ?_
  rw [neg_div, neg_div, neg_lt_neg_iff]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact div_lt_div_of_pos_left hnpos (by positivity) hlt
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section RealLemmas
end RealLemmas
section CharSum
variable {N : ℕ} [NeZero N]
end CharSum
section Abel
variable {N : ℕ} [NeZero N]
end Abel
section TwoLine
variable {N : ℕ} [NeZero N]
private lemma sum_inv_sq_tail_le (K : ℕ) :
    ∑ j ∈ range K, (((j : ℝ) + 2) ^ 2)⁻¹ ≤ 2/3 - ((K : ℝ) + 3/2)⁻¹ := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have h1 : (0:ℝ) < (K : ℝ) + 3/2 := by positivity
      have h2 : (0:ℝ) < (K : ℝ) + 5/2 := by positivity
      have h3 : (0:ℝ) < ((K : ℝ) + 2) ^ 2 := by positivity
      have key : (((K : ℝ) + 2) ^ 2)⁻¹ ≤ ((K : ℝ) + 3/2)⁻¹ - ((K : ℝ) + 5/2)⁻¹ := by
        have heq : ((K : ℝ) + 3/2)⁻¹ - ((K : ℝ) + 5/2)⁻¹
            = (((K : ℝ) + 3/2) * ((K : ℝ) + 5/2))⁻¹ := by
          field_simp
          ring
        rw [heq]
        gcongr
        nlinarith
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have : ((K : ℝ) + 1) + 3/2 = (K : ℝ) + 5/2 := by ring
      rw [this]
      linarith
private lemma summable_inv_sq_shift :
    Summable fun j : ℕ => (((j : ℝ) + 2) ^ 2)⁻¹ := by
  have h := (Real.summable_nat_rpow (p := (-2:ℝ))).mpr (by norm_num)
  have h2 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ)) ^ ((-2):ℝ)) 2).mpr h
  refine h2.congr fun j => ?_
  have hj : (0:ℝ) < (j : ℝ) + 2 := by positivity
  have hcast : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
  rw [hcast, Real.rpow_neg hj.le, Real.rpow_two]
theorem one_third_le_norm_LFunction_of_two_le_re (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 2 ≤ s.re) : 1/3 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hsum : LSeriesSummable (χ ·) s := χ.LSeriesSummable_of_one_lt_re hs1
  have hsum1 : Summable fun n => LSeries.term (χ ·) s (n + 1) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable fun n => LSeries.term (χ ·) s (n + 2) := by
    have := (summable_nat_add_iff 2).mpr hsum
    exact this
  have hsplit : LSeries (χ ·) s = LSeries.term (χ ·) s 0 + (LSeries.term (χ ·) s 1 +
      ∑' n, LSeries.term (χ ·) s (n + 2)) := by
    rw [LSeries, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  have hterm0 : LSeries.term (χ ·) s 0 = 0 := LSeries.term_zero _ _
  have hterm1 : LSeries.term (χ ·) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    norm_num
  have htail : ‖∑' n, LSeries.term (χ ·) s (n + 2)‖ ≤ 2/3 := by
    have hbound : ∀ n : ℕ, ‖LSeries.term (χ ·) s (n + 2)‖ ≤ (((n : ℝ) + 2) ^ 2)⁻¹ := by
      intro n
      rw [LSeries.term_of_ne_zero (by omega : n + 2 ≠ 0), norm_div]
      have hpos : (0:ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hnorm : ‖((n + 2 : ℕ) : ℂ) ^ s‖ = ((n + 2 : ℕ) : ℝ) ^ s.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      rw [hnorm]
      have hchi : ‖χ (((n + 2 : ℕ)) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
      have hden : (((n : ℝ) + 2) ^ 2) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re := by
        have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        calc ((n : ℝ) + 2) ^ 2 = ((n : ℝ) + 2) ^ ((2:ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
          _ ≤ ((n : ℝ) + 2) ^ s.re := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              exact_mod_cast hs
      have hden0 : (0:ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
      calc ‖χ (((n + 2 : ℕ)) : ZMod N)‖ / ((n + 2 : ℕ) : ℝ) ^ s.re
          ≤ 1 / (((n : ℝ) + 2) ^ 2) := div_le_div₀ zero_le_one hchi hden0 hden
        _ = (((n : ℝ) + 2) ^ 2)⁻¹ := one_div _
    have hsumnorm : Summable fun n => ‖LSeries.term (χ ·) s (n + 2)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound summable_inv_sq_shift
    calc ‖∑' n, LSeries.term (χ ·) s (n + 2)‖ ≤ ∑' n, ‖LSeries.term (χ ·) s (n + 2)‖ :=
          norm_tsum_le_tsum_norm hsumnorm
      _ ≤ ∑' n : ℕ, (((n : ℝ) + 2) ^ 2)⁻¹ :=
          hsumnorm.tsum_le_tsum hbound summable_inv_sq_shift
      _ ≤ 2/3 := by
          apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
          intro K
          have := sum_inv_sq_tail_le K
          have h0 : (0:ℝ) < ((K : ℝ) + 3/2)⁻¹ := by positivity
          linarith
  rw [hsplit, hterm0, hterm1, zero_add]
  set R := ∑' n, LSeries.term (χ ·) s (n + 2)
  have := norm_add_le (1 + R) (-R)
  simp only [add_neg_cancel_right, norm_neg] at this
  have h1 : ‖(1:ℂ)‖ = 1 := norm_one
  rw [h1] at this
  linarith
end TwoLine
section PLStrip
end PLStrip
section LeftStrip
variable {N : ℕ} [NeZero N]
end LeftStrip
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section Helpers
end Helpers
section GaussModulus
variable {N : ℕ} [NeZero N]
end GaussModulus
section RightEdge
variable {N : ℕ} [NeZero N]
end RightEdge
section GammaLineOne
end GammaLineOne
section Growth
end Growth
section GammaInterp
end GammaInterp
section LeftEdge
variable {N : ℕ} [NeZero N]
end LeftEdge
section Convexity
variable {N : ℕ} [NeZero N]
end Convexity
end Carmichael
end
section
namespace Carmichael
open Complex Finset
open scoped Real
namespace Detector
lemma qR_squarefree (N : ℕ) (R : ℝ) : Squarefree ((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ (R : ℝ)), p₉ : ℕ)) := by
  exact squarefree_prod_primes fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
lemma qR_ne_zero (N : ℕ) (R : ℝ) : (∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ (R : ℝ)), p₉ : ℕ) ≠ 0 := (qR_squarefree N R).ne_zero
lemma qR_pos (N : ℕ) (R : ℝ) : 0 < (∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ (R : ℝ)), p₉ : ℕ) := Nat.pos_of_ne_zero (qR_ne_zero N R)
lemma qR_primeFactors (N : ℕ) (R : ℝ) :
    ((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ (R : ℝ)), p₉ : ℕ)).primeFactors = N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R) := by
  exact Nat.primeFactors_prod fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
private lemma totient_div_eq_prod (n : ℕ) (hn : n ≠ 0) :
    (n.totient : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hp2 : ∀ p ∈ n.primeFactors, (2 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  set P : ℝ := ∏ p ∈ n.primeFactors, (p : ℝ) with hPdef
  set Pm : ℝ := ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) with hPmdef
  have hPpos : (0 : ℝ) < P := by
    rw [hPdef]; exact Finset.prod_pos fun p hp => by linarith [hp2 p hp]
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have := Nat.pos_of_ne_zero hn; exact_mod_cast this
  have hid : (n.totient : ℝ) * P = (n : ℝ) * Pm := by
    have hnat := Nat.totient_mul_prod_primeFactors n
    have hc := congrArg (fun m : ℕ => (m : ℝ)) hnat
    simp only [Nat.cast_mul, Nat.cast_prod] at hc
    rw [hPdef, hPmdef, hc]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hprod : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) = Pm / P := by
    rw [hPmdef, hPdef, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith [hp2 p hp]
    field_simp
  rw [hprod, div_eq_div_iff hn0.ne' hPpos.ne']
  linear_combination hid
lemma QR_eq_prod (N : ℕ) (R : ℝ) :
    ((((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ (R : ℝ)), p₉ : ℕ)).totient : ℝ) / ((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ (R : ℝ)), p₉ : ℕ) : ℝ) : ℝ) = ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (p : ℝ)⁻¹) := by
  rw [totient_div_eq_prod _ (qR_ne_zero N R), qR_primeFactors]
lemma QR_pos (N : ℕ) (R : ℝ) : 0 < ((((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ (R : ℝ)), p₉ : ℕ)).totient : ℝ) / ((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ (R : ℝ)), p₉ : ℕ) : ℝ) : ℝ) := by
  have h1 : (0 : ℝ) < (((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ (R : ℝ)), p₉ : ℕ)).totient : ℝ) := by
    have := Nat.totient_pos.mpr (qR_pos N R); exact_mod_cast this
  have h2 : (0 : ℝ) < ((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ (R : ℝ)), p₉ : ℕ) : ℝ) := by
    have := qR_pos N R; exact_mod_cast this
  positivity
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex
open scoped Real
namespace GammaStrip
lemma CGamma_def : (5184 : ℝ) = 5184 := rfl
lemma CGamma_pos : 0 < (5184 : ℝ) := by rw [CGamma_def]; norm_num
end GammaStrip
end Carmichael
end
section
namespace Carmichael
open Complex Set intervalIntegral
open scoped Real Topology Interval
section Helpers
end Helpers
section RectInt
end RectInt
section Winding
end Winding
section CauchyFormula
end CauchyFormula
section PerronKernel
end PerronKernel
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section EulerFactors
end EulerFactors
section DivisorBound
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma two_le_rpow_inv_800 {p : ℕ} (hp : 2 ^ 800 ≤ p) :
    (2 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 800) := by
  have hcast : ((2 : ℝ)) ^ (800 : ℕ) ≤ (p : ℝ) := by
    exact_mod_cast hp
  have hbase : ((2 : ℝ) ^ (800 : ℕ)) ^ ((1 : ℝ) / 800) = 2 := by
    rw [← Real.rpow_natCast (2 : ℝ) 800, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  calc (2 : ℝ) = ((2 : ℝ) ^ (800 : ℕ)) ^ ((1 : ℝ) / 800) := hbase.symm
    _ ≤ (p : ℝ) ^ ((1 : ℝ) / 800) :=
        Real.rpow_le_rpow (by positivity) hcast (by norm_num)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma two_pow_card_primeFactors_le_rpow {m : ℕ} (hm : m ≠ 0) :
    (2 : ℝ) ^ m.primeFactors.card
      ≤ (2 : ℝ) ^ (2 ^ 800 : ℕ) * (m : ℝ) ^ ((1 : ℝ) / 800) := by
  classical
  set S := m.primeFactors with hS
  set Sb := S.filter (fun p => 2 ^ 800 ≤ p) with hSb
  set Ss := S.filter (fun p => ¬ 2 ^ 800 ≤ p) with hSs
  have hcard : Sb.card + Ss.card = S.card := by
    rw [hSs, hSb]
    exact Finset.card_filter_add_card_filter_not (fun p => 2 ^ 800 ≤ p)
  have hsmall : Ss.card ≤ 2 ^ 800 := by
    have hsub : Ss ⊆ Finset.range (2 ^ 800) := by
      intro p hp
      rw [hSs, Finset.mem_filter] at hp
      exact Finset.mem_range.mpr (not_le.mp hp.2)
    calc Ss.card ≤ (Finset.range (2 ^ 800)).card := Finset.card_le_card hsub
      _ = 2 ^ 800 := Finset.card_range _
  have hsmallpow : (2 : ℝ) ^ Ss.card ≤ (2 : ℝ) ^ (2 ^ 800 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) hsmall
  have hbigpow : (2 : ℝ) ^ Sb.card ≤ (m : ℝ) ^ ((1 : ℝ) / 800) := by
    have hterm : (2 : ℝ) ^ Sb.card ≤ ∏ p ∈ Sb, (p : ℝ) ^ ((1 : ℝ) / 800) := by
      rw [← Finset.prod_const (2 : ℝ)]
      apply Finset.prod_le_prod (fun p _ => by norm_num)
      intro p hp
      rw [hSb, Finset.mem_filter] at hp
      exact two_le_rpow_inv_800 hp.2
    have hprodrw : ∏ p ∈ Sb, (p : ℝ) ^ ((1 : ℝ) / 800)
        = ((∏ p ∈ Sb, p : ℕ) : ℝ) ^ ((1 : ℝ) / 800) := by
      rw [Nat.cast_prod]
      exact (Real.finsetProd_rpow Sb _ (fun p _ => by positivity) _)
    have hdvd : (∏ p ∈ Sb, p) ∣ m := by
      have h1 : (∏ p ∈ Sb, p) ∣ ∏ p ∈ S, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      exact h1.trans (Nat.prod_primeFactors_dvd m)
    have hle : ((∏ p ∈ Sb, p : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
    calc (2 : ℝ) ^ Sb.card ≤ ∏ p ∈ Sb, (p : ℝ) ^ ((1 : ℝ) / 800) := hterm
      _ = ((∏ p ∈ Sb, p : ℕ) : ℝ) ^ ((1 : ℝ) / 800) := hprodrw
      _ ≤ (m : ℝ) ^ ((1 : ℝ) / 800) :=
          Real.rpow_le_rpow (by positivity) hle (by norm_num)
  calc (2 : ℝ) ^ S.card = (2 : ℝ) ^ Ss.card * (2 : ℝ) ^ Sb.card := by
        rw [← pow_add, add_comm, hcard]
    _ ≤ (2 : ℝ) ^ (2 ^ 800 : ℕ) * (m : ℝ) ^ ((1 : ℝ) / 800) := by
        apply mul_le_mul hsmallpow hbigpow (by positivity) (by positivity)
end DivisorBound
section Imprimitive
variable {N : ℕ} [NeZero N]
end Imprimitive
section ZetaRep
open MeasureTheory intervalIntegral
end ZetaRep
section ZetaHelpers
end ZetaHelpers
section ZetaEdges
end ZetaEdges
section ZetaConvexity
end ZetaConvexity
section Principal
variable {N : ℕ} [NeZero N]
end Principal
end Carmichael
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace DetectionShift
open Detector
end DetectionShift
end Carmichael
end
section
namespace Carmichael
namespace GramFunction
open Complex MeasureTheory Detector DetectionShift
open scoped Real ComplexConjugate
lemma C7_def : (1608 * (1 + (5184 : ℝ)) : ℝ) = 1608 * (1 + (5184 : ℝ)) := rfl
lemma C7_pos : 0 < (1608 * (1 + (5184 : ℝ)) : ℝ) := by rw [C7_def, GammaStrip.CGamma_def]; norm_num
lemma ellpar_pos {D : ℝ} (hD : 1 < D) : 0 < ((1/100) * Real.log (D : ℝ) : ℝ) := by
  have := Real.log_pos hD; positivity
lemma frozen_window_hyps {D : ℝ} (hD : 1 < D) (hLD : 2 ≤ Real.log D) :
    1 ≤ ((D : ℝ) ^ (31/50 : ℝ) : ℝ) ∧ ((D : ℝ) ^ (31/50 : ℝ) : ℝ) < ((D : ℝ) ^ (63/100 : ℝ) : ℝ) ∧ ((D : ℝ) ^ (3/5 : ℝ) : ℝ) * Real.exp (((1/100) * Real.log (D : ℝ) : ℝ)) ≤ ((D : ℝ) ^ (31/50 : ℝ) : ℝ)
      ∧ 2 * ((D : ℝ) ^ (31/50 : ℝ) : ℝ) ≤ ((D : ℝ) ^ (6/5 : ℝ) : ℝ) := by
  have hD0 : 0 < D := by linarith
  refine ⟨Real.one_le_rpow hD.le (by norm_num), ?_, ?_, ?_⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt hD (by norm_num)
  · rw [Real.rpow_def_of_pos hD0, Real.rpow_def_of_pos hD0, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  · rw []
    have h : (2 : ℝ) ≤ D ^ (29 / 50 : ℝ) := by
      rw [Real.rpow_def_of_pos hD0]
      have := Real.add_one_le_exp (Real.log D * (29 / 50))
      linarith
    calc 2 * D ^ (31 / 50 : ℝ) ≤ D ^ (29 / 50 : ℝ) * D ^ (31 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hD0.le _)
      _ = D ^ (6 / 5 : ℝ) := by rw [← Real.rpow_add hD0]; norm_num
end GramFunction
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp
end Helpers
section Generic
theorem finite_zeros_inter_compact {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ}
    (hw : f w ≠ 0) {S : Set ℂ} (hS : IsCompact S) : {s ∈ S | f s = 0}.Finite := by
  have hA : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hcod : f ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℂ := hA.preimage_zero_mem_codiscrete hw
  obtain ⟨hopen, hdiscrete⟩ := mem_codiscrete'.mp hcod
  rw [Set.preimage_compl, compl_compl] at hdiscrete
  rw [Set.preimage_compl] at hopen
  have hzc : IsClosed (f ⁻¹' {0}) := by
    rw [← compl_compl (f ⁻¹' {0})]
    exact hopen.isClosed_compl
  have hset : {s ∈ S | f s = 0} = S ∩ f ⁻¹' {0} := by
    ext s; simp
  rw [hset]
  exact (hS.inter_right hzc).finite (hdiscrete.mono Set.inter_subset_right)
end Generic
section ZeroBox
variable {N : ℕ} [NeZero N]
lemma isCompact_box (σ T : ℝ) :
    IsCompact {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
  have hclosed : IsClosed {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
    have h1 : IsClosed {s : ℂ | σ ≤ s.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {s : ℂ | s.re ≤ 1} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {s : ℂ | |s.im| ≤ T} :=
      isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    have : {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T}
        = {s : ℂ | σ ≤ s.re} ∩ ({s : ℂ | s.re ≤ 1} ∩ {s : ℂ | |s.im| ≤ T}) := by
      ext s; simp
    rw [this]
    exact h1.inter (h2.inter h3)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0:ℂ) (|σ| + 1 + |T|))
    hclosed ?_
  intro s hs
  obtain ⟨h1, h2, h3⟩ := hs
  simp only [mem_closedBall, dist_zero_right]
  have hre : |s.re| ≤ |σ| + 1 := by
    rcases abs_cases σ with ⟨hσ, _⟩ | ⟨hσ, _⟩ <;> rcases abs_cases s.re with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      linarith
  have him : |s.im| ≤ |T| := le_trans h3 (le_abs_self T)
  linarith [norm_le_abs_re_add_abs_im s]
lemma differentiable_eulerFactor (N : ℕ) : Differentiable ℂ ((fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ))) := by
  have heq : (fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ)) = ∏ p ∈ N.primeFactors, fun s : ℂ => (1 - (p : ℂ) ^ (-s)) := by
    funext s
    rw [Finset.prod_apply]
  rw [heq]
  apply Differentiable.finsetProd
  intro p _
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors ‹p ∈ N.primeFactors›).ne_zero
  exact (differentiable_const 1).sub ((differentiable_id.neg).const_cpow (Or.inl hp0))
lemma eulerFactor_ne_zero {N : ℕ} {s : ℂ} (hs : 0 < s.re) : (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (0:ℝ) < (p:ℝ) := by positivity
  have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [show ((p:ℕ):ℂ) = ((p:ℝ):ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast hp2.trans_lt' one_lt_two
    · simpa using hs
  intro h
  rw [sub_eq_zero] at h
  rw [← h] at hnorm
  simp at hnorm
theorem finite_LZerosBox (χ : DirichletCharacter ℂ N) (σ T : ℝ) :
    (({s₉ : ℂ | (σ : ℝ) ≤ s₉.re ∧ s₉.re ≤ 1 ∧ |s₉.im| ≤ (T : ℝ) ∧ s₉ ≠ 1 ∧ DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite := by
  have hbox := isCompact_box σ T
  by_cases hχ : χ = 1
  ·
    subst hχ
    have hE : {s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} | (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) = 0}.Finite :=
      finite_zeros_inter_compact (differentiable_eulerFactor N)
        (w := 2) (eulerFactor_ne_zero (by norm_num)) hbox
    have hZ : ({s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} ∩ riemannZetaZeros).Finite :=
      hbox.inter_riemannZetaZeros_finite
    apply (hE.union hZ).subset
    rintro s ⟨h1, h2, h3, h4, h5⟩
    have hLs : (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) * riemannZeta s = 0 := by
      rw [← DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h4]
      exact h5
    rcases mul_eq_zero.mp hLs with h | h
    · exact Or.inl ⟨⟨h1, h2, h3⟩, h⟩
    · exact Or.inr ⟨⟨h1, h2, h3⟩, h⟩
  ·
    have hL2 : DirichletCharacter.LFunction χ 2 ≠ 0 := by
      intro h
      have := one_third_le_norm_LFunction_of_two_le_re χ (s := 2) (by norm_num)
      rw [h, norm_zero] at this
      linarith
    apply (finite_zeros_inter_compact (DirichletCharacter.differentiable_LFunction hχ)
      hL2 hbox).subset
    rintro s ⟨h1, h2, h3, _, h5⟩
    exact ⟨⟨h1, h2, h3⟩, h5⟩
@[simp] lemma mem_zeroFinset {χ : DirichletCharacter ℂ N} {σ T : ℝ} {ρ : ℂ} :
    ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ) ↔
      σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T ∧ ρ ≠ 1 ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  rw [Set.Finite.mem_toFinset]
  rfl
end ZeroBox
section Eta
end Eta
section Disks
end Disks
section BoxCount
end BoxCount
section Interface
end Interface
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
end Helpers
section ZeroDisk
variable {N : ℕ} [NeZero N]
end ZeroDisk
section Factorization
variable {N : ℕ} [NeZero N]
end Factorization
section AnalyticLog
end AnalyticLog
section BCSchwarz
end BCSchwarz
section Landau
variable {N : ℕ} [NeZero N]
end Landau
section GoodLine
variable {N : ℕ} [NeZero N]
end GoodLine
end Carmichael
end
section
open Complex Finset Metric Filter Carmichael
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Census
noncomputable section
end
end Census
end
section
open Complex Finset Metric
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Carmichael
noncomputable section
section Series
variable {N : ℕ} [NeZero N]
end Series
end
end Carmichael
end
section
namespace Carmichael
open Complex Finset Set Metric intervalIntegral MeasureTheory Filter
open scoped Real Topology Interval
namespace EF
section Elementary
end Elementary
section IntegralHelpers
end IntegralHelpers
section Pigeonhole
end Pigeonhole
section SeriesSide
variable {N : ℕ}
section KerErrBounds
variable {y c T : ℝ}
end KerErrBounds
end SeriesSide
section Interchange
open scoped ArithmeticFunction
variable {N : ℕ} [NeZero N]
end Interchange
section GenericDisk
namespace DiskData
variable {f : ℂ → ℂ} {A : ℝ}
end DiskData
end GenericDisk
section RectResidue
end RectResidue
section Strip
end Strip
section Chain
end Chain
section BoxZeros
end BoxZeros
section WeightLemma
end WeightLemma
section SigmaPigeonhole
end SigmaPigeonhole
section LeftEdge
end LeftEdge
section Conjugation
end Conjugation
section HorizEdge
end HorizEdge
section RightEdge
open scoped ArithmeticFunction
variable {N : ℕ} [NeZero N]
end RightEdge
section Instances
variable {N : ℕ} [NeZero N]
end Instances
section Toolkit
end Toolkit
section AssemblyNeOne
variable {N : ℕ} [NeZero N]
end AssemblyNeOne
section GFun
end GFun
section EtaZeta
end EtaZeta
section SinBound
end SinBound
section AssemblyZeta
end AssemblyZeta
section Combined
open scoped Classical
end Combined
end EF
end Carmichael
end
section
namespace Carmichael
namespace Representatives
open Complex Finset Metric
open scoped Classical
noncomputable section
variable {d : ℕ} [NeZero d]
lemma two_le_scale {t : ℝ} (ht : 0 ≤ t) : (2 : ℝ) ≤ (d : ℝ) * (t + 2) := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  nlinarith
lemma mem_cell {χ : DirichletCharacter ℂ d} {σ t : ℝ} {good : ℂ → Prop} {m : ℕ} {ρ : ℂ} :
    ρ ∈ ((((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (m : ℕ)) : Finset ℂ) ↔ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ) ∧ good ρ ∧ (⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = m := by
  rw [Finset.mem_filter]
lemma rep_mem_cell {χ : DirichletCharacter ℂ d} {σ t : ℝ} {good : ℂ → Prop} {m : ℕ}
    (h : (((((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (m : ℕ)) : Finset ℂ)).Nonempty) : (if h₉ : (((((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (m : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ) ∈ ((((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (m : ℕ)) : Finset ℂ) := by
  rw [dif_pos h]
  exact h.choose_spec
lemma mem_repIndex {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} :
    p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ)) ↔
      p.1 ∈ 𝒳 ∧ p.2 ≤ (⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) ∧ (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p.2 % 2 = par := by
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  tauto
lemma rep_mem_cell_of_mem {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))) :
    (if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ) ∈ ((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ) :=
  rep_mem_cell (mem_repIndex.mp hp).2.2.1
lemma rep_mem_zeroFinset {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))) :
    (if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ) ∈ ((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ) :=
  (mem_cell.mp (rep_mem_cell_of_mem hp)).1
end
end Representatives
end Carmichael
end
section
namespace Carmichael
namespace BVL2
open Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
section Frozen
open Detector
end Frozen
section FrozenStar
open Detector
end FrozenStar
section SigmaExtension
end SigmaExtension
section SigmaMain
end SigmaMain
section Diagonalisation
open Detector
end Diagonalisation
section UncondStar
open Detector
end UncondStar
end BVL2
end Carmichael
end
section
namespace Carmichael
end Carmichael
end
section
namespace Carmichael
open Complex Set
end Carmichael
end
section
namespace Carmichael
namespace ZetaZeroFree
open Complex Finset Metric
open ArithmeticFunction (vonMangoldt)
open scoped Classical ArithmeticFunction
end ZetaZeroFree
open ZetaZeroFree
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
end Mertens
end
section
namespace Carmichael
namespace ZeroDensity
open Complex Finset Detector DetectionShift GramFunction Representatives
open scoped Classical Real ComplexConjugate
noncomputable section
lemma C12_pos : 0 < (1000000000 : ℝ) := by norm_num
lemma bMaj_nonneg (N : ℕ) {D : ℝ} (hD : 1 < D) (hLD : 2 ≤ Real.log D) (n : ℕ) :
    0 ≤ (((n : ℕ) : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ η₉ in Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ ξ₉ in Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ) := by
  obtain ⟨hz1, hz12, hMz, hzX⟩ := frozen_window_hyps hD hLD
  have hD0 : 0 < D := by linarith
  have hM0 : 0 < ((D : ℝ) ^ (3/5 : ℝ) : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hell : 0 < ((1/100) * Real.log (D : ℝ) : ℝ) := ellpar_pos hD
  try beta_reduce
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hW : 0 < ((1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ η₉ in Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ ξ₉ in Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) :=
      Wwin_pos hM0 hell (by linarith) hn
    positivity
section ParitySystem
variable {d : ℕ} [NeZero d]
end ParitySystem
lemma prod_Ioc_one_sub_inv (M : ℕ) (hM : 1 ≤ M) :
    ∏ n ∈ Ioc 1 M, (1 - (n : ℝ)⁻¹) = (M : ℝ)⁻¹ := by
  induction M with
  | zero => omega
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM0
    · simp
    · rw [prod_Ioc_succ_top hM0, ih hM0]
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
      push_cast
      field_simp
      ring
lemma prod_le_prod_subset_of_le_one' {s t : Finset ℕ} (h : s ⊆ t) (f : ℕ → ℝ)
    (h0 : ∀ p ∈ t, 0 ≤ f p) (h1 : ∀ p ∈ t, f p ≤ 1) :
    ∏ p ∈ t, f p ≤ ∏ p ∈ s, f p := by
  rw [← prod_sdiff h]
  have hA : (0 : ℝ) ≤ ∏ p ∈ t \ s, f p :=
    prod_nonneg fun p hp => h0 p (mem_sdiff.mp hp).1
  have hA1 : ∏ p ∈ t \ s, f p ≤ 1 :=
    prod_le_one (fun p hp => h0 p (mem_sdiff.mp hp).1) (fun p hp => h1 p (mem_sdiff.mp hp).1)
  have hB : (0 : ℝ) ≤ ∏ p ∈ s, f p := prod_nonneg fun p hp => h0 p (h hp)
  nlinarith
lemma inv_le_QR (N : ℕ) {R : ℝ} (hR : 1 ≤ R) : R⁻¹ ≤ ((((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ (R : ℝ)), p₉ : ℕ)).totient : ℝ) / ((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ (R : ℝ)), p₉ : ℕ) : ℝ) : ℝ) := by
  rw [QR_eq_prod]
  have hR0 : 0 < R := by linarith
  have hM : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  have hsub : N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R) ⊆ Ioc 1 ⌊R⌋₊ := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_Ioc]
    exact ⟨(Nat.prime_of_mem_primeFactors hp.1).one_lt, Nat.le_floor hp.2⟩
  have h1 : ∏ n ∈ Ioc 1 ⌊R⌋₊, (1 - (n : ℝ)⁻¹)
      ≤ ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (p : ℝ)⁻¹) := by
    refine prod_le_prod_subset_of_le_one' hsub _ ?_ ?_
    · intro n hn
      rw [mem_Ioc] at hn
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.le
      have : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    · intro n hn
      rw [mem_Ioc] at hn
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have : 0 ≤ (n : ℝ)⁻¹ := by positivity
      linarith
  rw [prod_Ioc_one_sub_inv _ hM] at h1
  refine le_trans ?_ h1
  have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR0.le
  have hfl0 : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast hM
  exact inv_anti₀ hfl0 hfl
lemma QR_sq_mul_rpow_ge (N : ℕ) {D : ℝ} (hD : 1 < D) :
    D ^ (13 / 500 : ℝ) ≤ (((((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ)).totient : ℝ) / ((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ) : ℝ) : ℝ)) ^ 2 * D ^ (23 / 500 : ℝ) := by
  have hD0 : 0 < D := by linarith
  have hR1 : 1 ≤ ((D : ℝ) ^ (1/100 : ℝ) : ℝ) := Real.one_le_rpow hD.le (by norm_num)
  have hQ := inv_le_QR N hR1
  have hRinv : (((D : ℝ) ^ (1/100 : ℝ) : ℝ))⁻¹ = D ^ (-(1 / 100) : ℝ) := by
    rw [Real.rpow_neg hD0.le]
  have hQ0 : 0 ≤ (((D : ℝ) ^ (1/100 : ℝ) : ℝ))⁻¹ := by positivity
  have hsq : ((((D : ℝ) ^ (1/100 : ℝ) : ℝ))⁻¹) ^ 2 ≤ (((((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ)).totient : ℝ) / ((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ) : ℝ) : ℝ)) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
  have hpow : ((((D : ℝ) ^ (1/100 : ℝ) : ℝ))⁻¹) ^ 2 = D ^ (-(2 / 100) : ℝ) := by
    rw [hRinv, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have hD23 : 0 ≤ D ^ (23 / 500 : ℝ) := Real.rpow_nonneg hD0.le _
  calc D ^ (13 / 500 : ℝ) = D ^ (-(2 / 100) : ℝ) * D ^ (23 / 500 : ℝ) := by
        rw [← Real.rpow_add hD0]; norm_num
    _ = ((((D : ℝ) ^ (1/100 : ℝ) : ℝ))⁻¹) ^ 2 * D ^ (23 / 500 : ℝ) := by rw [hpow]
    _ ≤ (((((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ)).totient : ℝ) / ((∏ p₉ ∈ (N : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ) : ℝ) : ℝ)) ^ 2 * D ^ (23 / 500 : ℝ) := mul_le_mul_of_nonneg_right hsq hD23
lemma C9_nonneg {CM : ℝ} (hCM : 0 ≤ CM) : 0 ≤ ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) := by
  have h1 := C7_pos
  have h2 : 0 ≤ Real.log 400 := Real.log_nonneg (by norm_num)
  positivity
lemma CJ_nonneg {CM : ℝ} (hCM : 0 ≤ CM) : 0 ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) := by
  have := C9_nonneg hCM; have := C12_pos; positivity
lemma Xpar_rpow_le {D σ : ℝ} (hD : 1 < D) (hσ : 99 / 100 ≤ σ) :
    (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ) ≤ D ^ (12 / 500 : ℝ) := by
  have hD0 : 0 < D := by linarith
  rw [← Real.rpow_mul hD0.le]
  exact Real.rpow_le_rpow_of_exponent_le hD.le (by linarith)
theorem card_paritySystem_le (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) (hDet : ∀ Ct : ℝ, 1 ≤ Ct → (∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) → ∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99/100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79/4000 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))), (1/400) * ((((∏ p₉ ∈ (d : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ)).totient : ℝ) / ((∏ p₉ ∈ (d : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ) : ℝ) : ℝ) * Real.log ((d : ℝ) * (t + 2))
      ≤ ‖(fun {N₉ : ℕ} (χ₉ : DirichletCharacter ℂ N₉) (z1₉ z2₉ R₉ X₉ : ℝ) (ρ₉ : ℂ) => ∑' n₉ : ℕ, if z1₉ < (n₉ : ℝ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog ((z2₉ : ℝ) / (δ₉ : ℕ)) - Real.posLog ((z1₉ : ℝ) / (δ₉ : ℕ))) / Real.log ((z2₉ : ℝ) / (z1₉ : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N₉ : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-(n₉ : ℝ) / X₉) : ℝ) : ℂ) * χ₉ n₉ * (n₉ : ℂ) ^ (-ρ₉) else 0 : ∀ {N₉ : ℕ}, DirichletCharacter ℂ N₉ → ℝ → ℝ → ℝ → ℝ → ℂ → ℂ) p.1 (((((d : ℝ) * (t + 2)) : ℝ) ^ (31/50 : ℝ) : ℝ)) (((((d : ℝ) * (t + 2)) : ℝ) ^ (63/100 : ℝ) : ℝ))
          (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ))‖) (hHal : ∀ (N : ℕ) [NeZero N] {D : ℝ} (hD : 1 < D) (hLD : 2 ≤ Real.log D) {J : Type} [Fintype J] (ρ : J → ℂ) (χ : J → DirichletCharacter ℂ N) {σ : ℝ} (hσ : 0 ≤ σ) (hρ : ∀ j, σ ≤ (ρ j).re), (∑ j, ‖(fun {N₉ : ℕ} (χ₉ : DirichletCharacter ℂ N₉) (z1₉ z2₉ R₉ X₉ : ℝ) (ρ₉ : ℂ) => ∑' n₉ : ℕ, if z1₉ < (n₉ : ℝ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog ((z2₉ : ℝ) / (δ₉ : ℕ)) - Real.posLog ((z1₉ : ℝ) / (δ₉ : ℕ))) / Real.log ((z2₉ : ℝ) / (z1₉ : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N₉ : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-(n₉ : ℝ) / X₉) : ℝ) : ℂ) * χ₉ n₉ * (n₉ : ℂ) ^ (-ρ₉) else 0 : ∀ {N₉ : ℕ}, DirichletCharacter ℂ N₉ → ℝ → ℝ → ℝ → ℝ → ℂ → ℂ) (χ j) (((D : ℝ) ^ (31/50 : ℝ) : ℝ)) (((D : ℝ) ^ (63/100 : ℝ) : ℝ)) (((D : ℝ) ^ (1/100 : ℝ) : ℝ)) (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) (ρ j)‖) ^ 2
      ≤ (∑' n, ((if ((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ) < ((n : ℕ) : ℝ) then (∑ δ₉ ∈ (n : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((((D : ℝ) ^ (63/100 : ℝ) : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog (((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ) / (δ₉ : ℕ))) / Real.log (((((D : ℝ) ^ (63/100 : ℝ) : ℝ)) : ℝ) / ((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-((n : ℕ) : ℝ) / ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)) * ((n : ℕ) : ℝ) ^ (-(σ : ℝ)) else 0 : ℝ)) ^ 2
            / (((n : ℕ) : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ η₉ in Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ ξ₉ in Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ))
        * ∑ j, ∑ k, ‖(fun (𝔰 : ℂ) => (∑' n₉ : ℕ, (((((fun (n : ℕ) => ((n : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ η₉ in Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ ξ₉ in Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ))) : ℕ → ℝ) n₉ : ℝ) : ℂ) * (((χ j * (χ k)⁻¹) : DirichletCharacter ℂ (N : ℕ)) : DirichletCharacter ℂ _) n₉ * (n₉ : ℂ) ^ (-(𝔰 : ℂ)) : ℂ))
            ((ρ j - σ) + conj (ρ k - σ))‖) (hGram : ∀ Ct : ℝ, 1 ≤ Ct → (∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) → ∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (ht : 0 ≤ t) (hLD : 2 ≤ Real.log ((d : ℝ) * (t + 2))) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} {par : ℕ} {CM : ℝ} (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))), ∑ q ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ)),
        ‖(fun (X : ℝ) (ell : ℝ) (χ : DirichletCharacter ℂ (d : ℕ)) (𝔰 : ℂ) => (∑' n₉ : ℕ, (((((fun (n : ℕ) => ((n : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (d : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / (ell : ℝ)) * (∫ η₉ in Real.log (X : ℝ)..(Real.log (X : ℝ) + (ell : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / (ell : ℝ)) * (∫ ξ₉ in Real.log ((((((d : ℝ) * (t + 2)) : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((((d : ℝ) * (t + 2)) : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + (ell : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ))) : ℕ → ℝ) n₉ : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) n₉ * (n₉ : ℂ) ^ (-(𝔰 : ℂ)) : ℂ))
          (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) (((1/100) * Real.log (((d : ℝ) * (t + 2)) : ℝ) : ℝ))
          (p.1 * (q.1)⁻¹) ((((if h₉ : (((((finite_LZerosBox ((p : DirichletCharacter ℂ _ × ℕ).1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = ((p : DirichletCharacter ℂ _ × ℕ).2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ) - (σ : ℝ)) + conj ((if h₉ : (((((finite_LZerosBox ((q : DirichletCharacter ℂ _ × ℕ).1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = ((q : DirichletCharacter ℂ _ × ℕ).2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ) - (σ : ℝ)) : ℂ))‖
      ≤ ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) * (((((∏ p₉ ∈ (d : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ)).totient : ℝ) / ((∏ p₉ ∈ (d : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ) : ℝ) : ℝ)) ^ 2 * (1 / 100)
          * (Real.log ((d : ℝ) * (t + 2))) ^ 2
        + (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ)
          * ((6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * (Real.log ((d : ℝ) * (t + 2))) ^ 3
              * ((d : ℝ) * (t + 2)) ^ (-(7 / 100) : ℝ))) (hSD : ∀ (N : ℕ) {D σ : ℝ} (hD : 1 < D) (hLD : 200 ≤ Real.log D) (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1), ∑' n, ((if ((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ) < ((n : ℕ) : ℝ) then (∑ δ₉ ∈ (n : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((((D : ℝ) ^ (63/100 : ℝ) : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog (((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ) / (δ₉ : ℕ))) / Real.log (((((D : ℝ) ^ (63/100 : ℝ) : ℝ)) : ℝ) / ((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-((n : ℕ) : ℝ) / ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)) * ((n : ℕ) : ℝ) ^ (-(σ : ℝ)) else 0 : ℝ)) ^ 2
        / (((n : ℕ) : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ η₉ in Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ ξ₉ in Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ)
      ≤ (1000000000 : ℝ) * (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ)) {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2)))
    (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2))
      ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ))
    (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2))
      ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ))
    {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ →
      (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|)
    {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ)
      ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)))
    (par : ℕ) :
    (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ) := by
  set D : ℝ := (d : ℝ) * (t + 2) with hDdef
  set S := (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ)) with hSdef
  have hD1 : 1 < D := by have := two_le_scale (d := d) ht; linarith
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < Real.log D := by linarith
  have hLD2 : 2 ≤ Real.log D := by linarith
  set Q := ((((∏ p₉ ∈ (d : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ)).totient : ℝ) / ((∏ p₉ ∈ (d : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ) : ℝ) : ℝ) with hQdef
  have hQ0 : 0 < Q := QR_pos d (((D : ℝ) ^ (1/100 : ℝ) : ℝ))
  set V : ℝ := (1 / 400) * Q * Real.log D with hVdef
  have hV0 : 0 < V := by positivity
  set J : ℝ := (S.card : ℝ) with hJdef
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  set β : ℝ := 2 - 2 * σ with hβdef
  set Xβ : ℝ := (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ β with hXβ
  have hXβ0 : 0 ≤ Xβ := Real.rpow_nonneg (Real.rpow_pos_of_pos hD0 _).le _
  set row : ℝ := ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) * Q ^ 2 * (1 / 100) * (Real.log D) ^ 2 with hrowdef
  set crem : ℝ := (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * (Real.log D) ^ 3 * D ^ (-(7 / 100) : ℝ) with hcrem
  have hrow0 : 0 ≤ row := by have := C9_nonneg hCM; positivity
  have hdet : ∀ p ∈ S, V ≤ ‖(fun {N₉ : ℕ} (χ₉ : DirichletCharacter ℂ N₉) (z1₉ z2₉ R₉ X₉ : ℝ) (ρ₉ : ℂ) => ∑' n₉ : ℕ, if z1₉ < (n₉ : ℝ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog ((z2₉ : ℝ) / (δ₉ : ℕ)) - Real.posLog ((z1₉ : ℝ) / (δ₉ : ℕ))) / Real.log ((z2₉ : ℝ) / (z1₉ : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N₉ : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-(n₉ : ℝ) / X₉) : ℝ) : ℂ) * χ₉ n₉ * (n₉ : ℂ) ^ (-ρ₉) else 0 : ∀ {N₉ : ℕ}, DirichletCharacter ℂ N₉ → ℝ → ℝ → ℝ → ℝ → ℂ → ℂ) p.1 (((D : ℝ) ^ (31/50 : ℝ) : ℝ)) (((D : ℝ) ^ (63/100 : ℝ) : ℝ)) (((D : ℝ) ^ (1/100 : ℝ) : ℝ)) (((D : ℝ) ^ (6/5 : ℝ) : ℝ))
      ((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ))‖ := fun p hp =>
    (hDet Ct hCt1 hPW) hσ hσ1 ht hLD hT1 hgood hp
  let ρ : S → ℂ := fun p => (if h₉ : (((((finite_LZerosBox (p.1.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.1.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)
  let χ : S → DirichletCharacter ℂ d := fun p => p.1.1
  have hρ : ∀ j : S, σ ≤ (ρ j).re := fun j =>
    (mem_zeroFinset.mp (rep_mem_zeroFinset j.2)).1
  have hH := hHal d hD1 hLD2 ρ χ (by linarith) hρ
  have hF : J * V ≤ ∑ j : S, ‖(fun {N₉ : ℕ} (χ₉ : DirichletCharacter ℂ N₉) (z1₉ z2₉ R₉ X₉ : ℝ) (ρ₉ : ℂ) => ∑' n₉ : ℕ, if z1₉ < (n₉ : ℝ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog ((z2₉ : ℝ) / (δ₉ : ℕ)) - Real.posLog ((z1₉ : ℝ) / (δ₉ : ℕ))) / Real.log ((z2₉ : ℝ) / (z1₉ : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N₉ : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-(n₉ : ℝ) / X₉) : ℝ) : ℂ) * χ₉ n₉ * (n₉ : ℂ) ^ (-ρ₉) else 0 : ∀ {N₉ : ℕ}, DirichletCharacter ℂ N₉ → ℝ → ℝ → ℝ → ℝ → ℂ → ℂ) (χ j) (((D : ℝ) ^ (31/50 : ℝ) : ℝ)) (((D : ℝ) ^ (63/100 : ℝ) : ℝ)) (((D : ℝ) ^ (1/100 : ℝ) : ℝ)) (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) (ρ j)‖ := by
    have h := Finset.card_nsmul_le_sum S
      (fun p => ‖(fun {N₉ : ℕ} (χ₉ : DirichletCharacter ℂ N₉) (z1₉ z2₉ R₉ X₉ : ℝ) (ρ₉ : ℂ) => ∑' n₉ : ℕ, if z1₉ < (n₉ : ℝ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog ((z2₉ : ℝ) / (δ₉ : ℕ)) - Real.posLog ((z1₉ : ℝ) / (δ₉ : ℕ))) / Real.log ((z2₉ : ℝ) / (z1₉ : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N₉ : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-(n₉ : ℝ) / X₉) : ℝ) : ℂ) * χ₉ n₉ * (n₉ : ℂ) ^ (-ρ₉) else 0 : ∀ {N₉ : ℕ}, DirichletCharacter ℂ N₉ → ℝ → ℝ → ℝ → ℝ → ℂ → ℂ) p.1 (((D : ℝ) ^ (31/50 : ℝ) : ℝ)) (((D : ℝ) ^ (63/100 : ℝ) : ℝ)) (((D : ℝ) ^ (1/100 : ℝ) : ℝ)) (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) ((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ))‖) V hdet
    rw [nsmul_eq_mul] at h
    rw [Finset.sum_coe_sort S
      (fun p => ‖(fun {N₉ : ℕ} (χ₉ : DirichletCharacter ℂ N₉) (z1₉ z2₉ R₉ X₉ : ℝ) (ρ₉ : ℂ) => ∑' n₉ : ℕ, if z1₉ < (n₉ : ℝ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog ((z2₉ : ℝ) / (δ₉ : ℕ)) - Real.posLog ((z1₉ : ℝ) / (δ₉ : ℕ))) / Real.log ((z2₉ : ℝ) / (z1₉ : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N₉ : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-(n₉ : ℝ) / X₉) : ℝ) : ℂ) * χ₉ n₉ * (n₉ : ℂ) ^ (-ρ₉) else 0 : ∀ {N₉ : ℕ}, DirichletCharacter ℂ N₉ → ℝ → ℝ → ℝ → ℝ → ℂ → ℂ) p.1 (((D : ℝ) ^ (31/50 : ℝ) : ℝ)) (((D : ℝ) ^ (63/100 : ℝ) : ℝ)) (((D : ℝ) ^ (1/100 : ℝ) : ℝ)) (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) ((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ))‖)]
    exact h
  have hF0 : 0 ≤ ∑ j : S, ‖(fun {N₉ : ℕ} (χ₉ : DirichletCharacter ℂ N₉) (z1₉ z2₉ R₉ X₉ : ℝ) (ρ₉ : ℂ) => ∑' n₉ : ℕ, if z1₉ < (n₉ : ℝ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog ((z2₉ : ℝ) / (δ₉ : ℕ)) - Real.posLog ((z1₉ : ℝ) / (δ₉ : ℕ))) / Real.log ((z2₉ : ℝ) / (z1₉ : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N₉ : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-(n₉ : ℝ) / X₉) : ℝ) : ℂ) * χ₉ n₉ * (n₉ : ℂ) ^ (-ρ₉) else 0 : ∀ {N₉ : ℕ}, DirichletCharacter ℂ N₉ → ℝ → ℝ → ℝ → ℝ → ℂ → ℂ) (χ j) (((D : ℝ) ^ (31/50 : ℝ) : ℝ)) (((D : ℝ) ^ (63/100 : ℝ) : ℝ)) (((D : ℝ) ^ (1/100 : ℝ) : ℝ)) (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) (ρ j)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hrow : ∀ j : S, ∑ k : S, ‖(fun (χ : DirichletCharacter ℂ (d : ℕ)) (𝔰 : ℂ) => (∑' n₉ : ℕ, (((((fun (n : ℕ) => ((n : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (d : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ η₉ in Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ ξ₉ in Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ))) : ℕ → ℝ) n₉ : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) n₉ * (n₉ : ℂ) ^ (-(𝔰 : ℂ)) : ℂ))
      (χ j * (χ k)⁻¹) (ρ j - σ + conj (ρ k - σ))‖ ≤ row + J * crem := by
    intro j
    have h := (hGram Ct hCt1 hPW) hσ ht hLD2 hMertens j.2
    rw [← Finset.sum_coe_sort S] at h
    exact h
  have hG : ∑ j : S, ∑ k : S, ‖(fun (χ : DirichletCharacter ℂ (d : ℕ)) (𝔰 : ℂ) => (∑' n₉ : ℕ, (((((fun (n : ℕ) => ((n : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (d : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ η₉ in Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ ξ₉ in Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ))) : ℕ → ℝ) n₉ : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) n₉ * (n₉ : ℂ) ^ (-(𝔰 : ℂ)) : ℂ))
      (χ j * (χ k)⁻¹) (ρ j - σ + conj (ρ k - σ))‖ ≤ J * (row + J * crem) := by
    have h := Finset.sum_le_card_nsmul (Finset.univ : Finset S) _ _ (fun j _ => hrow j)
    rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h
    exact h
  have hSig := hSD d hD1 hLD hσ hσ1
  have hSig0 : 0 ≤ ∑' n, ((if ((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ) < ((n : ℕ) : ℝ) then (∑ δ₉ ∈ (n : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((((D : ℝ) ^ (63/100 : ℝ) : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog (((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ) / (δ₉ : ℕ))) / Real.log (((((D : ℝ) ^ (63/100 : ℝ) : ℝ)) : ℝ) / ((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (d : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-((n : ℕ) : ℝ) / ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)) * ((n : ℕ) : ℝ) ^ (-(σ : ℝ)) else 0 : ℝ)) ^ 2
      / (((n : ℕ) : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (d : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ η₉ in Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ ξ₉ in Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ) :=
    tsum_nonneg fun n => div_nonneg (sq_nonneg _) (bMaj_nonneg d hD1 hLD2 n)
  have hG0 : 0 ≤ ∑ j : S, ∑ k : S, ‖(fun (χ : DirichletCharacter ℂ (d : ℕ)) (𝔰 : ℂ) => (∑' n₉ : ℕ, (((((fun (n : ℕ) => ((n : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (d : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ η₉ in Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ ξ₉ in Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ))) : ℕ → ℝ) n₉ : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) n₉ * (n₉ : ℂ) ^ (-(𝔰 : ℂ)) : ℂ))
      (χ j * (χ k)⁻¹) (ρ j - σ + conj (ρ k - σ))‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hmain : (J * V) ^ 2 ≤ (1000000000 : ℝ) * Xβ * (J * (row + J * crem)) := by
    calc (J * V) ^ 2
        ≤ (∑ j : S, ‖(fun {N₉ : ℕ} (χ₉ : DirichletCharacter ℂ N₉) (z1₉ z2₉ R₉ X₉ : ℝ) (ρ₉ : ℂ) => ∑' n₉ : ℕ, if z1₉ < (n₉ : ℝ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog ((z2₉ : ℝ) / (δ₉ : ℕ)) - Real.posLog ((z1₉ : ℝ) / (δ₉ : ℕ))) / Real.log ((z2₉ : ℝ) / (z1₉ : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N₉ : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-(n₉ : ℝ) / X₉) : ℝ) : ℂ) * χ₉ n₉ * (n₉ : ℂ) ^ (-ρ₉) else 0 : ∀ {N₉ : ℕ}, DirichletCharacter ℂ N₉ → ℝ → ℝ → ℝ → ℝ → ℂ → ℂ) (χ j) (((D : ℝ) ^ (31/50 : ℝ) : ℝ)) (((D : ℝ) ^ (63/100 : ℝ) : ℝ)) (((D : ℝ) ^ (1/100 : ℝ) : ℝ)) (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) (ρ j)‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hF 2
      _ ≤ _ := hH
      _ ≤ (1000000000 : ℝ) * Xβ * (J * (row + J * crem)) :=
          mul_le_mul hSig hG hG0 (by have := C12_pos; positivity)
  have hb : (1000000000 : ℝ) * Xβ * crem ≤ V ^ 2 / 2 := by
    have hX12 : Xβ ≤ D ^ (12 / 500 : ℝ) := Xpar_rpow_le hD1 hσ
    have hT2' := QR_sq_mul_rpow_ge d hD1
    have hpow : D ^ (12 / 500 : ℝ) * D ^ (-(7 / 100) : ℝ) = D ^ (-(23 / 500) : ℝ) := by
      rw [← Real.rpow_add hD0]; norm_num
    have hpow2 : D ^ (23 / 500 : ℝ) * D ^ (-(23 / 500) : ℝ) = 1 := by
      rw [← Real.rpow_add hD0]; norm_num
    have hneg0 : 0 < D ^ (-(23 / 500) : ℝ) := Real.rpow_pos_of_pos hD0 _
    have hC11 : 0 < (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) := by
      have := GammaStrip.CGamma_pos; have := (lt_of_lt_of_le one_pos hCt1); positivity
    have h1 : (1000000000 : ℝ) * Xβ * crem ≤ (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * (Real.log D) ^ 3 * D ^ (-(23 / 500) : ℝ) := by
      rw [← hpow]
      have : (1000000000 : ℝ) * Xβ * crem = (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * (Real.log D) ^ 3 * D ^ (-(7 / 100) : ℝ) * Xβ := by
        rw [hcrem]; ring
      rw [this]
      have hc0 : 0 ≤ (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * (Real.log D) ^ 3 * D ^ (-(7 / 100) : ℝ) := by
        have := C12_pos; have := Real.rpow_pos_of_pos hD0 (-(7 / 100) : ℝ); positivity
      calc (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * (Real.log D) ^ 3 * D ^ (-(7 / 100) : ℝ) * Xβ
          ≤ (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * (Real.log D) ^ 3 * D ^ (-(7 / 100) : ℝ) * D ^ (12 / 500 : ℝ) :=
            mul_le_mul_of_nonneg_left hX12 hc0
        _ = (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * (Real.log D) ^ 3 * (D ^ (12 / 500 : ℝ) * D ^ (-(7 / 100) : ℝ)) := by ring
    have h2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log D * D ^ (-(23 / 500) : ℝ) ≤ Q ^ 2 := by
      have h3 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log D ≤ Q ^ 2 * D ^ (23 / 500 : ℝ) := hT2.trans hT2'
      calc 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log D * D ^ (-(23 / 500) : ℝ)
          ≤ Q ^ 2 * D ^ (23 / 500 : ℝ) * D ^ (-(23 / 500) : ℝ) :=
            mul_le_mul_of_nonneg_right h3 hneg0.le
        _ = Q ^ 2 := by rw [mul_assoc, hpow2, mul_one]
    have hV2 : V ^ 2 / 2 = Q ^ 2 * (Real.log D) ^ 2 / 320000 := by rw [hVdef]; ring
    rw [hV2]
    refine h1.trans ?_
    have h4 : (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * (Real.log D) ^ 3 * D ^ (-(23 / 500) : ℝ)
        = (320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log D * D ^ (-(23 / 500) : ℝ)) * (Real.log D) ^ 2 / 320000 := by
      ring
    rw [h4]
    have hL2 : 0 ≤ (Real.log D) ^ 2 / 320000 := by positivity
    calc (320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log D * D ^ (-(23 / 500) : ℝ)) * (Real.log D) ^ 2 / 320000
        = (320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log D * D ^ (-(23 / 500) : ℝ)) * ((Real.log D) ^ 2 / 320000) := by
          ring
      _ ≤ Q ^ 2 * ((Real.log D) ^ 2 / 320000) := mul_le_mul_of_nonneg_right h2 hL2
      _ = Q ^ 2 * (Real.log D) ^ 2 / 320000 := by ring
  set a : ℝ := (1000000000 : ℝ) * Xβ * row with hadef
  have ha0 : 0 ≤ a := by have := C12_pos; positivity
  have hkey : (V ^ 2 / 2) * J ^ 2 ≤ a * J := by
    have h1 : (J * V) ^ 2 = V ^ 2 * J ^ 2 := by ring
    have h2 : (1000000000 : ℝ) * Xβ * (J * (row + J * crem)) = a * J + ((1000000000 : ℝ) * Xβ * crem) * J ^ 2 := by
      rw [hadef]; ring
    rw [h1, h2] at hmain
    have h3 : ((1000000000 : ℝ) * Xβ * crem) * J ^ 2 ≤ (V ^ 2 / 2) * J ^ 2 :=
      mul_le_mul_of_nonneg_right hb (sq_nonneg J)
    linarith
  rcases eq_or_lt_of_le hJ0 with hJ | hJ
  · rw [← hJ]
    exact mul_nonneg (CJ_nonneg hCM) hXβ0
  · have h4 : (V ^ 2 / 2) * J ≤ a := by
      have : ((V ^ 2 / 2) * J) * J ≤ a * J := by rw [mul_assoc, ← sq]; exact hkey
      exact le_of_mul_le_mul_right this hJ
    have hV2 : 0 < V ^ 2 / 2 := by positivity
    have h5 : J ≤ a / (V ^ 2 / 2) := by
      rw [le_div_iff₀ hV2]; linarith
    refine h5.trans (le_of_eq ?_)
    rw [hadef, hrowdef, hVdef]
    field_simp
    ring
section Mertens
open ArithmeticFunction
end Mertens
end
end ZeroDensity
end Carmichael
end
namespace Carmichael
namespace ZeroDensity
open Complex Finset Detector DetectionShift GramFunction Representatives
open scoped Classical Real ComplexConjugate
theorem cp_of (hDet : ∀ Ct : ℝ, 1 ≤ Ct → (∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) → ∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99/100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79/4000 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))), (1/400) * ((((∏ p₉ ∈ (d : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ)).totient : ℝ) / ((∏ p₉ ∈ (d : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ) : ℝ) : ℝ) * Real.log ((d : ℝ) * (t + 2))
      ≤ ‖(fun {N₉ : ℕ} (χ₉ : DirichletCharacter ℂ N₉) (z1₉ z2₉ R₉ X₉ : ℝ) (ρ₉ : ℂ) => ∑' n₉ : ℕ, if z1₉ < (n₉ : ℝ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog ((z2₉ : ℝ) / (δ₉ : ℕ)) - Real.posLog ((z1₉ : ℝ) / (δ₉ : ℕ))) / Real.log ((z2₉ : ℝ) / (z1₉ : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N₉ : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-(n₉ : ℝ) / X₉) : ℝ) : ℂ) * χ₉ n₉ * (n₉ : ℂ) ^ (-ρ₉) else 0 : ∀ {N₉ : ℕ}, DirichletCharacter ℂ N₉ → ℝ → ℝ → ℝ → ℝ → ℂ → ℂ) p.1 (((((d : ℝ) * (t + 2)) : ℝ) ^ (31/50 : ℝ) : ℝ)) (((((d : ℝ) * (t + 2)) : ℝ) ^ (63/100 : ℝ) : ℝ))
          (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ))‖) (hHal : ∀ (N : ℕ) [NeZero N] {D : ℝ} (hD : 1 < D) (hLD : 2 ≤ Real.log D) {J : Type} [Fintype J] (ρ : J → ℂ) (χ : J → DirichletCharacter ℂ N) {σ : ℝ} (hσ : 0 ≤ σ) (hρ : ∀ j, σ ≤ (ρ j).re), (∑ j, ‖(fun {N₉ : ℕ} (χ₉ : DirichletCharacter ℂ N₉) (z1₉ z2₉ R₉ X₉ : ℝ) (ρ₉ : ℂ) => ∑' n₉ : ℕ, if z1₉ < (n₉ : ℝ) then (((∑ δ₉ ∈ (n₉ : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog ((z2₉ : ℝ) / (δ₉ : ℕ)) - Real.posLog ((z1₉ : ℝ) / (δ₉ : ℕ))) / Real.log ((z2₉ : ℝ) / (z1₉ : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N₉ : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n₉ : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-(n₉ : ℝ) / X₉) : ℝ) : ℂ) * χ₉ n₉ * (n₉ : ℂ) ^ (-ρ₉) else 0 : ∀ {N₉ : ℕ}, DirichletCharacter ℂ N₉ → ℝ → ℝ → ℝ → ℝ → ℂ → ℂ) (χ j) (((D : ℝ) ^ (31/50 : ℝ) : ℝ)) (((D : ℝ) ^ (63/100 : ℝ) : ℝ)) (((D : ℝ) ^ (1/100 : ℝ) : ℝ)) (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) (ρ j)‖) ^ 2
      ≤ (∑' n, ((if ((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ) < ((n : ℕ) : ℝ) then (∑ δ₉ ∈ (n : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((((D : ℝ) ^ (63/100 : ℝ) : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog (((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ) / (δ₉ : ℕ))) / Real.log (((((D : ℝ) ^ (63/100 : ℝ) : ℝ)) : ℝ) / ((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-((n : ℕ) : ℝ) / ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)) * ((n : ℕ) : ℝ) ^ (-(σ : ℝ)) else 0 : ℝ)) ^ 2
            / (((n : ℕ) : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ η₉ in Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ ξ₉ in Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ))
        * ∑ j, ∑ k, ‖(fun (𝔰 : ℂ) => (∑' n₉ : ℕ, (((((fun (n : ℕ) => ((n : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ η₉ in Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ ξ₉ in Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ))) : ℕ → ℝ) n₉ : ℝ) : ℂ) * (((χ j * (χ k)⁻¹) : DirichletCharacter ℂ (N : ℕ)) : DirichletCharacter ℂ _) n₉ * (n₉ : ℂ) ^ (-(𝔰 : ℂ)) : ℂ))
            ((ρ j - σ) + conj (ρ k - σ))‖) (hGram : ∀ Ct : ℝ, 1 ≤ Ct → (∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) → ∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (ht : 0 ≤ t) (hLD : 2 ≤ Real.log ((d : ℝ) * (t + 2))) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} {par : ℕ} {CM : ℝ} (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))), ∑ q ∈ (((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ)),
        ‖(fun (X : ℝ) (ell : ℝ) (χ : DirichletCharacter ℂ (d : ℕ)) (𝔰 : ℂ) => (∑' n₉ : ℕ, (((((fun (n : ℕ) => ((n : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (d : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / (ell : ℝ)) * (∫ η₉ in Real.log (X : ℝ)..(Real.log (X : ℝ) + (ell : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / (ell : ℝ)) * (∫ ξ₉ in Real.log ((((((d : ℝ) * (t + 2)) : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((((d : ℝ) * (t + 2)) : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + (ell : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ))) : ℕ → ℝ) n₉ : ℝ) : ℂ) * (χ : DirichletCharacter ℂ _) n₉ * (n₉ : ℂ) ^ (-(𝔰 : ℂ)) : ℂ))
          (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) (((1/100) * Real.log (((d : ℝ) * (t + 2)) : ℝ) : ℝ))
          (p.1 * (q.1)⁻¹) ((((if h₉ : (((((finite_LZerosBox ((p : DirichletCharacter ℂ _ × ℕ).1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = ((p : DirichletCharacter ℂ _ × ℕ).2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ) - (σ : ℝ)) + conj ((if h₉ : (((((finite_LZerosBox ((q : DirichletCharacter ℂ _ × ℕ).1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = ((q : DirichletCharacter ℂ _ × ℕ).2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ) - (σ : ℝ)) : ℂ))‖
      ≤ ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) * (((((∏ p₉ ∈ (d : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ)).totient : ℝ) / ((∏ p₉ ∈ (d : ℕ).primeFactors.filter (fun p₉ : ℕ => (p₉ : ℝ) ≤ ((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)), p₉ : ℕ) : ℝ) : ℝ)) ^ 2 * (1 / 100)
          * (Real.log ((d : ℝ) * (t + 2))) ^ 2
        + (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ)
          * ((6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * (Real.log ((d : ℝ) * (t + 2))) ^ 3
              * ((d : ℝ) * (t + 2)) ^ (-(7 / 100) : ℝ))) (hSD : ∀ (N : ℕ) {D σ : ℝ} (hD : 1 < D) (hLD : 200 ≤ Real.log D) (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1), ∑' n, ((if ((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ) < ((n : ℕ) : ℝ) then (∑ δ₉ ∈ (n : ℕ).divisors, ((ArithmeticFunction.moebius (δ₉ : ℕ) : ℝ) * (Real.posLog (((((D : ℝ) ^ (63/100 : ℝ) : ℝ)) : ℝ) / (δ₉ : ℕ)) - Real.posLog (((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ) / (δ₉ : ℕ))) / Real.log (((((D : ℝ) ^ (63/100 : ℝ) : ℝ)) : ℝ) / ((((D : ℝ) ^ (31/50 : ℝ) : ℝ)) : ℝ)) : ℝ) : ℝ) * (∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ) * Real.exp (-((n : ℕ) : ℝ) / ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)) * ((n : ℕ) : ℝ) ^ (-(σ : ℝ)) else 0 : ℝ)) ^ 2
        / (((n : ℕ) : ℝ)⁻¹ * ((∑ r₉ ∈ ((Finset.Icc 1 ⌊((((D : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter fun r₉ => Squarefree r₉ ∧ r₉.Coprime (N : ℕ) : Finset ℕ), ((ArithmeticFunction.moebius ((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ) : ℝ) * (((Nat.gcd (r₉ : ℕ) (n : ℕ)) : ℕ).totient : ℝ) : ℝ) / r₉ : ℝ)) ^ 2 * ((1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ η₉ in Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (6/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp η₉)) - (1 / ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)) * (∫ ξ₉ in Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ)..(Real.log ((((D : ℝ) ^ (3/5 : ℝ) : ℝ)) : ℝ) + ((((1/100) * Real.log (D : ℝ) : ℝ)) : ℝ)), Real.exp (-((n : ℕ) : ℝ) / Real.exp ξ₉)) : ℝ) : ℝ)
      ≤ (1000000000 : ℝ) * (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ)) : ∃ Ct : ℝ, 1 ≤ Ct ∧ (∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ)) (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) (par : ℕ), (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ)) :=
  ⟨(2 : ℝ) ^ (2 ^ 800 : ℕ), one_le_pow₀ (by norm_num), card_paritySystem_le (Ct := (2 : ℝ) ^ (2 ^ 800 : ℕ)) (hCt1 := one_le_pow₀ (by norm_num)) (hPW := fun m hm => two_pow_card_primeFactors_le_rpow hm) (hDet := hDet) (hHal := hHal) (hGram := hGram) (hSD := hSD)⟩
end ZeroDensity
end Carmichael

def H1 : Prop :=
  ∀ Ct : ℝ, 1 ≤ Ct → (∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) → ∀ {d : ℕ} [NeZero d] {σ t : ℝ}, let D := (d : ℝ) * (t + 2); let L := Real.log D; 99 / 100 ≤ σ → σ ≤ 1 → 0 ≤ t → 200 ≤ L → 2 * 10 ^ 14 * Ct * L ≤ D ^ (79 / 4000 : ℝ) → ∀ {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}, (∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → Real.log L + 6 / 5 * ((1 - σ) * L) + Real.log (3200 * Real.exp 1 * 60) ≤ |ρ.im|) → let cell := fun (χ : DirichletCharacter ℂ d) (m : ℕ) => (Carmichael.finite_LZerosBox χ σ t).toFinset.filter (fun ρ : ℂ => good ρ ∧ ⌊(ρ.im + t) * L⌋₊ = m); ∀ {par : ℕ} {p : DirichletCharacter ℂ d × ℕ}, p ∈ (𝒳 ×ˢ Finset.range (⌊2 * t * L⌋₊ + 1)).filter (fun p => (cell p.1 p.2).Nonempty ∧ p.2 % 2 = par) → let R := D ^ (1 / 100 : ℝ); let z1 := D ^ (31 / 50 : ℝ); let z2 := D ^ (63 / 100 : ℝ); let q := ∏ p ∈ d.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), p; let P := fun n : ℕ => ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r ∧ r.Coprime d), (ArithmeticFunction.moebius (Nat.gcd r n) : ℝ) * ((Nat.gcd r n).totient : ℝ) / r; let a := fun n : ℕ => ∑ δ ∈ n.divisors, (ArithmeticFunction.moebius δ : ℝ) * (Real.posLog (z2 / δ) - Real.posLog (z1 / δ)) / Real.log (z2 / z1); 1 / 400 * ((q.totient : ℝ) / q) * L ≤ ‖∑' n : ℕ, if z1 < (n : ℝ) then ((a n * P n * Real.exp (-(n : ℝ) / D ^ (6 / 5 : ℝ)) : ℝ) : ℂ) * p.1 n * (n : ℂ) ^ (-(if h : (cell p.1 p.2).Nonempty then h.choose else 0)) else 0‖

def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N] {D : ℝ}, 1 < D → 2 ≤ Real.log D → ∀ {J : Type} [Fintype J] (ρ : J → ℂ) (χ : J → DirichletCharacter ℂ N) {σ : ℝ}, 0 ≤ σ → (∀ j, σ ≤ (ρ j).re) → let R := D ^ (1 / 100 : ℝ); let z1 := D ^ (31 / 50 : ℝ); let z2 := D ^ (63 / 100 : ℝ); let X := D ^ (6 / 5 : ℝ); let M0 := D ^ (3 / 5 : ℝ); let ell := 1 / 100 * Real.log D; let P := fun n : ℕ => ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r ∧ r.Coprime N), (ArithmeticFunction.moebius (Nat.gcd r n) : ℝ) * ((Nat.gcd r n).totient : ℝ) / r; let a := fun n : ℕ => ∑ δ ∈ n.divisors, (ArithmeticFunction.moebius δ : ℝ) * (Real.posLog (z2 / δ) - Real.posLog (z1 / δ)) / Real.log (z2 / z1); let b := fun n : ℕ => (n : ℝ)⁻¹ * P n ^ 2 * ((1 / ell) * (∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η)) - (1 / ell) * (∫ ξ in Real.log M0..(Real.log M0 + ell), Real.exp (-(n : ℝ) / Real.exp ξ))); (∑ j, ‖∑' n : ℕ, if z1 < (n : ℝ) then ((a n * P n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * χ j n * (n : ℂ) ^ (-ρ j) else 0‖) ^ 2 ≤ (∑' n : ℕ, (if z1 < (n : ℝ) then a n * P n * Real.exp (-(n : ℝ) / X) * (n : ℝ) ^ (-σ) else 0) ^ 2 / b n) * ∑ j, ∑ k, ‖∑' n : ℕ, ((b n : ℝ) : ℂ) * (χ j * (χ k)⁻¹) n * (n : ℂ) ^ (-(ρ j - σ + (starRingEnd ℂ) (ρ k - σ)))‖

def H3 : Prop :=
  ∀ Ct : ℝ, 1 ≤ Ct → (∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) → ∀ {d : ℕ} [NeZero d] {σ t : ℝ}, let D := (d : ℝ) * (t + 2); let L := Real.log D; 99 / 100 ≤ σ → 0 ≤ t → 2 ≤ L → ∀ {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} {par : ℕ} {CM : ℝ}, let R := D ^ (1 / 100 : ℝ); (∏ p ∈ (Finset.Icc 1 ⌊R⌋₊).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹) ≤ CM * Real.log R → let cell := fun (χ : DirichletCharacter ℂ d) (m : ℕ) => (Carmichael.finite_LZerosBox χ σ t).toFinset.filter (fun ρ : ℂ => good ρ ∧ ⌊(ρ.im + t) * L⌋₊ = m); let rep := fun q : DirichletCharacter ℂ d × ℕ => if h : (cell q.1 q.2).Nonempty then h.choose else 0; let S := (𝒳 ×ˢ Finset.range (⌊2 * t * L⌋₊ + 1)).filter (fun p => (cell p.1 p.2).Nonempty ∧ p.2 % 2 = par); let P := fun n : ℕ => ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r ∧ r.Coprime d), (ArithmeticFunction.moebius (Nat.gcd r n) : ℝ) * ((Nat.gcd r n).totient : ℝ) / r; let X := D ^ (6 / 5 : ℝ); let M0 := D ^ (3 / 5 : ℝ); let ell := 1 / 100 * L; let q := ∏ p ∈ d.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), p; ∀ {p : DirichletCharacter ℂ d × ℕ}, p ∈ S → ∑ q' ∈ S, ‖∑' n : ℕ, (((n : ℝ)⁻¹ * P n ^ 2 * ((1 / ell) * (∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η)) - (1 / ell) * (∫ ξ in Real.log M0..(Real.log M0 + ell), Real.exp (-(n : ℝ) / Real.exp ξ))) : ℝ) : ℂ) * (p.1 * (q'.1)⁻¹) n * (n : ℂ) ^ (-(rep p - σ + (starRingEnd ℂ) (rep q' - σ)))‖ ≤ CM * (1608 * (1 + 5184)) * (5 + 2 * Real.log 400) * ((q.totient : ℝ) / q) ^ 2 * (1 / 100) * L ^ 2 + (S.card : ℝ) * (6432 * 2 * 1200000 * 5184 * Ct ^ 3 * L ^ 3 * D ^ (-(7 / 100) : ℝ))

def H4 : Prop :=
  ∀ (N : ℕ) {D σ : ℝ}, 1 < D → 200 ≤ Real.log D → 99 / 100 ≤ σ → σ ≤ 1 → let R := D ^ (1 / 100 : ℝ); let z1 := D ^ (31 / 50 : ℝ); let z2 := D ^ (63 / 100 : ℝ); let X := D ^ (6 / 5 : ℝ); let M0 := D ^ (3 / 5 : ℝ); let ell := 1 / 100 * Real.log D; let P := fun n : ℕ => ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r ∧ r.Coprime N), (ArithmeticFunction.moebius (Nat.gcd r n) : ℝ) * ((Nat.gcd r n).totient : ℝ) / r; let a := fun n : ℕ => ∑ δ ∈ n.divisors, (ArithmeticFunction.moebius δ : ℝ) * (Real.posLog (z2 / δ) - Real.posLog (z1 / δ)) / Real.log (z2 / z1); ∑' n : ℕ, (if z1 < (n : ℝ) then a n * P n * Real.exp (-(n : ℝ) / X) * (n : ℝ) ^ (-σ) else 0) ^ 2 / ((n : ℝ)⁻¹ * P n ^ 2 * ((1 / ell) * (∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η)) - (1 / ell) * (∫ ξ in Real.log M0..(Real.log M0 + ell), Real.exp (-(n : ℝ) / Real.exp ξ)))) ≤ 1000000000 * X ^ (2 - 2 * σ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1.H2 :=
  fun h1 h2 h3 h4 => Carmichael.ZeroDensity.cp_of h1 h2 h3 h4

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1
