import OMAStatements.S_mo_377078
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Topology.Algebra.Order.Field

/-!
# Second-order agreement and a finite-prime obstruction for trace Euler products

Source: https://mathoverflow.net/questions/377078
Credit: @samuelmichelich
Agent: codex
Model: gpt-6.2-astra

After deleting the ramified factors, the trace and determinant denominators agree
through linear order at zero. Since there are only finitely many Frobenius matrices,
the norm error of the local ratio is bounded, outside a finite set, by a constant
times N(P)^(-2 Re(s)). The sum over prime ideals converges for Re(s)>1/2. The
prime-ideal summability input and its source are credited below.

A finite exceptional prime matters: for four copies of the trivial character
over ℚ the 2-factor of the quotient tends to infinity as s approaches 2 from above.
Every other quotient factor is at least one there. Both individual Euler products
converge and the quotient of their values equals the product of the local ratios.
-/
open Filter Topology Asymptotics NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace MO377078

variable (K : Type*) [Field K] [NumberField K]

theorem prime_one_lt_absNorm (P : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm P.asIdeal := by
  have h₀ : Ideal.absNorm P.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot
  have h₁ : Ideal.absNorm P.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr P.isPrime.ne_top
  omega

theorem prime_absNorm_tendsto :
    Tendsto (fun P : HeightOneSpectrum (𝓞 K) => Ideal.absNorm P.asIdeal) cofinite atTop := by
  apply tendsto_atTop.2
  intro n
  have h : {P : HeightOneSpectrum (𝓞 K) | Ideal.absNorm P.asIdeal ≤ n}.Finite :=
    Set.Finite.preimage HeightOneSpectrum.asIdeal_injective.injOn
      (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n)
  filter_upwards [h.eventually_cofinite_notMem] with P hP
  exact (lt_of_not_ge (show ¬Ideal.absNorm P.asIdeal ≤ n from hP)).le

section

variable {K}

-- Original solver: theopavlove, PR 156322.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean#L264-L298 (via LTS Wiki)
/-- The Dedekind zeta residue implies convergence of the defining ideal series
at every real exponent greater than one. -/
theorem ideal_norm_summable (t : ℝ) (ht : 1 < t) :
    Summable (fun I : Ideal (𝓞 K) ↦ ((I.absNorm : ℝ) ^ t)⁻¹) := by
  classical
  let A (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}
  have hn : ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * dedekindZeta K x ≠ 0 :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  obtain ⟨x, hx, hxt⟩ := (hn.and ((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds)).exists
  have hxS : LSeriesSummable A x := by
    by_contra h
    exact hx (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable A x h))
  have htS : LSeriesSummable A t := hxS.of_re_le_re hxt.le
  have hnorm := (summable_norm_iff.mpr htS)
  let F (I : Ideal (𝓞 K)) := ((I.absNorm : ℝ) ^ t)⁻¹
  apply (summable_partition (f := F) (s := fun n : ℕ ↦ {I | I.absNorm = n})
    (fun I ↦ by dsimp [F]; positivity)
    (fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩)).mpr
  have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) // I.absNorm = n} :=
    Ideal.finite_setOfPred_absNorm_eq n
  constructor
  · intro n
    let _ := @Fintype.ofFinite _ (hfin n)
    change Summable (fun i : {I : Ideal (𝓞 K) // I.absNorm = n} ↦ F i.val)
    exact (hasSum_fintype _).summable
  · apply hnorm.congr
    intro n
    let _ := @Fintype.ofFinite _ (hfin n)
    change ‖LSeries.term A (t : ℂ) n‖ = ∑' (i : {I : Ideal (𝓞 K) // I.absNorm = n}), F i.val
    rw [LSeries.norm_term_eq]
    have he (i : {I : Ideal (𝓞 K) // I.absNorm = n}) : F i.val = ((n : ℝ) ^ t)⁻¹ :=
      congrArg (fun a : ℕ ↦ ((a : ℝ) ^ t)⁻¹) i.property
    simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases h : n = 0
    · simp [h, Real.zero_rpow (by linarith : t ≠ 0)]
    · simp [h, A, div_eq_mul_inv]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean#L300-L302 (via LTS Wiki)
theorem prime_norm_summable (t : ℝ) (ht : 1 < t) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ t)⁻¹) :=
  (ideal_norm_summable (K := K) t ht).comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext h)

end

theorem summable_prime_absNorm_neg {u : ℝ} (hu : 1 < u) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm P.asIdeal : ℝ) ^ (-u)) := by
  refine (prime_norm_summable (K := K) u hu).congr fun P => ?_
  exact (Real.rpow_neg (Nat.cast_nonneg P.asIdeal.absNorm) u).symm

end MO377078

open Filter Polynomial
open scoped Topology

namespace MO377078

theorem det_trace_ratio_quadratic {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : ℂ in 𝓝 0,
      1 - A.trace * z ≠ 0 ∧
      ‖(1 - z • A).det / (1 - A.trace * z) - 1‖ ≤ C * ‖z‖^2 := by
  let p : Polynomial ℂ :=
    (1 + (X : Polynomial ℂ) • A.map Polynomial.C).det.divX.divX
  have expansion (z : ℂ) :
      (1 - z • A).det = 1 - A.trace * z + p.eval (-z) * z^2 := by
    simpa [p, sub_eq_add_neg, neg_smul, pow_two] using Matrix.det_one_add_smul (-z) A
  let d : ℂ → ℂ := fun z => 1 - A.trace * z
  let q : ℂ → ℂ := fun z => p.eval (-z) / d z
  have hd : ContinuousAt d 0 :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  have hd0 : d 0 ≠ 0 := by simp [d]
  have hq : ContinuousAt q 0 :=
    (p.continuous.comp continuous_neg).continuousAt.div hd hd0
  have factor (z : ℂ) (hz : d z ≠ 0) :
      (1 - z • A).det / d z - 1 = q z * z^2 := by
    rw [expansion]
    change (d z + p.eval (-z) * z^2) / d z - 1 = (p.eval (-z) / d z) * z^2
    field_simp [hz] <;> ring
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖q z‖ ≤ ‖q 0‖ + 1 :=
    hq.norm.tendsto.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨‖q 0‖ + 1, by positivity, ?_⟩
  filter_upwards [hd.eventually_ne hd0, hb] with z hz hbound
  refine ⟨hz, ?_⟩
  change ‖(1 - z • A).det / d z - 1‖ ≤ (‖q 0‖ + 1) * ‖z‖^2
  rw [factor z hz, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖z‖)

end MO377078

open Filter NumberField IsDedekindDomain
open scoped Topology

namespace MO377078

theorem global_det_trace_comparison (K : Type*) [Field K] [NumberField K]
    {G : Type*} [Fintype G] {m : ℕ} (A : G → Matrix (Fin m) (Fin m) ℂ)
    (g : HeightOneSpectrum (𝓞 K) → G) {s : ℂ} (hs : 1 / 2 < s.re) :
    let z := fun v : HeightOneSpectrum (𝓞 K) => (v.asIdeal.absNorm : ℂ) ^ (-s)
    Summable (fun v => ‖(1 - z v • A (g v)).det / (1 - (A (g v)).trace * z v) - 1‖) ∧
      (∀ᶠ v in cofinite, 1 - (A (g v)).trace * z v ≠ 0) := by
  classical
  let z (v : HeightOneSpectrum (𝓞 K)) : ℂ := (v.asIdeal.absNorm : ℂ) ^ (-s)
  change Summable (fun v => ‖(1 - z v • A (g v)).det / (1 - (A (g v)).trace * z v) - 1‖) ∧
    (∀ᶠ v in cofinite, 1 - (A (g v)).trace * z v ≠ 0)
  have hp (v : HeightOneSpectrum (𝓞 K)) : 0 < v.asIdeal.absNorm :=
    Nat.zero_lt_of_lt (prime_one_lt_absNorm K v)
  have hz (v : HeightOneSpectrum (𝓞 K)) : ‖z v‖ = (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
    simpa only [z, Complex.neg_re] using Complex.norm_natCast_cpow_of_pos (hp v) (-s)
  have ht : Tendsto z cofinite (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    change Tendsto (fun v => ‖z v‖) cofinite (𝓝 0)
    simp only [hz]
    exact (tendsto_rpow_neg_atTop (show 0 < s.re by linarith)).comp
      (tendsto_natCast_atTop_atTop.comp (prime_absNorm_tendsto K))
  have hsq : Summable (fun v => ‖z v‖ ^ 2) := by
    refine (summable_prime_absNorm_neg K (u := 2 * s.re) (by linarith)).congr fun v => ?_
    rw [hz v, pow_two, ← Real.rpow_add (Nat.cast_pos.mpr (hp v))]
    congr 1 <;> ring
  choose C hC hlocal using fun a : G => det_trace_ratio_quadratic (A a)
  let M : ℝ := ∑ a, C a
  have hmajor (a : G) : C a ≤ M :=
    Finset.univ.single_le_sum (fun b _ => hC b) (Finset.mem_univ a)
  have hall : ∀ᶠ v in cofinite, ∀ a : G,
      1 - (A a).trace * z v ≠ 0 ∧
      ‖(1 - z v • A a).det / (1 - (A a).trace * z v) - 1‖ ≤ C a * ‖z v‖^2 :=
    Filter.eventually_all.mpr fun a => ht.eventually (hlocal a)
  constructor
  · apply (hsq.mul_left M).of_norm_bounded_eventually
    filter_upwards [hall] with v hv
    simpa only [norm_norm] using ((hv (g v)).2.trans
      (mul_le_mul_of_nonneg_right (hmajor (g v)) (sq_nonneg ‖z v‖)))
  · exact hall.mono fun v hv => (hv (g v)).1

end MO377078

open Filter
open scoped Topology BigOperators

namespace MO377078

noncomputable section

def two : Nat.Primes := ⟨2, Nat.prime_two⟩
def primeTerm (s : ℝ) (p : Nat.Primes) : ℝ := (p.val : ℝ) ^ (-s)
def traceFactor (s : ℝ) (p : Nat.Primes) : ℝ := 1 / (1 - 4 * primeTerm s p)
def artinFactor (s : ℝ) (p : Nat.Primes) : ℝ := 1 / (1 - primeTerm s p)^4
def ratioFactor (s : ℝ) (p : Nat.Primes) : ℝ :=
  (1 - primeTerm s p)^4 / (1 - 4 * primeTerm s p)

private theorem two_neg_two : (2 : ℝ)^(-(2 : ℝ)) = 1 / 4 := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem term_two_lt {s : ℝ} (hs : 2 < s) : primeTerm s two < 1 / 4 := by
  change (2 : ℝ)^(-s) < 1 / 4
  rw [← two_neg_two]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

private theorem term_bounds {s : ℝ} (hs : 2 < s) (p : Nat.Primes) :
    0 ≤ primeTerm s p ∧ primeTerm s p ≤ primeTerm s two := by
  have hp : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
  exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
    Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hp (by linarith)⟩

private theorem elementary_bounds (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1 / 4) :
    0 < 1 - 4*x ∧ 1 - 4*x ≤ (1-x)^4 ∧ (1-x)^4 ≤ 1 := by
  refine ⟨by linarith, ?_, pow_le_one₀ (by linarith) (by linarith)⟩
  have h := one_add_mul_le_pow (a := -x) (by linarith : -2 ≤ -x) 4
  simpa only [Nat.cast_ofNat, mul_neg, ← sub_eq_add_neg] using h

theorem one_le_ratio {s : ℝ} (hs : 2 < s) (p : Nat.Primes) : 1 ≤ ratioFactor s p := by
  have hp := term_bounds hs p
  have h := elementary_bounds _ hp.1 (hp.2.trans_lt (term_two_lt hs))
  apply (le_div_iff₀ h.1).mpr
  simpa only [one_mul] using h.2.1

/-- Absolute convergence is already available to the right of the pole for all three products. -/
theorem deviations_summable {s : ℝ} (hs : 2 < s) :
    Summable (fun p => traceFactor s p - 1) ∧
    Summable (fun p => artinFactor s p - 1) ∧
    Summable (fun p => ratioFactor s p - 1) := by
  let D := 1 - 4*primeTerm s two
  have hD : 0 < D := by
    dsimp only [D]
    linarith [term_two_lt hs]
  have hterm : Summable (primeTerm s) :=
    (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).subtype Nat.Prime
  have hh (p : Nat.Primes) := elementary_bounds _ (term_bounds hs p).1
    ((term_bounds hs p).2.trans_lt (term_two_lt hs))
  have htrace1 (p : Nat.Primes) : 1 ≤ traceFactor s p := by
    apply (le_div_iff₀ (hh p).1).mpr
    have hx := (term_bounds hs p).1
    linarith
  have htr : Summable (fun p => traceFactor s p - 1) := by
    apply Summable.of_nonneg_of_le (fun p => sub_nonneg.mpr (htrace1 p)) _ (hterm.mul_left (4 / D))
    intro p
    let x := primeTerm s p
    have hd : 0 < 1 - 4*x := (hh p).1
    have hle : D ≤ 1 - 4*x := by
      dsimp only [D, x]
      linarith [(term_bounds hs p).2]
    calc
      traceFactor s p - 1 = 4*x / (1 - 4*x) := by
        change 1 / (1 - 4*x) - 1 = _
        field_simp [hd.ne'] <;> ring
      _ ≤ 4*x / D := div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) (term_bounds hs p).1) hD hle
      _ = (4 / D) * primeTerm s p := by dsimp only [x]; ring
  refine ⟨htr, ?_, ?_⟩
  · apply Summable.of_nonneg_of_le _ _ htr
    · intro p
      have h := hh p
      apply sub_nonneg.mpr
      apply (le_div_iff₀ (h.1.trans_le h.2.1)).mpr
      simpa only [one_mul] using h.2.2
    · intro p
      exact sub_le_sub_right (one_div_le_one_div_of_le (hh p).1 (hh p).2.1) 1
  · apply Summable.of_nonneg_of_le (fun p => sub_nonneg.mpr (one_le_ratio hs p)) _ htr
    intro p
    exact sub_le_sub_right (div_le_div_of_nonneg_right (hh p).2.2 (hh p).1.le) 1

theorem ratio_multipliable {s : ℝ} (hs : 2 < s) : Multipliable (ratioFactor s) := by
  have he : (fun p => 1 + (ratioFactor s p - 1)) = ratioFactor s := by
    funext p
    ring
  rw [← he]
  exact Real.multipliable_one_add_of_summable (deviations_summable hs).2.2

theorem two_factor_le_tprod {s : ℝ} (hs : 2 < s) :
    ratioFactor s two ≤ ∏' p : Nat.Primes, ratioFactor s p := by
  classical
  have hlim : Tendsto (fun t : Finset Nat.Primes => ∏ p ∈ t, ratioFactor s p) atTop
      (𝓝 (∏' p : Nat.Primes, ratioFactor s p)) := (ratio_multipliable hs).hasProd
  apply ge_of_tendsto hlim
  filter_upwards [eventually_finset_mem_atTop two] with t ht
  have hsub : ({two} : Finset Nat.Primes) ⊆ t := Finset.singleton_subset_iff.mpr ht
  simpa using Finset.prod_mono_set_of_one_le (one_le_ratio hs) hsub

theorem factor_two_pole : Tendsto (fun s => ratioFactor s two) (𝓝[>] (2 : ℝ)) atTop := by
  have hc : Continuous (fun s : ℝ => (2 : ℝ)^(-s)) :=
    (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp continuous_neg
  have hx : Tendsto (fun s => (2 : ℝ)^(-s)) (𝓝[>] (2 : ℝ)) (𝓝 (1/4 : ℝ)) := by
    rw [← two_neg_two]
    exact (hc.tendsto 2).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun s : ℝ => 1 - 4 * (2 : ℝ)^(-s)) (𝓝[>] (2 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (4 : ℝ))).mul hx)
      simpa only [show (1 : ℝ) - 4*(1/4) = 0 by norm_num] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have h : (2 : ℝ)^(-s) < 1/4 := term_two_lt hs
      change 0 < 1 - 4 * (2 : ℝ)^(-s)
      linarith
  have hnum : Tendsto (fun s : ℝ => (1 - (2 : ℝ)^(-s))^4) (𝓝[>] (2 : ℝ))
      (𝓝 ((1-(1/4 : ℝ))^4)) := (tendsto_const_nhds.sub hx).pow _
  have hlim := hnum.pos_mul_atTop (by norm_num : 0 < (1-(1/4 : ℝ))^4)
    (tendsto_inv_nhdsGT_zero.comp hden)
  simpa only [ratioFactor, primeTerm, two, Nat.cast_ofNat, div_eq_mul_inv, Function.comp_apply]
    using hlim

theorem euler_ratio_pole :
    Tendsto (fun s : ℝ => ∏' p : Nat.Primes,
      (1 - (p.val : ℝ)^(-s))^4 / (1 - 4 * (p.val : ℝ)^(-s)))
      (nhdsWithin 2 (Set.Ioi 2)) atTop := by
  refine tendsto_atTop_mono' _ ?_ factor_two_pole
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact two_factor_le_tprod hs

end

end MO377078

namespace MO377078

open OMA.S_mo_377078

theorem both_products (s : ℝ) (hs : 2 < s) :
    Multipliable (traceFour s) ∧ Multipliable (artinFour s) := by
  obtain ⟨ht, ha, _⟩ := deviations_summable hs
  have to_prod (f : Nat.Primes → ℝ) (h : Summable fun p => f p - 1) : Multipliable f := by
    simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable h
  exact ⟨to_prod (traceFactor s) ht,to_prod (artinFactor s) ha⟩

theorem quotient_of_products (s : ℝ) (hs : 2 < s) :
    (∏' p, traceFour s p) / (∏' p, artinFour s p) = ∏' p, ratioFactor s p := by
  obtain ⟨ht,ha⟩ := both_products s hs
  have hone (p : Nat.Primes) : 1 ≤ artinFour s p := by
    have h := elementary_bounds _ (term_bounds hs p).1 ((term_bounds hs p).2.trans_lt (term_two_lt hs))
    apply (le_div_iff₀ (h.1.trans_le h.2.1)).mpr
    simpa only [one_mul] using h.2.2
  have hlim : Tendsto (fun t : Finset Nat.Primes => ∏ p ∈ t, artinFour s p) atTop
      (𝓝 (∏' p, artinFour s p)) := ha.hasProd
  have hpos : 1 ≤ ∏' p, artinFour s p :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall fun t => Finset.one_le_prod fun p _ => hone p)
  rw [← ht.tprod_div₀ ha (zero_lt_one.trans_le hpos).ne']
  apply tprod_congr
  intro p
  simp [traceFour,artinFour,ratioFactor,primeTerm,div_eq_mul_inv,mul_comm]

end MO377078

open OMA.S_mo_377078 MO377078 NumberField IsDedekindDomain Filter in
theorem OMA.solution : type_of% @OMA.S_mo_377078.main := by
  classical
  refine ⟨?_, both_products, ?_⟩
  · intro K L _ _ _ _ _ _ _ m ρ g S _ _ s hs
    letI := Fintype.ofFinite (L ≃ₐ[K] L)
    obtain ⟨hsum, hden⟩ := global_det_trace_comparison K (fun x => ρ x) g hs
    constructor
    · filter_upwards [S.eventually_cofinite_notMem, hden] with v hv h
      simpa only [traceDen, if_neg hv,primeVariable] using h
    · apply hsum.congr_cofinite
      filter_upwards [S.eventually_cofinite_notMem] with v hv
      simp [detDen, traceDen,primeVariable,hv]
  · apply euler_ratio_pole.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (quotient_of_products s hs).symm
