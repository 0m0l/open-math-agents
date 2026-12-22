import OMAReductions.R_NLSCritical_NLS_apriori_R1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


open Set MeasureTheory

namespace NLSCritical

/-- Absolute integrability on the large symmetric interval suffices for continuity
of the unoriented integral on every concentric subinterval. -/
theorem prefix_continuousOn {l : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-l) l)) :
    ContinuousOn (fun r : ℝ => ∫ t in Icc (-r) r, f t) (Icc 0 l) := by
  let g : ℝ → ℝ := (Icc (-l) l).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Icc).2 hf
  have hprim := hg.continuous_primitive 0
  have hc : Continuous (fun r : ℝ => (∫ t in 0..r, g t) - ∫ t in 0..(-r), g t) :=
    hprim.sub (hprim.comp continuous_neg)
  apply hc.continuousOn.congr
  intro r hr
  change (∫ t in Icc (-r) r, f t) = (∫ t in 0..r, g t) - ∫ t in 0..(-r), g t
  rw [intervalIntegral.integral_interval_sub_left hg.intervalIntegrable hg.intervalIntegrable]
  have hm : -r ≤ r := by linarith [hr.1]
  rw [intervalIntegral.integral_of_le hm, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  exact (indicator_of_mem (show t ∈ Icc (-l) l from
    ⟨(neg_le_neg hr.2).trans ht.1, ht.2.trans hr.2⟩) f).symm

theorem prefix_zero (f : ℝ → ℝ) : (∫ t in Icc (-(0 : ℝ)) 0, f t) = 0 := by
  simp

theorem prefix_nonneg {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (r : ℝ) :
    0 ≤ ∫ t in Icc (-r) r, f t := integral_nonneg hf

/-- The bootstrap norm, i.e. the tenth root of the upstream cumulative integral. -/
theorem prefix_tenth_root_continuousOn {l : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-l) l)) :
    ContinuousOn (fun r : ℝ => (∫ t in Icc (-r) r, f t) ^ (1/10 : ℝ)) (Icc 0 l) :=
  (prefix_continuousOn hf).rpow_const (fun _ _ => Or.inr (by norm_num))

theorem prefix_tenth_root_zero (f : ℝ → ℝ) :
    (∫ t in Icc (-(0 : ℝ)) 0, f t) ^ (1/10 : ℝ) = 0 := by
  rw [prefix_zero, Real.zero_rpow (by norm_num)]

theorem prefix_tenth_root_nonneg {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (r : ℝ) :
    0 ≤ (∫ t in Icc (-r) r, f t) ^ (1/10 : ℝ) :=
  Real.rpow_nonneg (prefix_nonneg hf r) _

end NLSCritical


namespace NLSBootstrap
open Set

/-- The absorption argument at a fixed prefix uses only nonnegative scalars. -/
theorem absorb {A B C E X Z Q : ℝ} (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hX : 0≤X) (hZ : 0≤Z) (hη : X ≤ (2*(1+B*C))⁻¹)
    (hx : X≤A*Z) (hq : Q≤B*X^4*Z) (hz : Z≤C*(E+Q)) :
    X ≤ 2*A*C*E := by
  have hb : 0<B*C := by positivity
  have hd : 0<2*(1+B*C) := by positivity
  have hd1 : (1:ℝ)≤2*(1+B*C) := by linarith
  have hη1 : (2*(1+B*C))⁻¹≤1 := by simpa using inv_anti₀ (by norm_num : (0:ℝ)<1) hd1
  have hx1 : X≤1 := hη.trans hη1
  have hx4 : X^4≤X := by
    have h3 : X^3≤(1:ℝ)^3 := pow_le_pow_left₀ hX hx1 3
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right h3 hX
  have hBC : (B*C)*(X^4) ≤ 1/2 := by
    have k := mul_le_mul_of_nonneg_left (hx4.trans hη) hb.le
    refine k.trans ?_
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hd).2
    ring_nf
    linarith
  have hz' : Z≤C*E + ((B*C)*(X^4))*Z := by
    calc
      _ ≤ C*(E+Q) := hz
      _ ≤ C*(E+B*X^4*Z) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hq) hC.le
      _ = _ := by ring
  have ha := mul_le_mul_of_nonneg_right hBC hZ
  have hz2 : Z ≤ 2*C*E := by linarith
  calc
    _ ≤ A*Z := hx
    _ ≤ A*(2*C*E) := mul_le_mul_of_nonneg_left hz2 hA.le
    _ = _ := by ring

/-- Continuity keeps X below the threshold where absorption applies.
This does not assume differentiability of the cumulative norm. -/
theorem close_prefix {l η : ℝ} {X : ℝ→ℝ} (hl : 0≤l) (hη : 0<η)
    (h0 : X 0=0) (hC : ContinuousOn X (Icc 0 l))
    (h : ∀ r∈Icc 0 l, X r≤η → X r≤η/2) :
    ∀ r∈Icc 0 l, X r≤η/2 := by
  intro r hr
  by_cases hle : X r≤η
  · exact h r hr hle
  · have hs : Icc 0 r ⊆ Icc 0 l := Icc_subset_Icc_right hr.2
    obtain ⟨z,hz,hval⟩ := intermediate_value_Icc hr.1 (hC.mono hs)
      (show η∈Icc (X 0) (X r) from ⟨by rw [h0]; exact hη.le, (lt_of_not_ge hle).le⟩)
    have hbad := h z (hs hz) (le_of_eq hval)
    rw [hval] at hbad
    linarith

theorem small_energy_scalar {l E A B C : ℝ} {X Y F : ℝ→ℝ}
    (hl : 0≤l) (hA : 0<A) (hB : 0<B) (hC : 0<C) (h0 : X 0=0)
    (hcont : ContinuousOn X (Icc 0 l))
    (hX : ∀ r∈Icc 0 l, 0≤X r) (hY : ∀ r∈Icc 0 l, 0≤Y r)
    (hx : ∀ r∈Icc 0 l, X r≤A*Y r)
    (hf : ∀ r∈Icc 0 l, F r≤B*(X r)^4*Y r)
    (hy : ∀ r∈Icc 0 l, Y r≤C*(E+F r))
    (hE : E≤(2*(1+B*C))⁻¹/(4*A*C)) :
    ∀ r∈Icc 0 l, X r≤(2*(1+B*C))⁻¹/2 := by
  let η : ℝ := (2*(1+B*C))⁻¹
  have hη : 0<η := by dsimp [η]; positivity
  apply close_prefix hl hη h0 hcont
  intro r hr h
  have hb := absorb hA hB hC (hX r hr) (hY r hr) h (hx r hr) (hf r hr) (hy r hr)
  have hd : 0<4*A*C := by positivity
  have hc := (le_div_iff₀ hd).mp hE
  change X r≤η/2
  have he : 2*A*C*E = E*(4*A*C)/2 := by ring
  rw [he] at hb
  linarith

end NLSBootstrap


open Set MeasureTheory EuclideanGeometry
open scoped BigOperators

namespace OMA.R_NLSCritical_NLS_apriori_R1_H1_R1

/-- The Sobolev step: the mixed gradient norm controls the spacetime norm. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
    let X := fun r : ℝ => (NLSCritical.L10_local r s.u) ^ (1/10 : ℝ)
    let Y := fun r : ℝ => (∫ t in Icc (-r) r, (fun t : ℝ => ∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (10/3 : ℝ)) t) ^ (3/10 : ℝ) + (∫ t in Icc (-r) r, (fun t : ℝ => (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30/13 : ℝ)) ^ (13/3 : ℝ)) t) ^ (1/10 : ℝ)
    ∀ r ∈ Icc 0 l,
      IntegrableOn (fun t : ℝ => (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30/13 : ℝ)) ^ (13/3 : ℝ)) (Icc (-r) r) → X r ≤ A * Y r

/-- Pointwise quintic differentiation followed by spacetime Hölder. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
    let X := fun r : ℝ => (NLSCritical.L10_local r s.u) ^ (1/10 : ℝ)
    let Y := fun r : ℝ => (∫ t in Icc (-r) r, (fun t : ℝ => ∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (10/3 : ℝ)) t) ^ (3/10 : ℝ) + (∫ t in Icc (-r) r, (fun t : ℝ => (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30/13 : ℝ)) ^ (13/3 : ℝ)) t) ^ (1/10 : ℝ)
    let F := fun r : ℝ => (∫ t in Icc (-r) r, (fun t : ℝ => ∫ x : ℝ^3, ‖fderiv ℝ
    (fun y : ℝ^3 => ((‖s.u t y‖^4 : ℝ) : ℂ) * s.u t y) x‖ ^ (10/7 : ℝ)) t) ^ (7/10 : ℝ)
    ∀ r ∈ Icc 0 l,
      IntegrableOn (fun t : ℝ => ∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (10/3 : ℝ)) (Icc (-r) r) → IntegrableOn (fun t : ℝ => ∫ x : ℝ^3, ‖fderiv ℝ
    (fun y : ℝ^3 => ((‖s.u t y‖^4 : ℝ) : ℂ) * s.u t y) x‖ ^ (10/7 : ℝ)) (Icc (-r) r) ∧ F r ≤ B * (X r)^4 * Y r

/-- Finite-prefix regularity of the given solution, without assuming
time-uniform Schwartz seminorms. This is a membership statement,
not a uniform small-energy bound. -/
def H3 : Prop :=
  ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
    NLSCritical.energy (s.u 0) ≤ 1 →
    ∀ r ∈ Icc 0 l,
      IntegrableOn (fun t : ℝ => ∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (10/3 : ℝ)) (Icc (-r) r) ∧ IntegrableOn (fun t : ℝ => (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30/13 : ℝ)) ^ (13/3 : ℝ)) (Icc (-r) r)

/-- Linear Duhamel–Strichartz a priori estimate in the two gradient norms. -/
def H4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
    let Y := fun r : ℝ => (∫ t in Icc (-r) r, (fun t : ℝ => ∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (10/3 : ℝ)) t) ^ (3/10 : ℝ) + (∫ t in Icc (-r) r, (fun t : ℝ => (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30/13 : ℝ)) ^ (13/3 : ℝ)) t) ^ (1/10 : ℝ)
    let F := fun r : ℝ => (∫ t in Icc (-r) r, (fun t : ℝ => ∫ x : ℝ^3, ‖fderiv ℝ
    (fun y : ℝ^3 => ((‖s.u t y‖^4 : ℝ) : ℂ) * s.u t y) x‖ ^ (10/7 : ℝ)) t) ^ (7/10 : ℝ)
    ∀ r ∈ Icc 0 l,
      IntegrableOn (fun t : ℝ => ∫ x : ℝ^3, ‖fderiv ℝ
    (fun y : ℝ^3 => ((‖s.u t y‖^4 : ℝ) : ℂ) * s.u t y) x‖ ^ (10/7 : ℝ)) (Icc (-r) r) →
      Y r ≤ C * (Real.sqrt (NLSCritical.energy (s.u 0)) + F r)

theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1.H1 := by
  intro ha hb hg hc
  obtain ⟨A,hA,hA_est⟩ := ha
  obtain ⟨B,hB,hB_est⟩ := hb
  obtain ⟨C,hC,hC_est⟩ := hc
  let η : ℝ := (2*(1+B*C))⁻¹
  let D : ℝ := η/(4*A*C)
  have ηpos : 0 < η := by dsimp [η]; positivity
  have Dpos : 0 < D := by dsimp [D]; positivity
  refine ⟨min 1 (D^2),lt_min (by norm_num) (by positivity),1,?_⟩
  intro l hl s hE
  let X := fun r : ℝ => (NLSCritical.L10_local r s.u) ^ (1/10 : ℝ)
  let Y := fun r : ℝ => (∫ t in Icc (-r) r, (fun t : ℝ => ∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (10/3 : ℝ)) t) ^ (3/10 : ℝ) + (∫ t in Icc (-r) r, (fun t : ℝ => (∫ x : ℝ^3, ‖fderiv ℝ (s.u t) x‖ ^ (30/13 : ℝ)) ^ (13/3 : ℝ)) t) ^ (1/10 : ℝ)
  let F := fun r : ℝ => (∫ t in Icc (-r) r, (fun t : ℝ => ∫ x : ℝ^3, ‖fderiv ℝ
    (fun y : ℝ^3 => ((‖s.u t y‖^4 : ℝ) : ℂ) * s.u t y) x‖ ^ (10/7 : ℝ)) t) ^ (7/10 : ℝ)
  have h1 := hE.trans (min_le_left _ _)
  let e := Real.sqrt (NLSCritical.energy (s.u 0))
  have he : e≤D := by
    dsimp only [e]
    simpa only [Real.sqrt_sq Dpos.le] using
      Real.sqrt_le_sqrt (hE.trans (min_le_right _ _))
  have hG (r : ℝ) (hr : r ∈ Icc 0 l) := hg l hl s h1 r hr
  have hF (r : ℝ) (hr : r ∈ Icc 0 l) := hB_est l hl s r hr (hG r hr).1
  have hx (r : ℝ) (hr : r ∈ Icc 0 l) : X r≤A*Y r :=
    hA_est l hl s r hr (hG r hr).2
  have hf (r : ℝ) (hr : r ∈ Icc 0 l) : F r≤B*(X r)^4*Y r :=
    (hF r hr).2
  have hy (r : ℝ) (hr : r ∈ Icc 0 l) : Y r≤C*(e+F r) :=
    hC_est l hl s r hr (hF r hr).1
  have hX0 : X 0=0 := NLSCritical.prefix_tenth_root_zero _
  have hXC : ContinuousOn X (Icc 0 l) := NLSCritical.prefix_tenth_root_continuousOn s.L10_loc
  have hXN (r : ℝ) (_ : r ∈ Icc 0 l) : 0≤X r :=
    NLSCritical.prefix_tenth_root_nonneg
      (fun t => integral_nonneg (fun x => pow_nonneg (norm_nonneg (s.u t x)) 10)) r
  have hYN (r : ℝ) (_ : r ∈ Icc 0 l) : 0≤Y r := by
    dsimp only [Y]
    exact add_nonneg (Real.rpow_nonneg
      (integral_nonneg (fun t => integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _))) _)
      (Real.rpow_nonneg (integral_nonneg (fun t => Real.rpow_nonneg
        (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)) _)) _)
  have hEnd : X l≤η/2 :=
    NLSBootstrap.small_energy_scalar hl.le hA hB hC hX0 hXC hXN hYN hx hf hy he l ⟨hl.le,le_rfl⟩
  have ηone : η≤1 := by
    dsimp only [η]
    have p : 0<B*C := by positivity
    have q : (1:ℝ)≤2*(1+B*C) := by linarith
    simpa using inv_anti₀ (by norm_num : (0:ℝ)<1) q
  by_contra hn
  have hbad := Real.one_lt_rpow (lt_of_not_ge hn) (by norm_num : (0:ℝ)<1/10)
  change 1<X l at hbad
  linarith

end OMA.R_NLSCritical_NLS_apriori_R1_H1_R1
