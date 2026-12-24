import OMAReductions.R_Erdos509_erdos_509_R4
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Algebra.Polynomial.Reverse

/-
SPDX-License-Identifier: Apache-2.0
Original development and exposition by Leo Gao (AI-assisted).
Adapted from https://github.com/Leo66Gao/erdos509-palomar/tree/54ebacfd169df0bb6e1002b40183d8d706f95416
Palomar registration PALOMAR-2026-12-19-000181.
Original source: https://github.com/Leo66Gao/solved-conjectures/tree/e52c9e7448338f04f1aaee11718ae06c9d41f407/45-erdos-509-rotational-lemniscates
This version combines modules and adapts the proof to Lean v4.33.1 and the upstream statement.
Copyright 2025 The Formal Conjectures Authors (bounded disc cover and theorem statement).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-! Separation of polynomial lemniscates with a capacity bound. -/

noncomputable section

section
open Polynomial Set Metric
namespace Split509

def cap (S : Set ℂ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧
    ∀ z ∈ S, ‖q.eval z‖ ≤ r ^ q.natDegree}

variable {f : ℂ[X]} {S A B : Set ℂ}

open scoped Classical
end Split509
end


section
open Polynomial Set Filter Topology Metric Real MeasureTheory Bornology InnerProductSpace
open MeromorphicOn
namespace Split509

def body (q : ℂ[X]) (r : ℝ) : Set ℂ := {z | ‖q.eval z‖ ≤ r ^ q.natDegree}

def green (q : ℂ[X]) (r : ℝ) (z : ℂ) : ℝ :=
  (q.natDegree : ℝ)⁻¹ * (log (max (r ^ q.natDegree) ‖q.eval z‖) - log (r ^ q.natDegree))

variable {q : ℂ[X]} {r : ℝ} {z : ℂ}

lemma body_compact (hn : q.natDegree ≠ 0) (r : ℝ) : IsCompact (body q r) := by
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  simpa [body, preimage, closedBall, dist_zero_right] using
    (q.isProperMap_eval hd).isCompact_preimage (isCompact_closedBall (0 : ℂ) (r^q.natDegree))

lemma green_zero (h : z ∈ body q r) : green q r z = 0 := by
  simp [green, max_eq_left (show ‖q.eval z‖ ≤ r^q.natDegree from h)]

lemma green_pos (hn : q.natDegree ≠ 0) (hr : 0 < r) (hz : z ∉ body q r) :
    0 < green q r z := by
  have hu : r^q.natDegree < ‖q.eval z‖ := lt_of_not_ge hz
  have hn' : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold green
  rw [max_eq_right hu.le]
  exact mul_pos (inv_pos.mpr hn') (sub_pos.mpr (Real.log_lt_log (by positivity) hu))

lemma green_continuous (q : ℂ[X]) (hr : 0 < r) : Continuous (green q r) := by
  have hp (x : ℂ) : 0 < max (r^q.natDegree) ‖q.eval x‖ :=
    lt_of_lt_of_le (pow_pos hr _) (le_max_left _ _)
  exact continuous_const.mul (((continuous_const.max q.continuous.norm).log
    (fun x => (hp x).ne')).sub continuous_const)

lemma green_harmonic (hr : 0 < r) (hz : z ∉ body q r) : HarmonicAt (green q r) z := by
  have hu : r^q.natDegree < ‖q.eval z‖ := lt_of_not_ge hz
  have hm := (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q z (mem_univ _)).harmonicAt_log_norm
    (norm_pos_iff.mp ((pow_pos hr _).trans hu))
  apply (harmonicAt_congr_nhds (f₁ := green q r) _).mpr
    ((hm.sub (harmonicAt_const (Real.log (r^q.natDegree)))).const_smul
      (c := (q.natDegree : ℝ)⁻¹))
  filter_upwards [q.continuous.norm.continuousAt.eventually (lt_mem_nhds hu)] with x hx
  simp [green, max_eq_right (le_of_lt (show r^q.natDegree < ‖q.eval x‖ from hx))]

theorem polynomial_log_submean (h : q.eval z ≠ 0) {R : ℝ} (hR : 0 < R) :
    log ‖q.eval z‖ ≤ circleAverage (fun w => log ‖q.eval w‖) z R := by
  have ha : AnalyticOnNhd ℂ q.eval (closedBall z |R|) :=
    (AnalyticOnNhd.eval_polynomial q).mono (subset_univ _)
  rw [AnalyticOnNhd.circleAverage_log_norm hR.ne' ha h]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall z |R|
  · by_cases he : u = z
    · subst u
      simp [ha.divisor_apply, (ha z (by simp)).analyticOrderAt_eq_zero.mpr h]
    apply mul_nonneg (by exact_mod_cast ha.divisor_nonneg u)
    apply Real.log_nonneg
    rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))), one_mul]
    simpa [mem_closedBall, abs_of_pos hR, dist_eq_norm'] using hu
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem, hu]

theorem green_submean (hr : 0 < r) (q : ℂ[X]) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    green q r z ≤ circleAverage (green q r) z R := by
  let L : ℂ → ℝ := fun w => log (max (r^q.natDegree) ‖q.eval w‖)
  have hc : Continuous L := (continuous_const.max q.continuous.norm).log
    (fun w => (lt_of_lt_of_le (pow_pos hr _) (le_max_left _ _)).ne')
  have hi : CircleIntegrable L z R := hc.continuousOn.circleIntegrable hR.le
  have hl : L z ≤ circleAverage L z R := by
    by_cases hz : ‖q.eval z‖ ≤ r^q.natDegree
    · calc
        L z = circleAverage (fun _ => log (r^q.natDegree)) z R := by
          simp [circleAverage_const, L, max_eq_left hz]
        _ ≤ _ := circleAverage_mono (circleIntegrable_const _ _ _) hi
          (fun _ _ => log_le_log (by positivity) (le_max_left _ _))
    · have hq : q.eval z ≠ 0 := norm_pos_iff.mp ((pow_pos hr _).trans (lt_of_not_ge hz))
      have ha := (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q).mono
        (subset_univ (sphere z |R|))
      
      have hu := polynomial_log_submean hq hR
      have hzero : ∀ᶠ w in codiscreteWithin (sphere z |R|), q.eval w ≠ 0 := by
        apply Filter.Eventually.filter_mono (codiscreteWithin_mono (subset_univ _))
        exact (finite_setOfPred_isRoot (show q ≠ 0 from fun e => hq (by simp [e]))).compl_mem_codiscrete
      have he : L z = log ‖q.eval z‖ := by simp [L, max_eq_right (le_of_not_ge hz)]
      rw [he]
      apply hu.trans
      let F : ℂ → ℝ := fun w => min (log ‖q.eval w‖) (L w)
      have hEq : (fun w => log ‖q.eval w‖) =ᶠ[codiscreteWithin (sphere z |R|)] F := by
        filter_upwards [hzero] with w hw
        exact (min_eq_left (Real.log_le_log (norm_pos_iff.mpr hw) (le_max_right _ _))).symm
      rw [circleAverage_congr_codiscreteWithin hEq hR.ne']
      apply circleAverage_mono _ hi (fun _ _ => min_le_right _ _)
      exact CircleIntegrable.congr_codiscreteWithin hEq ha.meromorphicOn.circleIntegrable_log_norm
  change (q.natDegree : ℝ)⁻¹ * (L z - log (r^q.natDegree)) ≤
    circleAverage ((q.natDegree : ℝ)⁻¹ • (L - (fun _ => log (r^q.natDegree)))) z R
  rw [circleAverage_smul, circleAverage_sub hi (circleIntegrable_const _ _ _),
    circleAverage_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hl le_rfl) (by positivity)

theorem green_infinity (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r) :
    Tendsto (fun w => green q r w - Real.log ‖w‖) (cobounded ℂ) (𝓝 (-Real.log r)) := by
  have hw : ∀ᶠ w : ℂ in cobounded ℂ, 0 < ‖w‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)
  have he : Tendsto (fun w => q.eval w / w^q.natDegree) (cobounded ℂ) (𝓝 1) := by
    apply (Asymptotics.isEquivalent_iff_tendsto_one (u := q.eval)
      (v := fun w => w^q.natDegree) (hw.mono fun w h => pow_ne_zero _ (norm_pos_iff.mp h))).mp
    simpa [hm.leadingCoeff] using (isEquivalent_cobounded_leading_monomial (P := q))
  have hs : Tendsto (fun w => Real.log ‖q.eval w / w^q.natDegree‖)
      (cobounded ℂ) (𝓝 0) := by simpa using he.norm.log (by simp)
  have hd : 0 < q.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  have hq := (q.tendsto_norm_atTop hd tendsto_norm_cobounded_atTop).eventually
    (eventually_gt_atTop (r ^ q.natDegree))
  have hN : (q.natDegree : ℝ) ≠ 0 := by exact_mod_cast hn
  have ht := (hs.const_mul (q.natDegree : ℝ)⁻¹).sub_const (Real.log r)
  rw [mul_zero, zero_sub] at ht
  apply ht.congr'
  filter_upwards [hw, hq] with w hw' hq'
  have hp := (pow_pos hr _).trans hq'
  rw [norm_div, norm_pow, Real.log_div hp.ne' (pow_pos hw' _).ne',
    Real.log_pow, green, max_eq_right hq'.le, Real.log_pow]
  field_simp
  ring

end Split509
end


section
open Polynomial Set Metric
namespace Split509

lemma norm_eval_factors {q : ℂ[X]} (hm : q.Monic) (z : ℂ) :
    ‖q.eval z‖ = (q.roots.map (fun x => ‖z-x‖)).prod := by
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots_of_monic hm]
  exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).trans (by rw [Multiset.map_map]; rfl)

theorem norm_resultant {p q : ℂ[X]} (hp : p.Monic) (hq : q.Monic) :
    (p.roots.map (fun z => ‖q.eval z‖)).prod =
    (q.roots.map (fun z => ‖p.eval z‖)).prod := by
  simp_rw [norm_eval_factors hq, norm_eval_factors hp]
  rw [Multiset.prod_map_prod_map (f := fun a b => ‖a-b‖)]
  conv_rhs => enter [1,1,z,1,1,w]; rw [norm_sub_rev]

lemma multiset_constant (s : Multiset ℂ) (a : ℝ) :
    (s.map (fun _ => a)).prod = a^s.card := by
  rw [Multiset.map_const', Multiset.prod_replicate]

theorem resultant_bound {q p : ℂ[X]} {r b : ℝ} (hm : q.Monic) (hn : q.natDegree ≠ 0)
    (hp : p.Monic) (hb : ∀ z ∈ body q r, ‖p.eval z‖ ≤ b)
    {w : ℂ} (hw : ‖w‖ = r^q.natDegree) :
    (p.roots.map (fun z => ‖q.eval z - w‖)).prod ≤ b^q.natDegree := by
  have hm' := hm.sub_of_left ((degree_C_le (a := w)).trans_lt
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)))
  have he := norm_resultant hp hm'
  simp only [eval_sub,eval_C] at he
  rw [he]
  have hc : (q-C w).roots.card = q.natDegree :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans natDegree_sub_C
  conv_rhs => rw [← hc, ← multiset_constant]
  apply Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
  intro z hz
  have h : (q-C w).eval z = 0 := (mem_roots hm'.ne_zero).mp hz
  rw [eval_sub,eval_C,sub_eq_zero] at h
  exact hb z (show ‖q.eval z‖ ≤ r^q.natDegree by rw [h,hw])

def reflected (s : Multiset ℂ) (q : ℂ[X]) (t : ℝ) (u : ℂ) :=
  (s.map (fun z => (t : ℂ) - u * q.eval z)).prod

lemma reflected_diff (s : Multiset ℂ) (q : ℂ[X]) (t : ℝ) :
    Differentiable ℂ (reflected s q t) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [show reflected 0 q t = fun _ => 1 by funext u; simp [reflected]]
    exact differentiable_const _
  | @cons a s ih =>
    have he : reflected (a ::ₘ s) q t = fun u => ((t : ℂ) - u*q.eval a) * reflected s q t u := by
      ext u
      simp [reflected]
    rw [he]
    exact Differentiable.mul (by fun_prop) ih

lemma reflected_norm (s : Multiset ℂ) (q : ℂ[X]) (t : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖reflected s q t u‖ = (s.map (fun z => ‖q.eval z - (t : ℂ)/u‖)).prod := by
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; simp)
  have he (z : ℂ) : ‖(t : ℂ) - u*q.eval z‖ = ‖q.eval z - (t : ℂ)/u‖ := by
    rw [norm_sub_rev (t : ℂ), show u*q.eval z - t = u*(q.eval z - t/u) by field_simp,
      norm_mul, hu, one_mul]
  unfold reflected
  change (normHom : ℂ →*₀ ℝ) _ = _
  rw [map_multiset_prod,Multiset.map_map]
  simp [he]

theorem cap_body {q : ℂ[X]} (hm : q.Monic) (hn : q.natDegree ≠ 0)
    {r : ℝ} (hr : 0 < r) : cap (body q r) = r := by
  have hmem : r ∈ {s : ℝ | 0 ≤ s ∧ ∃ p : ℂ[X], p.Monic ∧ p.natDegree ≠ 0 ∧
      ∀ z ∈ body q r, ‖p.eval z‖ ≤ s^p.natDegree} := ⟨hr.le,q,hm,hn,fun _ hz => hz⟩
  refine le_antisymm ?_ ?_
  · unfold cap
    exact csInf_le ⟨0,fun _ h => h.1⟩ hmem
  apply le_csInf ⟨_,hmem⟩
  rintro s ⟨hs,p,hp,hpn,hb⟩
  let t := r^q.natDegree
  have ht : 0 < t := pow_pos hr _
  have hx : ∀ u ∈ sphere (0 : ℂ) 1, ‖reflected p.roots q t u‖ ≤ (s^p.natDegree)^q.natDegree := by
    intro u hu
    have hu' : ‖u‖ = 1 := by simpa [mem_sphere] using hu
    rw [reflected_norm _ _ _ hu']
    exact resultant_bound hm hn hp hb (by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht,hu',div_one])
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0
    (by norm_num : (0 : ℝ) < 1) (reflected_diff p.roots q t).diffContOnCl hx
  have he : reflected p.roots q t 0 = (t : ℂ)^p.natDegree := by
    simp [reflected,Multiset.map_const',Multiset.prod_replicate,
      (IsAlgClosed.splits p).natDegree_eq_card_roots]
  have hpow : t^p.natDegree ≤ (s^p.natDegree)^q.natDegree := by
    simpa [he,norm_pow,Real.norm_eq_abs,abs_of_pos ht] using hd
  unfold t at hpow
  rw [← pow_mul, ← pow_mul, Nat.mul_comm p.natDegree] at hpow
  by_contra! h
  exact (pow_lt_pow_left₀ h hs (Nat.mul_ne_zero hn hpn)).not_ge hpow

end Split509
end


section
open Polynomial Set Metric Topology Filter
namespace Split509

variable {S A B : Set ℂ} {f q : ℂ[X]} {r : ℝ}

def scales (S : Set ℂ) :=
  {s : ℝ | 0 ≤ s ∧ ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧ S ⊆ body q s}

end Split509
end


section
open Polynomial Set Real Metric Filter Topology MeasureTheory
namespace Split509

def clipped (ε : ℝ) (u z : ℂ) : ℝ := log (max ε ‖z-u‖)

variable {S : Set ℂ} {s ε : ℝ} {n : ℕ}

theorem clipped_symm (ε : ℝ) (u z : ℂ) : clipped ε u z = clipped ε z u := by
  unfold clipped
  rw [norm_sub_rev]

theorem clipped_cont (he : 0 < ε) (u : ℂ) : Continuous (clipped ε u) := by
  exact (continuous_const.max (continuous_id.sub continuous_const).norm).log
    (fun z => (lt_of_lt_of_le he (le_max_left _ _)).ne')

theorem clipped_submean (he : 0 < ε) (u z : ℂ) :
    clipped ε u z ≤ circleAverage (clipped ε u) z ε := by
  have hg : green (X - C u) ε = clipped ε u - (fun _ => log ε) := by
    ext t
    simp [green,clipped]
  have hmm := green_submean he (X - C u) z he
  rw [hg, circleAverage_sub ((clipped_cont he u).continuousOn.circleIntegrable he.le)
    (circleIntegrable_const _ _ _),circleAverage_const,Pi.sub_apply] at hmm
  exact (sub_le_sub_iff_right _).mp hmm

lemma greedy_point (hne : S.Nonempty) (hs : 0 < s) (hcap : s < cap S)
    (he : 0 < ε) (w : Fin n → ℂ) :
    ∃ z ∈ S, (n : ℝ) * log s ≤ ∑ i, clipped ε (w i) z := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨z,hz⟩ := hne
    exact ⟨z,hz,by simp⟩
  let q := ∏ i : Fin n, (X - C (w i))
  have hdeg : q.natDegree = n := by simp [q]
  have hq : q.Monic := monic_prod_X_sub_C w _
  have hx : ∃ z ∈ S, s^n < ‖q.eval z‖ := by
    by_contra! h
    apply hcap.not_ge
    change sInf (scales S) ≤ s
    exact csInf_le ⟨0,fun _ hu => hu.1⟩
      ⟨hs.le,q,hq,hdeg ▸ hn,fun z hz => by rw [body, mem_ofPred_eq,hdeg];exact h z hz⟩
  obtain ⟨z,hz,hgt⟩ := hx
  have hle : s^n ≤ ∏ i, max ε ‖z-w i‖ := by
    refine hgt.le.trans ?_
    simp only [q,eval_prod,eval_sub,eval_X,eval_C,norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => le_max_right _ _)
  have ht := log_le_log (pow_pos hs n) hle
  rw [log_pow,log_prod (fun i _ => (lt_of_lt_of_le he (le_max_left ε ‖z-w i‖)).ne')] at ht
  exact ⟨z,hz,ht⟩

theorem greedy_energy (hne : S.Nonempty) (hs : 0 < s) (hcap : s < cap S)
    (he : 0 < ε) (n : ℕ) :
    ∃ w : Fin n → ℂ, (∀ i, w i ∈ S) ∧
      (n : ℝ) * ((n : ℝ) - 1) * log s + (n : ℝ) * log ε ≤
        ∑ i, ∑ j, clipped ε (w i) (w j) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw,hh⟩ := ih
    obtain ⟨z,hz,hgt⟩ := greedy_point hne hs hcap he w
    refine ⟨Fin.cons z w, Fin.cases hz hw, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.sum_univ_succ,Finset.sum_add_distrib,
      Nat.cast_succ]
    have hd : clipped ε z z = log ε := by simp [clipped,max_eq_left he.le]
    simp_rw [hd, clipped_symm ε z]
    linarith

def circleEnergy {n : ℕ} (ε : ℝ) (u : Fin n → ℂ) : ℝ :=
  (∑ i, ∑ j, circleAverage (clipped ε (u i)) (u j) ε) / (n:ℝ)^2

theorem clipped_scaling {w : ℂ} (o x y : ℂ) (hw : 0 < ‖w‖) (he : 0 < ε) :
    clipped (ε*‖w‖) x y =
      clipped ε ((x-o)/w) ((y-o)/w) + log ‖w‖ := by
  have ht : 0 < max ε (‖y-x‖/‖w‖) := he.trans_le (le_max_left _ _)
  unfold clipped
  rw [← sub_div, sub_sub_sub_cancel_right, norm_div, ← log_mul ht.ne' hw.ne',
    max_mul_of_nonneg _ _ hw.le,div_mul_cancel₀ _ hw.ne']

theorem normalized_greedy (hne : S.Nonempty) (hs : 0 < s) (hcap : s < cap S)
    (he : 0 < ε) (o w : ℂ) (hw : 0 < ‖w‖) (n : ℕ) (hn : 0 < n) :
    ∃ z : Fin n → ℂ, (∀ i, z i ∈ S) ∧
      log (s / ‖w‖) + (log ε - log (s / ‖w‖))/(n:ℝ) ≤
        circleEnergy ε (fun i => (z i - o) / w) := by
  obtain ⟨z,hz,h⟩ := greedy_energy hne hs hcap (mul_pos he hw) n
  let u := fun i => (z i-o)/w
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hub : (∑ i, ∑ j, clipped (ε * ‖w‖) (z i) (z j)) ≤
      ∑ i, ∑ j, (circleAverage (clipped ε (u i)) (u j) ε + log ‖w‖) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [clipped_scaling o _ _ hw he]
    exact add_le_add_left (clipped_submean he (u i) (u j)) _
  have htotal := h.trans hub
  simp only [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,log_mul he.ne' hw.ne'] at htotal
  refine ⟨z,hz,?_⟩
  rw [circleEnergy, le_div_iff₀ (sq_pos_of_pos hn'), log_div hs.ne' hw.ne']
  change _ ≤ ∑ i, ∑ j, circleAverage (clipped ε (u i)) (u j) ε
  rw [add_mul, sq, ← mul_assoc (_ / _), div_mul_cancel₀ _ hn'.ne']
  linarith

theorem cap_from_circleEnergy {a : ℝ} (ha : 0 < a) (hne : S.Nonempty)
    (o w : ℂ) (hw : 0 < ‖w‖)
    (bound : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ, (∀ i, z i ∈ S) →
        circleEnergy ε (fun i => (z i - o) / w) ≤ log a + δ) :
    cap S ≤ ‖w‖ * a := by
  by_contra! h
  obtain ⟨s,hsa,hsc⟩ := exists_between h
  have hs : 0 < s := (mul_pos hw ha).trans hsa
  have hlt : log a < log (s / ‖w‖) := log_lt_log ha
    ((lt_div_iff₀ hw).mpr (by linarith))
  obtain ⟨ε,he,hb⟩ := bound ((log (s/‖w‖) - log a) / 2) (by linarith)
  have ht : Tendsto (fun n : ℕ => log (s / ‖w‖) + (log ε - log (s/‖w‖))/(n : ℝ))
      atTop (𝓝 (log (s/‖w‖))) := by
    simpa using (tendsto_const_nhds (x := log (s/‖w‖))).add
      (tendsto_const_nhds (x := log ε - log (s/‖w‖)) |>.div_atTop tendsto_natCast_atTop_atTop)
  have hc : log (s/‖w‖) ≤ log a + (log (s/‖w‖) - log a) / 2 := by
    apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨z,hz,hb'⟩ := normalized_greedy hne hs hsc he o w hw n hn
    exact hb'.trans (hb n hn z hz)
  linarith

end Split509
end


section
open Real Set Metric Filter Topology MeasureTheory
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509

def axis (θ : ℝ) : ℂ := Complex.exp (θ*Complex.I)
@[simp] lemma axis_norm (θ : ℝ) : ‖axis θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma ray (u : ℂ) (r θ : ℝ) : circleMap u r θ = u + r • axis θ := by
  simp [circleMap,axis, Complex.real_smul]
lemma polar_ray (u : ℂ) (p : ℝ × ℝ) :
    u + Complex.polarCoord.symm p = circleMap u p.1 p.2 := by
  simp [Complex.polarCoord_symm_apply,circleMap,Complex.exp_mul_I]
lemma lip_ray (u : ℂ) (θ : ℝ) : LipschitzWith 1 (fun t => circleMap u t θ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [ray,ray,dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,norm_smul, axis_norm,dist_eq_norm]; simp
lemma ray_average (v : ℂ → ℝ) (u : ℂ) (r : ℝ) :
    (∫ θ in Ioo (-π) π, v (circleMap u r θ)) = 2*π*circleAverage v u r := by
  have hp := ((periodic_circleMap u r).comp v).intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring,zero_add] at hp
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    circleAverage_def, smul_eq_mul,← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]
  exact hp

def annField (u : ℂ) (ε R : ℝ) (z : ℂ) :=
  (Ioc ε R).indicator (fun t : ℝ => (t^2)⁻¹ • (z-u)) ‖z-u‖

def along (v : ℂ → ℝ) (u z : ℂ) :=
  deriv (fun t : ℝ => v (u + t • (‖z-u‖⁻¹ • (z-u)))) ‖z-u‖

def radPair (v : ℂ → ℝ) (u : ℂ) (ε R : ℝ) (z : ℂ) :=
  (Ioc ε R).indicator (fun t : ℝ => t⁻¹ * along v u z) ‖z-u‖

variable {v : ℂ → ℝ} {u z : ℂ} {ε R : ℝ} {L : ℝ≥0}

lemma ann_d (he : 0 < ε) (hd : DifferentiableAt ℝ v z) (u : ℂ) (R : ℝ) :
    inner ℝ (∇ v z) (annField u ε R z) = radPair v u ε R z := by
  unfold annField radPair along
  rw [inner_gradient_left]
  by_cases h : ‖z-u‖ ∈ Ioc ε R
  · rw [indicator_of_mem h,indicator_of_mem h]
    have hn := (he.trans h.1).ne'
    let U := ‖z-u‖⁻¹ • (z-u)
    let f := fun t : ℝ => u + t • U
    have hz : f ‖z-u‖ = z := by unfold f U; rw [smul_inv_smul₀ hn, add_sub_cancel]
    have hd' : HasDerivAt f U ‖z-u‖ := by
      simpa only [one_smul] using (((hasDerivAt_id' ‖z-u‖).smul_const U).const_add u)
    have hdf : HasFDerivAt v (fderiv ℝ v z) (f ‖z-u‖) := by rw [hz]; exact hd.hasFDerivAt
    have heq := (hdf.comp_hasDerivAt _ hd').deriv
    change _ = _ * deriv (v ∘ f) ‖z-u‖
    rw [heq]
    unfold U; rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul, ← inv_pow, sq, mul_assoc]
  · rw [indicator_of_notMem h,indicator_of_notMem h,map_zero]

lemma polar_pair (v : ℂ → ℝ) (u : ℂ) (ε R r θ : ℝ) (hr : 0 < r) :
    r • radPair v u ε R (circleMap u r θ) =
    (Ioc ε R).indicator (fun t => deriv (fun s => v (circleMap u s θ)) t) r := by
  have hd : circleMap u r θ - u = r • axis θ := by rw [ray,add_sub_cancel_left]
  have hn : ‖circleMap u r θ - u‖ = r := by simp [hd,abs_of_pos hr]
  rw [radPair,hn]
  by_cases h : r ∈ Ioc ε R
  · rw [indicator_of_mem h,indicator_of_mem h,smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hr.ne',one_mul,along,hn,hd,inv_smul_smul₀ hr.ne']
    simp_rw [ray]
  · rw [indicator_of_notMem h, indicator_of_notMem h,smul_zero]

lemma radial_identity (hv : LipschitzWith L v) (u : ℂ) (he : 0 < ε) (hr : ε ≤ R) :
    (∫ z, inner ℝ (∇ v z) (annField u ε R z)) =
      2*π*(circleAverage v u R - circleAverage v u ε) := by
  let D := fun p : ℝ × ℝ => deriv (fun s => v (circleMap u s p.2)) p.1
  have hm : Measurable D := by
    let f := fun θ r : ℝ => v (circleMap u r θ)
    have hc : Continuous (Function.uncurry f) := by
      unfold Function.uncurry f circleMap
      exact hv.continuous.comp (by fun_prop)
    have hh := (measurable_deriv_with_param (f:=f) hc).comp (measurable_swap (α:=ℝ) (β:=ℝ))
    exact hh
  have hi : IntegrableOn D (Ioc ε R ×ˢ Ioo (-π) π) ((volume : Measure ℝ).prod volume) := by
    refine IntegrableOn.of_bound ?_ hm.aestronglyMeasurable (L:ℝ) ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (measure_Ioc_lt_top) (measure_Ioo_lt_top)
    · filter_upwards with p
      simpa only [mul_one,D,Function.comp_def] using (norm_deriv_le_of_lipschitz (x₀:=p.1) (hv.comp (lip_ray u p.2)))
  have heq : (fun z => inner ℝ (∇ v z) (annField u ε R z)) =ᵐ[volume] radPair v u ε R :=
    (hv.ae_differentiableAt (μ := volume)).mono (fun _ hz => ann_d he hz u R)
  rw [integral_congr_ae heq, ← integral_add_left_eq_self (radPair v u ε R) u,
    ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hid : EqOn (fun p : ℝ × ℝ => p.1 • radPair v u ε R (u + Complex.polarCoord.symm p))
      ((Ioc ε R ×ˢ (univ : Set ℝ)).indicator D) (Ioi 0 ×ˢ Ioo (-π) π) := by
    intro p hp
    dsimp only
    rw [polar_ray,polar_pair _ _ _ _ _ _ hp.1]
    simp only [indicator,D,mem_prod,mem_univ,and_true]
  have hset : Ioi (0 : ℝ) ×ˢ Ioo (-π) π ∩ Ioc ε R ×ˢ univ = Ioc ε R ×ˢ Ioo (-π) π := by
    ext x; simp only [mem_inter_iff,mem_prod,mem_univ,and_true,mem_Ioi,mem_Ioc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨he.trans h.1.1,h.2⟩,h.1⟩⟩
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hid,
    setIntegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),hset]
  change (∫ p in Ioc ε R ×ˢ Ioo (-π) π, D p ∂(volume : Measure ℝ).prod volume) = _
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi ⊢
  rw [integral_prod_symm D hi]
  have hθ (θ : ℝ) : ∫ t in Ioc ε R, D (t,θ) = v (circleMap u R θ) - v (circleMap u ε θ) := by
    rw [← intervalIntegral.integral_of_le hr]
    exact ((hv.comp (lip_ray u θ)).lipschitzOnWith.absolutelyContinuousOnInterval).integral_deriv_eq_sub
  have hi' (r : ℝ) : IntegrableOn (fun θ => v (circleMap u r θ)) (Ioo (-π) π) :=
    (hv.continuous.comp (continuous_circleMap u r)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  simp_rw [hθ]
  rw [integral_sub (hi' R) (hi' ε), ray_average,ray_average, mul_sub]

end Split509
end


section
open Real Set Metric Filter Topology MeasureTheory
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509
variable {v : ℂ → ℝ} {u z : ℂ} {ε R B : ℝ} {L : ℝ≥0}

def qlog (ε R : ℝ) (u z : ℂ) : ℝ := min (clipped ε u z) (log R)

lemma log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log x - log y ≤ (x-y)/y := by
  rw [← log_div hx.ne' hy.ne',sub_div,div_self hy.ne']
  exact log_le_sub_one_of_pos (div_pos hx hy)

lemma lip_qlog (he : 0 < ε) (u : ℂ) (R : ℝ) :
    LipschitzWith (Real.toNNReal ε⁻¹) (qlog ε R u) := by
  refine LipschitzWith.min_const (f:=clipped ε u) (LipschitzWith.of_le_add_mul' _ ?_) _
  intro x y
  let a := fun z : ℂ => max ε ‖z-u‖
  have ha (z : ℂ) : ε ≤ a z := le_max_left _ _
  have hx : LipschitzWith 1 a := by
    simpa only [dist_eq_norm,a] using ((LipschitzWith.dist_left u).const_max ε)
  have hy : a x - a y ≤ dist x y := by
    simpa using sub_le_iff_le_add'.mpr (hx.le_add_mul x y)
  apply sub_le_iff_le_add'.mp
  refine (log_tangent (he.trans_le (ha x)) (he.trans_le (ha y))).trans ?_
  rw [inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hy (he.trans_le (ha y)).le).trans
    (div_le_div_of_nonneg_left dist_nonneg he (ha y))

lemma grad_log_rad (u : ℂ) (hz : 0 < ‖z-u‖) :
    HasGradientAt (fun x => log ‖x-u‖) ((‖z-u‖^2)⁻¹ • (z-u)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) z).sub_const u).norm_sq).log
    (pow_ne_zero 2 hz.ne')).const_mul (2⁻¹ : ℝ)
  convert! h using 1
  · ext x; simp [log_pow]
  · ext x
    simp only [InnerProductSpace.toDual_apply_apply,real_inner_smul_left,innerSL_apply_apply,
      smul_apply,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      id_eq, smul_eq_mul, two_smul]
    ring

lemma grad_qlog (he : 0 < ε) (hr : ε ≤ R) (u : ℂ) :
    (∇ (qlog ε R u)) =ᵐ[volume] annField u ε R := by
  have hs (r : ℝ) : ∀ᵐ z : ℂ, ‖z-u‖ ≠ r := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Metric.sphere,dist_eq_norm] using
      Measure.addHaar_sphere volume u r
  filter_upwards [hs ε, hs R] with z hε hR
  have hC : ContinuousAt (fun x => ‖x-u‖) z := by fun_prop
  unfold annField
  rcases hε.lt_or_gt with h|h
  · rw [indicator_of_notMem (show ‖z-u‖ ∉ Ioc ε R from fun hz => hz.1.not_ge h.le)]
    refine ((hasGradientAt_const z (log ε)).congr_of_eventuallyEq ?_).gradient
    filter_upwards [hC.eventually (gt_mem_nhds h)] with x hx
    exact (by rw [qlog,clipped,max_eq_left (show ‖x-u‖ ≤ ε from le_of_lt hx),
      min_eq_left (log_le_log he hr)])
  rcases hR.lt_or_gt with h'|h'
  · rw [indicator_of_mem (show ‖z-u‖ ∈ Ioc ε R from ⟨h,h'.le⟩)]
    refine ((grad_log_rad u (he.trans h)).congr_of_eventuallyEq ?_).gradient
    filter_upwards [hC.eventually (lt_mem_nhds h),hC.eventually (gt_mem_nhds h')] with x hx hy
    change ε < ‖x-u‖ at hx
    change ‖x-u‖ < R at hy
    rw [qlog,clipped,max_eq_right hx.le,min_eq_left (log_le_log (he.trans hx) hy.le)]
  · rw [indicator_of_notMem (show ‖z-u‖ ∉ Ioc ε R from fun hz => h'.not_ge hz.2)]
    refine ((hasGradientAt_const z (log R)).congr_of_eventuallyEq ?_).gradient
    filter_upwards [hC.eventually (lt_mem_nhds h')] with x hx
    change R < ‖x-u‖ at hx
    rw [qlog,clipped,max_eq_right (hr.trans hx.le),min_eq_right (log_le_log (he.trans_le hr) hx.le)]

lemma integral_pair_localize (v : ℂ → ℂ) (ε R : ℝ) (hu : ‖u‖ ≤ B) :
    (∫ z in closedBall (0:ℂ) (R+B), inner ℝ (v z) (annField u ε R z)) =
    ∫ z, inner ℝ (v z) (annField u ε R z) := by
  rw [← integral_indicator measurableSet_closedBall]
  congr 1
  funext z
  by_cases h : z ∈ closedBall (0:ℂ) (R+B)
  · exact indicator_of_mem h _
  have hn : ‖z-u‖ ∉ Ioc ε R := by
    intro ht
    apply h
    rw [mem_closedBall,dist_zero_right]
    exact (norm_le_norm_sub_add z u).trans (add_le_add ht.2 hu)
  rw [indicator_of_notMem h]
  simp [annField,indicator_of_notMem hn]

lemma ann_pair_upper (he : 0 < ε) (hr : ε + 2*B ≤ R)
    {w : ℂ} (hu : ‖u‖ ≤ B) (hw : ‖w‖ ≤ B) :
    (∫ z in closedBall (0:ℂ) (R+B), inner ℝ (annField u ε R z) (annField w ε R z)) ≤
    2*π*(log R - circleAverage (clipped ε u) w ε) := by
  have hr' : ε ≤ R := by linarith [norm_nonneg u]
  have hgr : (fun z => inner ℝ (annField u ε R z) (annField w ε R z)) =ᵐ[volume]
      (fun z => inner ℝ (∇ (qlog ε R u) z) (annField w ε R z)) := by
    filter_upwards [grad_qlog he hr' u] with z hz
    rw [hz]
  rw [integral_pair_localize _ _ _ hw,integral_congr_ae hgr,radial_identity (lip_qlog he u R) w he hr']
  have hbot : circleAverage (qlog ε R u) w ε = circleAverage (clipped ε u) w ε := by
    apply circleAverage_congr_sphere
    intro z hz
    rw [mem_sphere,abs_of_pos he,dist_eq_norm] at hz
    have hz' : ‖z-u‖ ≤ R := by
      linarith [norm_sub_le z u,norm_le_norm_sub_add z w]
    exact min_eq_left (log_le_log (he.trans_le (le_max_left _ _)) (max_le hr' hz'))
  have htop : circleAverage (qlog ε R u) w R ≤ log R := by
    have hi := (lip_qlog he u R).continuous.continuousOn.circleIntegrable (he.trans_le hr').le (c:=w)
    exact (circleAverage_mono hi (circleIntegrable_const (log R) w R)
      (fun z _ => min_le_right _ _)).trans (circleAverage_const _ _ _).le
  rw [hbot]
  gcongr
end Split509
end


section
open Real Set Metric Filter Topology MeasureTheory
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509
variable {v : ℂ → ℝ} {u z : ℂ} {ε R B : ℝ} {L : ℝ≥0}

variable {n : ℕ} {u' : Fin n → ℂ}
def energyBall (v : ℂ → ℝ) (r : ℝ) := ∫ z in closedBall (0:ℂ) r, ‖∇ v z‖ ^ 2

lemma bounded_grad (hv : LipschitzWith L v) (z : ℂ) : ‖∇ v z‖ ≤ L := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hv

lemma meas_grad (v : ℂ → ℝ) : Measurable (∇ v) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.measurable.comp (measurable_fderiv ℝ v)

lemma pairing_integrable {w : ℂ → ℝ} {M : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith M w) (r : ℝ) :
    IntegrableOn (fun z => inner ℝ (∇ v z) (∇ w z)) (closedBall (0:ℂ) r) := by
  have hm := (continuous_inner (𝕜 := ℝ)).measurable.comp ((meas_grad v).prodMk (meas_grad w))
  refine IntegrableOn.of_bound measure_closedBall_lt_top hm.aestronglyMeasurable ((L:ℝ)*M) ?_
  filter_upwards with z
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (bounded_grad hv z) (bounded_grad hw z)
    (norm_nonneg _) L.coe_nonneg)

lemma grad_sq_integrable (hv : LipschitzWith L v) (r : ℝ) :
    IntegrableOn (fun z => ‖∇ v z‖^2) (closedBall (0:ℂ) r) := by
  simpa only [real_inner_self_eq_norm_sq] using (pairing_integrable hv hv r)

lemma pair_integrable (hv : LipschitzWith L v) (he : 0 < ε) (hr : ε ≤ R) (u : ℂ) (r : ℝ) :
    IntegrableOn (fun z => inner ℝ (∇ v z) (annField u ε R z)) (closedBall (0:ℂ) r) := by
  apply Integrable.congr (pairing_integrable hv (lip_qlog he u R) r)
  apply ae_restrict_of_ae
  filter_upwards [grad_qlog he hr u] with z hz
  rw [hz]

lemma field_integrable (he : 0 < ε) (hr : ε ≤ R) (u w : ℂ) (r : ℝ) :
    IntegrableOn (fun z => inner ℝ (annField u ε R z) (annField w ε R z)) (closedBall (0:ℂ) r) := by
  apply Integrable.congr (pair_integrable (lip_qlog he u R) he hr w r)
  apply ae_restrict_of_ae
  filter_upwards [grad_qlog he hr u] with z hz
  rw [hz]

lemma gram_point (x : ℂ) (y : Fin n → ℂ) :
    (2*(n:ℝ)) * (∑ i, inner ℝ x (y i)) ≤
     (n:ℝ)^2 * ‖x‖^2 + (∑ i, ∑ j, inner ℝ (y i) (y j)) := by
  have ht := sq_nonneg ‖(n:ℝ) • x - ∑ i, y i‖
  rw [norm_sub_sq_real, norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n),
    mul_pow,real_inner_smul_left,← real_inner_self_eq_norm_sq (∑ i, y i),sum_inner] at ht
  simp_rw [inner_sum] at ht
  linarith

lemma gram_integral (hv : LipschitzWith L v) (he : 0 < ε) (hr : ε ≤ R) (u : Fin n → ℂ) (r : ℝ) :
    (2*(n:ℝ)) * (∑ i, ∫ z in closedBall (0:ℂ) r, inner ℝ (∇ v z) (annField (u i) ε R z)) ≤
     (n:ℝ)^2 * energyBall v r +
       (∑ i, ∑ j, ∫ z in closedBall (0:ℂ) r, inner ℝ (annField (u i) ε R z) (annField (u j) ε R z)) := by
  let k := fun i z => annField (u i) ε R z
  let μ := volume.restrict (closedBall (0:ℂ) r)
  have hc : ∀ i ∈ Finset.univ, Integrable (fun z => inner ℝ (∇ v z) (k i z)) μ :=
    fun i _ => pair_integrable hv he hr (u i) r
  have hb (i : Fin n) : ∀ j ∈ Finset.univ, Integrable (fun z => inner ℝ (k i z) (k j z)) μ :=
    fun j _ => field_integrable he hr (u i) (u j) r
  have hbs : ∀ i ∈ Finset.univ, Integrable (fun z => ∑ j, inner ℝ (k i z) (k j z)) μ :=
    fun i _ => integrable_finsetSum _ (hb i)
  have ha : Integrable (fun z => ‖∇ v z‖^2) μ := grad_sq_integrable hv r
  have h := integral_mono ((integrable_finsetSum _ hc).const_mul (2*(n:ℝ)))
    ((ha.const_mul ((n:ℝ)^2)).add (integrable_finsetSum _ hbs))
    (fun z => gram_point (∇ v z) (fun i => k i z))
  simp only [Pi.add_apply] at h
  rw [integral_add (ha.const_mul _) (integrable_finsetSum _ hbs),integral_const_mul,
    integral_const_mul,integral_finsetSum _ hc,integral_finsetSum _ hbs] at h
  simp_rw [fun i => integral_finsetSum _ (hb i)] at h
  exact h

theorem finite_comparison (hv : LipschitzWith L v) (he : 0 < ε) (hB : 0 ≤ B)
    (hr : ε + 2*B ≤ R) {A C : ℝ} (hn : 0 < n)
    (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ B)
    (hav : ∀ i, A ≤ circleAverage v (u i) R - circleAverage v (u i) ε)
    (hen : energyBall v (R+B) ≤ 2*π*C) :
    circleEnergy ε u ≤ log R + C - 2*A := by
  have hr' : ε ≤ R := by linarith
  have hx (i : Fin n) : 2*π*A ≤ ∫ z in closedBall (0:ℂ) (R+B),
      inner ℝ (∇ v z) (annField (u i) ε R z) := by
    rw [integral_pair_localize _ _ _ (hu i),radial_identity hv _ he hr']
    exact mul_le_mul_of_nonneg_left (hav i) (by positivity)
  have hy (i j : Fin n) := ann_pair_upper he hr (hu i) (hu j)
  have h := le_trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hx i))
      (show 0 ≤ 2*(n:ℝ) by positivity))
    ((gram_integral hv he hr' u (R+B)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hen (sq_nonneg _))
        (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hy i j)))))
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [circleEnergy, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * π by positivity)
  linarith only [h]
end Split509
end


section
open Real Set Metric Filter Topology MeasureTheory
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509
variable {v : ℂ → ℝ} {u z : ℂ} {ε R B : ℝ} {L : ℝ≥0}

variable {d a T H : ℝ} {S : Set ℂ}

lemma small_average (hv : LipschitzWith L v) (he : 0 < ε) (hz : v u ≤ d)
    (hs : L*ε ≤ d) : circleAverage v u ε ≤ 2*d := by
  refine (circleAverage_mono (hv.continuous.continuousOn.circleIntegrable he.le)
    (circleIntegrable_const (2*d) u ε) ?_).trans (circleAverage_const _ _ _).le
  intro z h
  rw [mem_sphere,abs_of_pos he] at h
  have ht := hv.le_add_mul z u
  rw [h] at ht
  linarith

end Split509
end


section
open Filter Set Metric Topology InnerProductSpace
namespace Split509

def major (z : ℂ) := (‖z+2‖ + ‖z-2‖) / 4
def slitGreen (z : ℂ) := Real.arcosh (major z)
def slit : Set ℂ := {z | z.im = 0 ∧ |z.re| ≤ 2}

theorem major_ge (z : ℂ) : 1 ≤ major z := by
  have h := norm_sub_le (z+2) (z-2)
  rw [show z+2-(z-2) = 4 by ring] at h
  norm_num at h
  unfold major
  linarith

theorem major_eq (z : ℂ) : major z = 1 ↔ z ∈ slit := by
  constructor
  · intro h
    unfold major at h
    have hu := Complex.abs_re_le_norm (z+2)
    have hv := Complex.abs_re_le_norm (z-2)
    norm_num [abs_le] at hu hv
    have he : ‖z+2‖ = z.re+2 := by linarith
    have hn := Complex.sq_norm (z+2)
    rw [he,Complex.normSq_apply] at hn
    norm_num at hn
    exact ⟨by nlinarith,abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨him,hr⟩
    rw [abs_le] at hr
    have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    unfold major
    rw [he,show (z.re : ℂ)+2 = ((z.re+2 : ℝ) : ℂ) by push_cast; rfl,
      show (z.re : ℂ)-2 = ((z.re-2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ z.re+2),abs_of_nonpos (by linarith : z.re-2 ≤ 0)]
    ring

theorem slit_zero (z : ℂ) : slitGreen z = 0 ↔ z ∈ slit :=
  (Real.arcosh_eq_zero_iff (major_ge z)).trans (major_eq z)

theorem slit_nonneg (z : ℂ) : 0 ≤ slitGreen z := Real.arcosh_nonneg (major_ge z)

theorem slit_continuous : Continuous slitGreen := by
  have hc : Continuous major := by unfold major; fun_prop
  exact Real.continuousOn_arcosh.comp_continuous hc (fun z => major_ge z)

theorem slit_formula {w z : ℂ} (hw : 1 ≤ ‖w‖) (hz : z*w = w^2+1) :
    slitGreen z = Real.log ‖w‖ := by
  have hp : 0 < ‖w‖ := by linarith
  have h1 : ‖z+2‖*‖w‖ = ‖w+1‖^2 := by
    rw [← norm_mul,← norm_pow, add_mul,hz]; congr 1; ring
  have h2 : ‖z-2‖*‖w‖ = ‖w-1‖^2 := by
    rw [← norm_mul,← norm_pow, sub_mul,hz]; congr 1; ring
  have ht := parallelogram_law_with_norm ℝ w 1
  rw [norm_one] at ht
  have he : major z = Real.cosh (Real.log ‖w‖) := by
    rw [major,Real.cosh_eq, Real.exp_neg,Real.exp_log hp]
    field_simp
    linarith
  rw [slitGreen,he,Real.arcosh_cosh (Real.log_nonneg hw)]

lemma outside_branch {z : ℂ} (hz : z ∉ slit) :
    ∃ d : ℂ, d^2 = z^2-4 ∧ 1 < ‖(z+d)/2‖ := by
  have hlt : ∀ d : ℂ, d^2 = z^2-4 → 1 ≤ ‖(z+d)/2‖ → 1 < ‖(z+d)/2‖ := by
    intro d hd hw
    apply lt_of_le_of_ne hw
    intro he
    have hf := slit_formula hw (z := z) (by linear_combination -hd / 4)
    apply hz
    rw [← slit_zero,hf,← he,Real.log_one]
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-4) (by norm_num : 0 < 2)
  by_cases hw : 1 ≤ ‖(z+d)/2‖
  · exact ⟨d,hd,hlt d hd hw⟩
  have hm : ((z+d)/2)*((z+ -d)/2) = 1 := by linear_combination -hd / 4
  have hm' := congrArg norm hm
  rw [norm_mul,norm_one] at hm'
  have hv : 1 ≤ ‖(z+ -d)/2‖ := by
    by_contra! h
    have h' := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg ((z+d)/2))
      (lt_of_not_ge hw) h.le
    linarith
  have hd' : (-d)^2 = z^2-4 := by rw [neg_sq,hd]
  exact ⟨-d,hd',hlt _ hd' hv⟩

theorem slit_harmonic {z : ℂ} (hz : z ∉ slit) : HarmonicAt slitGreen z := by
  obtain ⟨d,hd,hw⟩ := outside_branch hz
  have hne : z^2-4 ≠ 0 := by
    intro he
    have hd0 : d = 0 := by apply sq_eq_zero_iff.mp; rw [hd,he]
    rw [hd0,add_zero,norm_div] at hw
    have he' : ‖z‖^2 = 4 := by rw [← norm_pow,sub_eq_zero.mp he]; norm_num
    norm_num at hw
    nlinarith
  let R := fun u : ℂ => (u^2-4)/(z^2-4)
  have he : R z = 1 := div_self hne
  have ha : AnalyticAt ℂ R z := by unfold R; fun_prop
  have hl := ha.clog (he.symm ▸ Complex.one_mem_slitPlane)
  let D := fun u => d * Complex.exp (Complex.log (R u) / 2)
  let W := fun u : ℂ => (u + D u)/2
  have hD : AnalyticAt ℂ D z := by
    exact analyticAt_const.mul (hl.div_const.cexp)
  have hW : AnalyticAt ℂ W z := (analyticAt_id.add hD).div_const
  have h0 : 1 < ‖W z‖ := by simpa [W,D,he] using hw
  have hw0 : W z ≠ 0 := norm_pos_iff.mp (by linarith)
  apply (harmonicAt_congr_nhds (f₁ := slitGreen) _).mpr (hW.harmonicAt_log_norm hw0)
  filter_upwards [hW.continuousAt.norm.eventually (lt_mem_nhds h0),
    ha.continuousAt.eventually_ne (show R z ≠ 0 by rw [he]; norm_num)] with u hu hur
  have hu' : 1 < ‖W u‖ := hu
  have hsq : D u ^ 2 = u^2-4 := by
    unfold D
    rw [mul_pow,hd,pow_two (Complex.exp _),← Complex.exp_add,add_halves,Complex.exp_log hur]
    unfold R
    field_simp
  apply slit_formula hu'.le
  unfold W
  linear_combination -hsq / 4

theorem slit_mean {z : ℂ} {ρ : ℝ} (h : |ρ| < |z.im|) :
    Real.circleAverage slitGreen z ρ = slitGreen z := by
  apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
  intro u hu
  apply slit_harmonic
  intro hm
  have him := Complex.abs_im_le_norm (z-u)
  rw [Complex.sub_im,hm.1,sub_zero] at him
  rw [mem_closedBall,dist_eq_norm'] at hu
  linarith

end Split509
end


section
open Set Real
namespace Split509

def xy (x y : ℝ) : ℂ := x + y*Complex.I
def G (x y : ℝ) : ℝ := slitGreen (xy x y)
def b (x : ℝ) := G x 0
def ratio (p : ℝ) := (p+2)/4
def midpoint (p : ℝ) := (p-2)/2

@[simp] lemma xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]
@[simp] lemma xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]
@[simp] lemma xy_zero (x : ℝ) : xy x 0 = x := by simp [xy]

theorem G_nonneg (x y : ℝ) : 0 ≤ G x y := slit_nonneg _

lemma xy_dist (x y a : ℝ) :
    ‖xy x y - (a : ℂ)‖^2 = (x-a)^2 + y^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; simp [pow_two]

lemma major_formula (x y : ℝ) :
    major (xy x y) = (‖xy x y - ((-2:ℝ):ℂ)‖ + ‖xy x y - ((2:ℝ):ℂ)‖)/4 := by
  simp [major,sub_neg_eq_add]

lemma vertical_mono {y v : ℝ} (h : |y| ≤ |v|) (x : ℝ) : G x y ≤ G x v := by
  have hh (a : ℝ) : ‖xy x y - (a : ℂ)‖ ≤ ‖xy x v - (a : ℂ)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [xy_dist,xy_dist]
    exact add_le_add le_rfl (sq_le_sq.mpr h)
  apply (Real.arcosh_le_arcosh (zero_lt_one.trans_le (major_ge _))
    (zero_lt_one.trans_le (major_ge _))).mpr
  rw [major_formula,major_formula]
  exact div_le_div_of_nonneg_right (add_le_add (hh _) (hh _)) (by norm_num)

def height (x s : ℝ) := √((4 * Real.cosh s ^ 2 - x^2) * (Real.tanh s)^2)

lemma height_of_G (x y : ℝ) : height x (G x y) = |y| := by
  let c := Real.cosh (G x y)
  let u := ‖xy x y - ((-2:ℝ):ℂ)‖
  let v := ‖xy x y - ((2:ℝ):ℂ)‖
  have hc : 0 < c := Real.cosh_pos _
  have hs : u + v = 4*c := by
    unfold c G slitGreen
    rw [Real.cosh_arcosh (major_ge _),major_formula]
    unfold u v
    ring
  have hu : u^2 = (x- -2)^2+y^2 := xy_dist x y (-2)
  have hv : v^2 = (x-2)^2+y^2 := xy_dist x y 2
  have hd : (u-v)*c = 2*x := by
    linear_combination (hu - hv - (u-v)*hs)/4
  have hsum : (u-v)^2 = 4*x^2 + 4*y^2 + 16 - 16*c^2 := by
    linear_combination 2*hu + 2*hv - (u+v+4*c)*hs
  have he : (4*c^2-x^2)*((c^2-1)/c^2) = y^2 := by
    field_simp
    linear_combination (c^2*hsum - ((u-v)*c+2*x)*hd)/4
  unfold height
  rw [Real.tanh_eq_sinh_div_cosh,div_pow,
    show Real.sinh (G x y)^2 = c^2-1 by unfold c; rw [Real.cosh_sq]; ring,
    he, Real.sqrt_sq_eq_abs]

def U (p x y : ℝ) :=
  Real.arcosh ((‖xy x y - ((-2:ℝ):ℂ)‖ + ‖xy x y - (p:ℂ)‖)/(p+2))

theorem U_is_slit {p : ℝ} (hp : -2 < p) (x y : ℝ) :
    U p x y = slitGreen ((xy x y - (midpoint p : ℂ))/(ratio p : ℂ)) := by
  have ha : 0 < ratio p := by unfold ratio; linarith
  have hne : (ratio p : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have he : (midpoint p : ℂ) - 2*ratio p = ((-2:ℝ) : ℂ) := by
    unfold midpoint ratio; push_cast; ring
  have hf : (midpoint p : ℂ) + 2*ratio p = p := by
    unfold midpoint ratio; push_cast; ring
  let z := xy x y
  have h1 : (z - (midpoint p : ℂ))/(ratio p : ℂ) + 2 =
      (z-((-2:ℝ):ℂ))/(ratio p : ℂ) := by rw [← he]; field_simp; ring
  have h2 : (z - (midpoint p : ℂ))/(ratio p : ℂ) - 2 =
      (z-(p:ℂ))/(ratio p : ℂ) := by
    conv_rhs => rw [← hf]
    field_simp
    ring
  unfold U slitGreen major
  rw [h1,h2,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  congr 1
  unfold z ratio
  have hh : 0 < p+2 := by linarith
  field_simp

def F (p x s : ℝ) :=
  if b x ≤ s then U p x (height x s)
  else if x < -2 then s * U p x 0 / b x else U p x 0

theorem transplant_slit (p x y : ℝ) : F p x (G x y) = U p x y := by
  have hb : b x ≤ G x y := vertical_mono (by simp) x
  have hn (a : ℝ) : ‖xy x |y| - (a : ℂ)‖ = ‖xy x y - (a : ℂ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),xy_dist,xy_dist,sq_abs]
  rw [F,if_pos hb,height_of_G,U,U,hn,hn]

theorem transplant_zero {p x : ℝ} (hp : -2 < p) (hx : x ≤ p) : F p x 0 = 0 := by
  by_cases h : x < -2
  · have hn : b x ≠ 0 := by
      intro he
      have hh := ((slit_zero _).mp he).2
      rw [xy_re,abs_le] at hh
      linarith
    have hg : 0 < b x := lt_of_le_of_ne (G_nonneg x 0) hn.symm
    rw [F,if_neg (not_le.mpr hg),if_pos h]
    simp
  have hu : U p x 0 = 0 := by
    have hne : p+2 ≠ 0 := by linarith
    unfold U
    rw [xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x - -2),
        abs_of_nonpos (by linarith : x-p ≤ 0),show x - -2 + -(x-p) = p+2 by ring,
        div_self hne,Real.arcosh_zero]
  have he : height x 0 = 0 := by simp [height]
  simp [F,he,hu]

end Split509
end


section
open MeasureTheory Set Real
namespace Split509

def pair (w : ℝ → ℝ → ℝ) (x y r θ : ℝ) : ℝ :=
  w (x+r*cos θ) (y+r*sin θ) + w (x+r*cos θ) (y-r*sin θ)

def Submean (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < y → ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
    IntervalIntegrable (pair w x y r) volume 0 π ∧
    2*π*w x y ≤ ∫ θ in (0:ℝ)..π, pair w x y r θ

def barrier (x y : ℝ) := y + 2*y^2 - x^2

theorem barrier_average (x y r : ℝ) :
    (∫ θ in (0:ℝ)..π, pair barrier x y r θ) = 2*π*barrier x y + π*r^2 := by
  have he : pair barrier x y r = fun θ =>
      (2*barrier x y + 4*r^2) + (-4*x*r)*cos θ + (-6*r^2)*cos θ^2 := by
    funext θ
    unfold pair barrier
    rw [show (y+r*sin θ + 2*(y+r*sin θ)^2 - (x+r*cos θ)^2 +
      (y-r*sin θ + 2*(y-r*sin θ)^2 - (x+r*cos θ)^2)) =
      2*(y+2*y^2-x^2) + 4*r^2*(sin θ^2+cos θ^2) - 4*x*r*cos θ - 6*r^2*cos θ^2 by ring,
      sin_sq_add_cos_sq]
    ring
  rw [he, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]
  · simp [smul_eq_mul]; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem no_contact {w : ℝ → ℝ → ℝ} (hm : Submean w) {x y c δ : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hδ : 0 < δ)
    (maxi : ∀ u v : ℝ, |u-x| ≤ δ → |v-y| ≤ δ →
      w u v + c*barrier u v ≤ w x y + c*barrier x y) : False := by
  obtain ⟨r, hr, hrd, hi, hmean⟩ := hm x y hy δ hδ
  have hb : IntervalIntegrable (fun θ => c*pair barrier x y r θ) volume 0 π := by
    apply Continuous.intervalIntegrable
    unfold pair barrier
    fun_prop
  have hle : (∫ θ in (0:ℝ)..π, pair w x y r θ + c*pair barrier x y r θ) ≤
      ∫ _θ in (0:ℝ)..π, 2*(w x y + c*barrier x y) := by
    apply intervalIntegral.integral_mono_on pi_pos.le (hi.add hb) intervalIntegrable_const
    intro θ _
    have hx : |x+r*cos θ-x| ≤ δ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (abs_cos_le_one θ)).trans hrd.le
    have hu : |y+r*sin θ-y| ≤ δ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (abs_sin_le_one θ)).trans hrd.le
    have hv : |y-r*sin θ-y| ≤ δ := by
      rwa [show y-r*sin θ-y = -(y+r*sin θ-y) by ring, abs_neg]
    unfold pair
    linarith [maxi _ _ hx hu, maxi _ _ hx hv]
  rw [intervalIntegral.integral_add hi hb, intervalIntegral.integral_const_mul,
    barrier_average, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  linarith [mul_pos (mul_pos hc pi_pos) (sq_pos_of_pos hr)]

theorem rectangle {w : ℝ → ℝ → ℝ} (hm : Submean w) {M c R : ℝ}
    (hc : 0 < c) (hR : 0 < R)
    (cont : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2) (Icc (-R,0) (R,R)))
    (base : ∀ x, w x 0 ≤ M)
    (outer : ∀ x y, -R ≤ x → x ≤ R → 0 ≤ y → y ≤ R →
      (x = -R ∨ x = R ∨ y = R) → w x y ≤ M/2)
    (small : c*(R+2*R^2) ≤ M/2)
    {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    w 0 t + c*(t+2*t^2) ≤ M := by
  let F : ℝ × ℝ → ℝ := fun z => w z.1 z.2 + c*barrier z.1 z.2
  have hF : ContinuousOn F (Icc (-R,0) (R,R)) := by
    apply cont.add
    apply Continuous.continuousOn
    unfold barrier
    fun_prop
  have hm0 : ((0,t) : ℝ × ℝ) ∈ Icc (-R,0) (R,R) :=
    ⟨⟨neg_nonpos.mpr hR.le,ht⟩,⟨hR.le,htR⟩⟩
  obtain ⟨⟨x,y⟩, ⟨⟨hxl,hyl⟩,hxr,hyr⟩, hx⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨_,hm0⟩ hF
  have htop : F (x,y) ≤ M := by
    change w x y + c*barrier x y ≤ M
    by_cases h : y = 0
    · subst y
      simp only [barrier, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        mul_zero, add_zero, zero_sub, mul_neg]
      linarith [base x, mul_nonneg hc.le (sq_nonneg x)]
    by_cases ho : x = -R ∨ x = R ∨ y = R
    · have hq : barrier x y ≤ R+2*R^2 := by
        unfold barrier
        nlinarith [sq_nonneg x]
      linarith [outer x y hxl hxr hyl hyr ho, mul_le_mul_of_nonneg_left hq hc.le]
    push Not at ho
    have h1 : -R < x := lt_of_le_of_ne hxl ho.1.symm
    have h2 : x < R := lt_of_le_of_ne hxr ho.2.1
    have h3 : 0 < y := lt_of_le_of_ne hyl (Ne.symm h)
    have h4 : y < R := lt_of_le_of_ne hyr ho.2.2
    let δ := min (min (x+R) (R-x)) (min y (R-y))
    have hδ : 0 < δ := by
      simp only [δ,lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    exfalso
    refine no_contact hm (x := x) (lt_of_le_of_ne hyl (Ne.symm h)) hc hδ ?_
    intro u v hu hv
    have hd : δ ≤ x+R ∧ δ ≤ R-x ∧ δ ≤ y ∧ δ ≤ R-y := by
      simp only [δ, min_le_iff]; aesop
    rw [abs_le] at hu hv
    apply hx (a := (u,v))
    exact ⟨⟨by change -R ≤ u; linarith, by change 0 ≤ v; linarith⟩,
      by change u ≤ R; linarith, by change v ≤ R; linarith⟩
  simpa [F,barrier] using (hx hm0).trans htop

theorem paired_submean (w : ℝ → ℝ → ℝ) (x y r : ℝ) (q : ℝ → ℝ)
    (L : ℝ → ℝ → ℝ) (hq : Integrable q) (he : w x y = ∫ v, q v)
    (hi : Integrable (Function.uncurry L)
       (volume.prod (volume.restrict (Ioc 0 π))))
    (hm : ∀ v, 2*π*q v ≤ ∫ θ in (0:ℝ)..π, L v θ)
    (ht : ∀ θ ∈ Ioc 0 π, (∫ v, L v θ) ≤ pair w x y r θ)
    (hp : IntervalIntegrable (pair w x y r) volume 0 π) :
    2*π*w x y ≤ ∫ θ in (0:ℝ)..π, pair w x y r θ := by
  rw [he, ← integral_const_mul, intervalIntegral.integral_of_le pi_pos.le]
  simp_rw [intervalIntegral.integral_of_le pi_pos.le] at hm
  refine (integral_mono (hq.const_mul (2*π)) hi.integral_prod_left hm).trans ?_
  change (∫ v, ∫ θ in Ioc 0 π, L v θ) ≤ _
  rw [integral_integral_swap hi]
  exact setIntegral_mono_on hi.integral_prod_right hp.1 measurableSet_Ioc ht

end Split509
end


section
open Filter Topology MeasureTheory Set
namespace Split509

theorem vertical_bound (κ : Measure ℝ) [IsFiniteMeasure κ] (H : ℝ → ℝ → ℝ) (d : ℝ)
    (hi : Integrable (Function.uncurry H) (volume.prod κ))
    (hb : ∀ᵐ u ∂κ, (∫ y, H y u) ≤ d) :
    (∫ y, ∫ u, H y u ∂κ) ≤ d * κ.real univ := by
  rw [integral_integral_swap hi]
  have h := integral_mono_ae hi.integral_prod_right (integrable_const d) hb
  simpa [integral_const, smul_eq_mul, mul_comm, Function.uncurry] using h

theorem finite_ftc {F H : ℝ → ℝ} (E : Finset ℝ) (hc : Continuous F)
    (hi : Integrable H) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, x ∉ E → HasDerivAt F (H x) x) :
    (∫ x in a..b, H x) = F b - F a := by
  classical
  induction E using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn
      (fun x hx => hd x hx (by simp)) hi.intervalIntegrable
  | @insert c E _ ih =>
    by_cases h : c ∈ Ioo a b
    · have h1 := ih h.1.le (fun x hx he => hd x ⟨hx.1, hx.2.trans h.2⟩
        (by simp [hx.2.ne, he]))
      have h2 := ih h.2.le (fun x hx he => hd x ⟨h.1.trans hx.1, hx.2⟩
        (by simp [hx.1.ne', he]))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (b := c) hi.intervalIntegrable hi.intervalIntegrable, h1, h2]
      ring
    · apply ih hab
      intro x hx he
      have hne : x ≠ c := fun heq => h (heq ▸ hx)
      exact hd x hx (by simp [he,hne])

theorem cancellation (d e f D E H : ℝ → ℝ) (bad : Finset ℝ)
    (hc : Continuous (fun x => d x*E x - e x*D x))
    (hl : Tendsto (fun x => d x*E x - e x*D x) atBot (𝓝 0))
    (hr : Tendsto (fun x => d x*E x - e x*D x) atTop (𝓝 0))
    (hi : Integrable (fun x => d x * H x)) (hj : Integrable (fun x => D x * f x))
    (hd : ∀ x ∉ bad, HasDerivAt d (e x) x ∧ HasDerivAt e (f x) x ∧
                   HasDerivAt D (E x) x ∧ HasDerivAt E (H x) x) :
    (∫ x, d x*H x) - (∫ x, D x*f x) = 0 := by
  rw [← integral_sub hi hj]
  have h := intervalIntegral_tendsto_integral (hi.sub hj)
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  apply tendsto_nhds_unique h
  have h0 := hr.sub (hl.comp (tendsto_neg_atTop_atBot (G := ℝ)))
  rw [sub_zero] at h0
  apply h0.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  symm
  apply finite_ftc bad hc (hi.sub hj) (show -a ≤ a by linarith)
  intro x _ hx
  obtain ⟨h1,h2,h3,h4⟩ := hd x hx
  convert! (h1.mul h4).sub (h2.mul h3) using 1
  simp only [Pi.sub_apply]
  ring

theorem capacity_bound {a c k : ℝ} (ha : 0 < a) (hk : 0 < k)
    {d f D H J : ℝ → ℝ}
    (hi : Integrable J) (hj : Integrable (fun x => d x * H x))
    (major : ∀ᵐ x, J x ≤ d x * H x)
    (cancel : (∫ x, d x*H x) - (∫ x, D x*f x) = 0)
    (energy : k * Real.log (c/a) ≤ (∫ x, J x) - (∫ x, D x*f x)) :
    c ≤ a := by
  by_contra! h
  have hx := Real.log_pos ((one_lt_div ha).mpr h)
  linarith [mul_pos hk hx, integral_mono_ae hi hj major]

end Split509
end


section
open MeasureTheory Set Filter Topology Polynomial
namespace Split509

def hinge (g G : ℝ → ℝ → ℝ) (x y u : ℝ) :=
  max (u - g x y) 0 - max (u - G x y) 0

structure Comparison (c a : ℝ) where
  positive : 0 < a
  g : ℝ → ℝ → ℝ
  G : ℝ → ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  f : ℝ → ℝ
  D : ℝ → ℝ
  E : ℝ → ℝ
  H : ℝ → ℝ
  bad : Finset ℝ
  κ : ℝ → Measure ℝ
  J : ℝ → ℝ
  cont : Continuous (fun x => d x*E x - e x*D x)
  left : Tendsto (fun x => d x*E x - e x*D x) atBot (𝓝 0)
  right : Tendsto (fun x => d x*E x - e x*D x) atTop (𝓝 0)
  derivs : ∀ x ∉ bad, HasDerivAt d (e x) x ∧ HasDerivAt e (f x) x ∧
                   HasDerivAt D (E x) x ∧ HasDerivAt E (H x) x
  costInt : Integrable (fun x => d x * H x)
  projectedInt : Integrable (fun x => D x * f x)
  remainderInt : Integrable J
  slices : ∀ᵐ x, IsFiniteMeasure (κ x) ∧ (κ x).real univ = H x ∧
    Integrable (Function.uncurry (hinge g G x)) (volume.prod (κ x)) ∧
    (∀ᵐ u ∂κ x, (∫ y, hinge g G x y u) ≤ d x) ∧
    J x = ∫ y, ∫ u, hinge g G x y u ∂κ x
  energy : 2*Real.pi * Real.log (c/a) ≤ (∫ x, J x) - (∫ x, D x*f x)

theorem Comparison.bound {c a : ℝ} (T : Comparison c a) : c ≤ a := by
  apply capacity_bound T.positive (by positivity : 0 < 2*Real.pi)
    T.remainderInt T.costInt _
    (cancellation T.d T.e T.f T.D T.E T.H T.bad T.cont T.left T.right
      T.costInt T.projectedInt T.derivs) T.energy
  filter_upwards [T.slices] with x hx
  obtain ⟨hfin, hm, hi, hb, hj⟩ := hx
  rw [hj, ← hm]
  exact vertical_bound _ _ _ hi hb

end Split509
end


section
open Set Metric Filter Topology MeasureTheory Bornology Polynomial
namespace Split509

def profile (q : ℂ[X]) (r x y : ℝ) := green q r (xy x y)
def W (g : ℝ → ℝ → ℝ) (x : ℝ) := ∫ y, g x y - G x y
def deficit (g : ℝ → ℝ → ℝ) (p x : ℝ) := W g p - W g x

def starValues (g : ℝ → ℝ → ℝ) (x y : ℝ) : Set ℝ :=
  {v | ∃ E : Set ℝ, MeasurableSet E ∧ IsBounded E ∧ volume.real E = 2*y ∧
    v = W g x + (∫ t in Icc (-y) y, G x t) - ∫ t in E, g x t}

def Wstar (g : ℝ → ℝ → ℝ) (x y : ℝ) := sSup (starValues g x y)

variable {q : ℂ[X]} {r x y p : ℝ} {g : ℝ → ℝ → ℝ}

lemma xy_cont (x : ℝ) : Continuous (xy x) := by unfold xy; fun_prop

lemma G_cont (x : ℝ) : Continuous (G x) := slit_continuous.comp (xy_cont x)

lemma prof_cont (hr : 0 < r) (q : ℂ[X]) (x : ℝ) :
    Continuous (profile q r x) := (green_continuous q hr).comp (xy_cont x)

lemma prof_nn (hn : q.natDegree ≠ 0) (hr : 0 < r) (x y : ℝ) :
    0 ≤ profile q r x y := by
  by_cases h : xy x y ∈ body q r
  · exact (green_zero h).ge
  · exact (green_pos hn hr h).le

lemma compact_low (hn : q.natDegree ≠ 0) (hr : 0 < r) (x u : ℝ) :
    IsCompact {y | profile q r x y ≤ u} := by
  refine isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le (prof_cont hr q x) continuous_const,?_⟩
  have ht : Tendsto (xy x) (cobounded ℝ) (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    apply tendsto_atTop_mono _ tendsto_norm_cobounded_atTop
    intro w
    simpa using Complex.abs_im_le_norm (xy x w)
  have he := q.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn))
    (tendsto_norm_atTop_iff_cobounded.mpr ht)
  have ha := tendsto_atTop_mono
    (fun y => le_max_right (r^q.natDegree) ‖q.eval (xy x y)‖) he
  have hp : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hd : Tendsto (profile q r x) (cobounded ℝ) atTop := by
    unfold profile green
    simp only [sub_eq_add_neg]
    exact Tendsto.const_mul_atTop (inv_pos.mpr hp)
      ((Real.tendsto_log_atTop.comp ha).atTop_add tendsto_const_nhds)
  rw [isBounded_def]
  exact (hd.eventually (eventually_gt_atTop u)).mono fun _ h => not_le.mpr h

theorem star_trial (hn : q.natDegree ≠ 0) (hr : 0 < r)
    {E : Set ℝ} (he : IsCompact E) (hlen : volume.real E = 2*y) (x : ℝ) :
    W (profile q r) x + (∫ t in Icc (-y) y, G x t) - (∫ t in E, profile q r x t)
    ≤ Wstar (profile q r) x y := by
  apply le_csSup _ (show _ ∈ starValues (profile q r) x y from
    ⟨E,he.measurableSet,he.isBounded,hlen,rfl⟩)
  refine ⟨W (profile q r) x + (∫ t in Icc (-y) y, G x t),?_⟩
  rintro _ ⟨S,_,_,_,rfl⟩
  exact sub_le_self _ (integral_nonneg (fun t => prof_nn hn hr x t))

theorem star_base (hn : q.natDegree ≠ 0) (hr : 0 < r) (x : ℝ) :
    Wstar (profile q r) x 0 = W (profile q r) x := by
  have h := star_trial hn hr (E := ∅) isCompact_empty (y := 0) (by simp) x
  simp at h
  refine le_antisymm (csSup_le ?_ ?_) h
  · exact ⟨_, ∅,MeasurableSet.empty,by simp,by simp,rfl⟩
  · rintro _ ⟨S,_,_,_,rfl⟩
    have hh : 0 ≤ ∫ t in S, profile q r x t :=
      integral_nonneg fun t => prof_nn hn hr x t
    simpa using sub_le_self (W (profile q r) x) hh

structure StarInput (g : ℝ → ℝ → ℝ) (p : ℝ) : Prop where
  positive : 0 < W g p
  maximum : ∀ x, W g x ≤ W g p
  integrable : ∀ x, Integrable (fun y => g x y - G x y)
  mean : ∀ a, Submean (fun X y => Wstar g (a+X) y)
  cont : ∀ a R : ℝ, ContinuousOn (fun z : ℝ × ℝ => Wstar g (a+z.1) z.2)
    (Icc (-R,0) (R,R))
  tail : ∀ a L : ℝ, ∃ R : ℝ, 0 < R ∧ L ≤ R ∧
    ∀ x y, -R ≤ x → x ≤ R → 0 ≤ y → y ≤ R →
      (x = -R ∨ x = R ∨ y = R) → Wstar g (a+x) y ≤ W g p / 2

theorem star_deficit (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (h : StarInput (profile q r) p) (a L : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → t ≤ L →
      Wstar (profile q r) a t + c*(t+2*t^2) ≤ W (profile q r) p := by
  obtain ⟨R,hR,hl,ho⟩ := h.tail a L
  let c := (W (profile q r) p / 2)/(R+2*R^2)
  have hp := h.positive
  have hc : 0 < c := by unfold c; positivity
  have he : c*(R+2*R^2) ≤ W (profile q r) p/2 := by
    unfold c
    rw [div_mul_cancel₀ _ (by positivity)]
  refine ⟨c,hc,?_⟩
  intro t ht ht'
  have hh := rectangle (h.mean a) hc hR (h.cont a R)
    (fun x => (star_base hn hr (a+x)).le.trans (h.maximum _)) ho he ht (ht'.trans hl)
  simpa only [add_zero] using hh

theorem gap (hn : q.natDegree ≠ 0) (hr : 0 < r) (h : StarInput (profile q r) p)
    (v : ℝ) : xy p v ∉ body q r := by
  intro hv
  obtain ⟨c,hc,hd⟩ := star_deficit hn hr h p 1
  obtain ⟨δ,hδ,he⟩ := (Metric.continuousAt_iff (a := v)).mp
    (prof_cont hr q p).continuousAt (c/4) (by positivity)

  let t := min 1 (δ/2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < δ := (min_le_right _ _).trans_lt (by linarith)
  have hlen : volume.real (Icc (v-t) (v+t)) = 2*t := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hs := star_trial hn hr isCompact_Icc hlen p
  have hu : (∫ w in Icc (v-t) (v+t), profile q r p w) ≤
      ∫ _w in Icc (v-t) (v+t), c/4 := by
    apply setIntegral_mono_on ((prof_cont hr q p).continuousOn.integrableOn_compact
      isCompact_Icc) (integrableOn_const (isCompact_Icc.measure_ne_top)) measurableSet_Icc
    intro w hw
    have hw' : dist w v < δ := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hw.1,hw.2]
    have hw'' := he hw'
    rw [Real.dist_eq,show profile q r p v = 0 from green_zero hv,sub_zero] at hw''
    exact (le_abs_self _).trans hw''.le
  rw [setIntegral_const,hlen,smul_eq_mul] at hu
  have hg : 0 ≤ ∫ w in Icc (-t) t, G p w := integral_nonneg fun _ => G_nonneg _ _
  linarith [hd t ht.le (min_le_left _ _),mul_pos hc ht,mul_pos hc (sq_pos_of_pos ht)]

end Split509
end


section
open Set Metric Filter Topology MeasureTheory
namespace Split509

def P (p x s : ℝ) :=
  s - ∫ u in Ioi s, ((deriv (F p x) u)^2 - 1)
def D (p x : ℝ) := -P p x 0
def Q (p x s : ℝ) :=
  -(∫ u in Ioi s, 2 * deriv (F p x) u * deriv (fun v => F p v u) x -
    deriv (fun v => P p v u) x)

def remainder (p x s : ℝ) :=
  (derivWithin (fun v => F p v s) (Ici x) x)^2 -
    derivWithin (fun v => Q p v s) (Ici x) x

def density (j : ℝ → ℝ) := deriv (deriv j)
end Split509

end


section
open Set Filter Topology MeasureTheory
namespace Split509

abbrev Field2 := ℝ → ℝ → ℝ
abbrev plane := (volume : Measure ℝ).prod (volume : Measure ℝ)
def disk (R : ℝ) := {z : ℝ × ℝ | ‖xy z.1 z.2‖ < R}
def trial (g : Field2) (p : ℝ) : Field2 := fun x y => F p x (g x y)
def dotGrad (v h : Field2) (z : ℝ × ℝ) :=
  deriv (fun x => v x z.2) z.1 * deriv (fun x => h x z.2) z.1 +
  deriv (v z.1) z.2 * deriv (h z.1) z.2
def pairing (v h : Field2) (R : ℝ) := ∫ z in disk R, dotGrad v h z ∂plane
def residual (g : Field2) (p : ℝ) (z : ℝ × ℝ) :=
  remainder p z.1 (g z.1 z.2) - remainder p z.1 (G z.1 z.2)
def projected (g : Field2) (p x : ℝ) := D p x * density (deficit g p) x
def referenceEnergy (a R : ℝ) := 2*Real.pi*(Real.log R - Real.log a)

theorem exhaust {f : ℝ × ℝ → ℝ} (hi : Integrable f plane) :
    Tendsto (fun R => ∫ z in disk R, f z ∂plane) atTop (𝓝 (∫ z, f z ∂plane)) := by
  have hm (R : ℝ) : MeasurableSet (disk R) := by
    exact (isOpen_lt (show Continuous (fun z : ℝ × ℝ => ‖xy z.1 z.2‖) by
      unfold xy; fun_prop) continuous_const).measurableSet
  have hmono : Monotone disk := fun _ _ hab _ hz => lt_of_lt_of_le hz hab
  have hu : ⋃ R, disk R = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.mpr ?_
    exact ⟨‖xy z.1 z.2‖ + 1, lt_add_one (‖xy z.1 z.2‖)⟩
  have h := tendsto_setIntegral_of_monotone hm hmono (hi.integrableOn (s := ⋃ R, disk R))
  rwa [hu,setIntegral_univ] at h

theorem square_bound {v h : Field2} {R : ℝ}
    (hv : IntegrableOn (dotGrad v v) (disk R) plane)
    (hh : IntegrableOn (dotGrad h h) (disk R) plane)
    (hm : IntegrableOn (dotGrad v h) (disk R) plane) :
    2 * pairing v h R - pairing h h R ≤ pairing v v R := by
  unfold pairing
  rw [← integral_const_mul, ← integral_sub (hm.const_mul 2) hh]
  apply integral_mono ((hm.const_mul 2).sub hh) hv
  intro z
  change 2 * dotGrad v h z - dotGrad h h z ≤ dotGrad v v z
  unfold dotGrad
  nlinarith [sq_nonneg (deriv (fun x => v x z.2) z.1 - deriv (fun x => h x z.2) z.1),
    sq_nonneg (deriv (v z.1) z.2 - deriv (h z.1) z.2)]

structure Planar (g : Field2) (p r c : ℝ) : Prop where
  balance : ∃ flux : ℝ → ℝ, Tendsto flux atTop (𝓝 0) ∧ ∀ᶠ R in atTop,
    pairing (trial g p) (trial g p) R - pairing (U p) (U p) R =
      (∫ z in disk R, residual g p z ∂plane) - (∫ x, projected g p x) + flux R
  slit : Tendsto (fun R => pairing (U p) (U p) R - referenceEnergy (ratio p) R) atTop (𝓝 0)
  auxiliary : ∃ h : Field2,
    (∀ᶠ R in atTop, IntegrableOn (dotGrad (trial g p) (trial g p)) (disk R) plane ∧
      IntegrableOn (dotGrad h h) (disk R) plane ∧
      IntegrableOn (dotGrad (trial g p) h) (disk R) plane) ∧
    Tendsto (fun R => pairing (trial g p) h R - referenceEnergy (ratio p) R) atTop (𝓝 0) ∧
    Tendsto (fun R => pairing h h R - referenceEnergy (c/r) R) atTop (𝓝 0)

theorem Planar.lower {g : Field2} {p r c : ℝ} (H : Planar g p r c)
    (hr : 0 < r) (hc : 0 < c) (ha : 0 < ratio p) (hi : Integrable (residual g p) plane) :
    2*Real.pi*Real.log (c/(r*ratio p)) ≤
      (∫ x, ∫ y, residual g p (x,y)) - ∫ x, projected g p x := by
  obtain ⟨flux,hf,he⟩ := H.balance
  obtain ⟨h,hint,hm,hh⟩ := H.auxiliary
  have hlow := (((hm.const_mul 2).sub hh).sub H.slit).add_const
    (2*Real.pi*Real.log (c/(r*ratio p)))
  have hupp := ((exhaust hi).sub_const (∫ x, projected g p x)).add hf
  simp only [mul_zero,sub_zero,zero_add,add_zero] at hlow hupp
  rw [← integral_prod _ hi]
  apply le_of_tendsto_of_tendsto hlow hupp
  filter_upwards [hint,he] with R hintR heR
  obtain ⟨hv,hh',hm'⟩ := hintR
  rw [← heR]
  unfold referenceEnergy
  rw [Real.log_div hc.ne' (mul_pos hr ha).ne',Real.log_mul hr.ne' ha.ne',
    Real.log_div hc.ne' hr.ne']
  linarith only [square_bound hv hh' hm']

end Split509
end


section
open Polynomial Set Metric Topology Filter
namespace Split509
variable {f : ℂ[X]} {A B S : Set ℂ}

def parts (S : Set ℂ) : Set (Set ℂ × Set ℂ) :=
  {u | u.1.Nonempty ∧ u.2.Nonempty ∧ IsCompact u.1 ∧ IsCompact u.2 ∧
    Disjoint u.1 u.2 ∧ S = u.1 ∪ u.2}

def BodySplit : Prop :=
  ∀ (q : ℂ[X]) (r : ℝ), q.Monic → q.natDegree ≠ 0 → 0 < r →
    (∃ c, body q r ⊆ closedBall c (2*r)) ∨
    ∃ u ∈ parts (body q r), Disjoint (closedConvexHull ℝ u.1) (closedConvexHull ℝ u.2) ∧
      cap u.1 + cap u.2 ≤ r

end Split509
end


section
open Polynomial Set Metric
namespace Split509

def pulled (q : ℂ[X]) (o w : ℂ) := q.comp (C w * X + C o)
def coord (o w z : ℂ) := ((z-o)/w).re
def side (q : ℂ[X]) (r : ℝ) (o w : ℂ) (p : ℝ) :=
  body q r ∩ {z | coord o w z ≤ p}

variable {q : ℂ[X]} {r p : ℝ} {o w z : ℂ}

lemma pulled_degree (hw : w ≠ 0) : (pulled q o w).natDegree = q.natDegree := by
  simp [pulled,natDegree_comp,natDegree_add_C,natDegree_C_mul hw]

lemma pulled_body (hw : w ≠ 0) :
    (z-o)/w ∈ body (pulled q o w) r ↔ z ∈ body q r := by
  have he : w*((z-o)/w) + o = z := by field_simp; ring
  simp only [body, mem_ofPred_eq,pulled_degree hw]
  simp [pulled,eval_comp,he]

lemma coord_cont (o w : ℂ) : Continuous (coord o w) := by
  unfold coord
  fun_prop

lemma coord_neg (o w z : ℂ) : coord o (-w) z = -coord o w z := by
  simp [coord,div_neg]

lemma side_compact (hn : q.natDegree ≠ 0) (r : ℝ) (o w : ℂ) (p : ℝ) :
    IsCompact (side q r o w p) :=
  (body_compact hn r).inter_right (isClosed_le (coord_cont o w) continuous_const)

lemma union_sides (q : ℂ[X]) (r : ℝ) (o w : ℂ) (p : ℝ) :
    body q r = side q r o w p ∪ side q r o (-w) (-p) := by
  ext u
  simp only [side,mem_union,mem_inter_iff,mem_ofPred_eq,coord_neg,neg_le_neg_iff,
    ← and_or_left,le_total,and_true]

lemma hull_strict {S : Set ℂ} (hc : IsCompact S) (hne : S.Nonempty)
    (h : ∀ u ∈ S, coord o w u < p) :
    ∀ z ∈ closedConvexHull ℝ S, coord o w z < p := by
  obtain ⟨u,hu,hm⟩ := hc.exists_isMaxOn hne (coord_cont o w).continuousOn
  let L : ℂ →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.mulRight ℝ w⁻¹)
  have he : {v | coord o w v ≤ coord o w u} = {v | L v ≤ L u} := by
    ext v
    simp [coord,div_eq_mul_inv,sub_mul,L]
  have hv : Convex ℝ {v | coord o w v ≤ coord o w u} := by
    rw [he]; exact convex_halfSpace_le L.isLinear _
  have hs : S ⊆ {v | coord o w v ≤ coord o w u} := fun _ h' => hm h'
  intro v hv'
  exact lt_of_le_of_lt (closedConvexHull_min hs hv
    (isClosed_le (coord_cont o w) continuous_const) hv' : coord o w v ≤ coord o w u) (h u hu)

lemma strict_cut (hn : q.natDegree ≠ 0) (hr : 0 < r) (hw : w ≠ 0)
    (hs : StarInput (profile (pulled q o w) r) p) (hz : z ∈ body q r) :
    coord o w z ≠ p := by
  intro he
  have he' : xy p ((z-o)/w).im = (z-o)/w := by
    apply Complex.ext
    · rw [xy_re]; exact he.symm
    · rw [xy_im]
  have hd : (pulled q o w).natDegree ≠ 0 := by rwa [pulled_degree hw]
  apply gap hd hr hs ((z-o)/w).im
  rw [he',pulled_body hw]
  exact hz

end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {o w z : ℂ} {r p s x d : ℝ}

lemma radial_slit (z : ℂ) : ‖z‖ ≤ exp (slitGreen z) + 1 := by
  have hh := norm_add_le (z+2) (z-2)
  rw [show z+2+(z-2) = 2*z by ring,norm_mul] at hh
  norm_num at hh
  have hu : cosh (slitGreen z) = major z := cosh_arcosh (major_ge z)
  rw [cosh_eq,major] at hu
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (slit_nonneg z))]

lemma upper_radius (hp : -2 < p) (hp' : p < 2) (x y : ℝ) :
    ‖xy x y‖ ≤ ratio p * exp (U p x y) + 3 := by
  have ha : 0 < ratio p := by unfold ratio; linarith
  have hm : |midpoint p| ≤ 2 := by rw [abs_le];unfold midpoint;constructor <;> linarith
  rw [U_is_slit hp]
  have h := radial_slit ((xy x y - (midpoint p : ℂ)) / (ratio p : ℂ))
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_le_iff₀ ha] at h
  have hu := norm_le_norm_sub_add (xy x y) (midpoint p : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hu
  have hl : ratio p ≤ 1 := by unfold ratio;linarith
  linarith

lemma height_radius (x s : ℝ) :
    exp s - exp (-s) ≤ ‖xy x (height x s)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he : ‖xy x (height x s)‖^2 = x^2 + height x s ^ 2 := by
    simpa using xy_dist x (height x s) 0
  rw [he,show exp s - exp (-s) = 2*sinh s by rw [sinh_eq]; ring]
  have ht := le_max_left ((4 * cosh s ^ 2 - x^2) * (tanh s)^2) 0
  rw [← Real.sq_sqrt'] at ht
  unfold height
  refine le_trans ?_ (add_le_add (le_refl _) ht)
  rw [tanh_eq_sinh_div_cosh,div_pow,← mul_div_assoc]
  have hc : 0 < cosh s := cosh_pos s
  field_simp
  nlinarith [congrArg (fun q => x^2*q) (cosh_sq s),sq_nonneg x]

lemma b_small (hx : 0 < b x) : exp (b x) ≤ |x| := by
  have ht : 2 < |x| := by
    by_contra! h
    exact hx.ne' ((slit_zero (xy x 0)).mpr (by simp [slit,h]))
  have h : cosh (b x) = major (xy x 0) := cosh_arcosh (major_ge _)
  rw [cosh_eq, major_formula,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  rcases lt_abs.mp ht with h'|h'
  · rw [abs_of_pos (by linarith : 0 < x - -2),abs_of_pos (by linarith : 0 < x-2)] at h
    linarith [exp_pos (-b x),le_abs_self x]
  · rw [abs_of_neg (by linarith : x - -2 < 0),abs_of_neg (by linarith : x-2 < 0)] at h
    linarith [exp_pos (-b x),neg_le_abs x]

lemma U_lower (hp : -2 < p) (hp' : p < 2) (hd : 0 < d)
    {t y : ℝ} (ht : log (4/(1-exp (-d))) ≤ t)
    (ht' : exp t - 1 ≤ ‖xy x y‖) :
    t - log (ratio p) - d ≤ U p x y := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have hk : 0 < 1-exp (-d) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  have hm := (div_le_iff₀ hk).mp ((log_le_iff_le_exp (by positivity)).mp ht)
  rw [← exp_le_exp,sub_eq_add_neg _ d,exp_add,exp_sub,exp_log ha,
    div_mul_eq_mul_div, div_le_iff₀ ha]
  linarith [upper_radius hp hp' x y]

lemma F_lower (hp : -2 < p) (hp' : p < 2) (hd : 0 < d)
    (hs : 0 < s) (hk : -log (ratio p) ≤ s)
    (ht : log (4/(1-exp (-d))) ≤ s)
    (hb : b x ≤ s + d) : s - log (ratio p) - 2*d ≤ F p x s := by
  by_cases h : b x ≤ s
  · rw [F,if_pos h]
    have hu := U_lower (x:=x) (y:=height x s) hp hp' hd ht
      ((sub_le_sub_left (exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)) _).trans (height_radius x s))
    linarith
  rw [F, if_neg h]
  have hb' : 0 < b x := hs.trans (not_le.mp h)
  have he : exp (b x) - 1 ≤ ‖xy x 0‖ := by
    rw [xy_zero,Complex.norm_real,Real.norm_eq_abs]
    linarith [b_small hb']
  have hu := U_lower hp hp' hd (ht.trans (not_le.mp h).le) he
  split_ifs
  · rw [le_div_iff₀ hb']
    nlinarith [mul_le_mul_of_nonneg_left hu hs.le,
      mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr (not_le.mp h).le),
      mul_le_mul_of_nonneg_left hb hs.le,mul_le_mul_of_nonneg_right (not_le.mp h).le hd.le]
  · linarith

lemma to_plane (z : ℂ) : xy z.re z.im = z := by apply Complex.ext <;> simp

lemma scaled_infinity (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (o : ℂ) (hw : ‖w‖ = r) :
    Tendsto (fun z : ℂ => green (pulled q o w) r z - log ‖z‖) (cobounded ℂ) (𝓝 0) := by
  have hw' : 0 < ‖w‖ := hw.symm ▸ hr
  have hin : Tendsto (fun z : ℂ => w*z+o) (cobounded ℂ) (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    apply tendsto_atTop_mono _
      ((Tendsto.const_mul_atTop hw' (tendsto_norm_cobounded_atTop (E:=ℂ))).atTop_add
        (tendsto_const_nhds (x:=-‖o‖)))
    intro z
    rw [← norm_mul,← sub_eq_add_neg]
    linarith [norm_sub_le (w*z+o) o,show ‖w*z+o-o‖ = ‖w*z‖ by simp]
  have hlog : Tendsto (fun z : ℂ => log ‖w+o*z⁻¹‖) (cobounded ℂ) (𝓝 (log r)) := by
    have hu : Tendsto (fun z : ℂ => w+o*z⁻¹) (cobounded ℂ) (𝓝 w) := by
      simpa using ((tendsto_inv₀_cobounded (α:=ℂ)).const_mul o).const_add w
    exact hw ▸ hu.norm.log hw'.ne'
  have hg := ((green_infinity hm hn hr).comp hin).add hlog
  rw [neg_add_cancel] at hg
  apply hg.congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0),
    (tendsto_norm_atTop_iff_cobounded.mpr hin).eventually (eventually_gt_atTop 0)] with z hz hz'
  have hne := norm_pos_iff.mp hz
  have hq : green (pulled q o w) r z = green q r (w*z+o) := by
    rw [green,pulled_degree (norm_pos_iff.mp hw'),green]
    simp [pulled,eval_comp]
  have hquot : w+o*z⁻¹ = (w*z+o)/z := by field_simp
  rw [Function.comp_apply,hq,hquot,norm_div,log_div hz'.ne' hz.ne']
  ring

def trialC (q : ℂ[X]) (r p : ℝ) (z : ℂ) := F p z.re (green q r z)

theorem trial_lower_at_infinity (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (o : ℂ) (hw : ‖w‖ = r) (hp : -2 < p) (hp' : p < 2)
    (hd : 0 < d) : ∀ᶠ z : ℂ in cobounded ℂ,
      log ‖z‖ - log (ratio p) - d ≤ trialC (pulled q o w) r p z := by
  let e := d/3
  have he : 0 < e := by unfold e; positivity
  have hs := scaled_infinity hm hn hr o hw
  have ht : Tendsto (green (pulled q o w) r) (cobounded ℂ) atTop := by
    simpa using ((tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop (E:=ℂ))).atTop_add hs)
  filter_upwards [hs.eventually (lt_mem_nhds (show -e < (0:ℝ) by linarith)),
    ht.eventually (eventually_gt_atTop 0),ht.eventually (eventually_ge_atTop (-log (ratio p))),
    ht.eventually (eventually_ge_atTop (log (4/(1-exp (-e)))))] with z hz h0 hk h
  have hb : b z.re ≤ green (pulled q o w) r z + e := by
    rcases le_or_gt (b z.re) 0 with h'|h'
    · linarith
    have hu := (b_small h').trans (Complex.abs_re_le_norm z)
    have hl := log_le_log (exp_pos _) hu
    rw [log_exp] at hl
    linarith
  unfold trialC
  linarith [F_lower hp hp' he h0 hk h hb,show d=3*e by unfold e; ring]
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {o w z : ℂ} {r p s x d : ℝ}

variable {v : ℂ → ℝ} {L : ℝ≥0}
def planeOf (v : ℂ → ℝ) : Field2 := fun x y => v (xy x y)

lemma pairing_grad (hd : DifferentiableAt ℝ v z) :
    dotGrad (planeOf v) (planeOf v) (z.re,z.im) = ‖∇ v z‖ ^2 := by
  have hx : HasDerivAt (fun x => xy x z.im) 1 z.re := by
    simpa [xy] using (hasDerivAt_id' z.re).ofReal_comp.add_const ((z.im:ℂ)*Complex.I)
  have hy : HasDerivAt (fun y => xy z.re y) Complex.I z.im := by
    simpa [xy] using (((hasDerivAt_id' z.im).ofReal_comp.mul_const Complex.I).const_add (z.re:ℂ))
  have hd' : HasFDerivAt v (fderiv ℝ v z) (xy z.re z.im) := by
    rw [to_plane];exact hd.hasFDerivAt
  have hdx : deriv (fun x => planeOf v x z.im) z.re = (fderiv ℝ v z) 1 :=
    (hd'.comp_hasDerivAt (f := fun x => xy x z.im) z.re hx).deriv
  have hdy : deriv (planeOf v z.re) z.im = (fderiv ℝ v z) Complex.I :=
    (hd'.comp_hasDerivAt _ hy).deriv
  unfold dotGrad
  rw [hdx,hdy,← inner_gradient_left,← inner_gradient_left,Complex.sq_norm,Complex.normSq_apply]
  simp [-inner_gradient_left]

lemma ball_pairing (hv : LipschitzWith L v) (R : ℝ) :
    pairing (planeOf v) (planeOf v) R = energyBall v R := by
  have hm : MeasurableSet (disk R) := by
    exact (isOpen_lt (show Continuous (fun z : ℝ × ℝ => ‖xy z.1 z.2‖) by
      unfold xy; fun_prop) continuous_const).measurableSet
  have hs : ∀ᵐ z : ℂ, ‖z‖ ≠ R := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Metric.sphere,dist_zero_right] using
      Measure.addHaar_sphere volume (0:ℂ) R
  rw [pairing, energyBall,← integral_indicator hm, ← integral_indicator measurableSet_closedBall]
  change (∫ p : ℝ × ℝ, (disk R).indicator (dotGrad (planeOf v) (planeOf v)) p) = _
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hv.ae_differentiableAt (μ := volume),hs] with z hz hR
  simp only [Complex.measurableEquivRealProd_apply,indicator,disk,mem_ofPred_eq,
    to_plane,mem_closedBall,dist_zero_right,pairing_grad hz,lt_iff_le_and_ne,ne_eq,hR,not_false_eq_true,and_true]

end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {o w z : ℂ} {r p s x d : ℝ}

def scaleOut (p : ℝ) (z : ℂ) : ℂ := (z - (midpoint p : ℂ))/(ratio p : ℂ)
def refC (p : ℝ) (z : ℂ) := slitGreen (scaleOut p z)
def jouk (p : ℝ) (w : ℂ) := (midpoint p : ℂ) + (ratio p : ℂ)*(w+w⁻¹)
def jac (a : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ
def dj (p : ℝ) (w : ℂ) := (ratio p : ℂ) * (1 + -1 / w^2)

lemma jac_det (a : ℂ) : (jac a).det = ‖a‖^2 := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,
    jac,Complex.sq_norm,Complex.normSq_apply]

lemma jouk_deriv (p : ℝ) (hw : 1 < ‖w‖) : HasFDerivAt (jouk p) (jac (dj p w)) w := by
  have hn : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : HasDerivAt (jouk p) (dj p w) w :=
    (((hasDerivAt_id' w).add ((hasDerivAt_id' w).inv hn)).const_mul
      (ratio p : ℂ)).const_add (midpoint p : ℂ)
  exact he.hasFDerivAt.restrictScalars ℝ

lemma scale_jouk (hp : -2 < p) (w : ℂ) : scaleOut p (jouk p w) = w + w⁻¹ := by
  have ha : (ratio p : ℂ) ≠ 0 := by exact_mod_cast (show ratio p ≠ 0 by unfold ratio;linarith)
  rw [scaleOut,jouk,add_sub_cancel_left,mul_div_cancel_left₀ _ ha]

lemma jouk_inj (hp : -2 < p) : InjOn (jouk p) {w : ℂ | 1 < ‖w‖} := by
  intro u hu v hv he
  change 1 < ‖u‖ at hu
  change 1 < ‖v‖ at hv
  have h := congrArg (scaleOut p) he
  rw [scale_jouk hp,scale_jouk hp] at h
  have hu' := norm_pos_iff.mp (zero_lt_one.trans hu)
  have hv' := norm_pos_iff.mp (zero_lt_one.trans hv)
  have hne : u*v ≠ 1 := by
    intro hd
    have hg : 1 < ‖u*v‖ := by rw [norm_mul];exact one_lt_mul_of_lt_of_le hu hv.le
    rw [hd,norm_one] at hg
    exact lt_irrefl _ hg
  have h0 : (u-v)*(u*v-1)=0 := by
    field_simp at h
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne))

lemma ref_jouk (hp : -2 < p) (hw : 1 < ‖w‖) :
    refC p (jouk p w) = log ‖w‖ := by
  have hw' := norm_pos_iff.mp (zero_lt_one.trans hw)
  rw [refC, scale_jouk hp]
  exact slit_formula hw.le (by rw [add_mul,inv_mul_cancel₀ hw',sq])

lemma ref_diff (hp : -2 < p) (hw : 1 < ‖w‖) :
    DifferentiableAt ℝ (refC p) (jouk p w) := by
  have h : scaleOut p (jouk p w) ∉ slit := by
    intro hm
    have ht : refC p (jouk p w) = 0 := (slit_zero _).mpr hm
    rw [ref_jouk hp hw] at ht
    exact (log_pos hw).ne' ht
  exact ((slit_harmonic h).1.differentiableAt (by norm_num)).comp _ (by unfold scaleOut;fun_prop)

theorem conformal_product (a b : ℂ) :
    (inner ℝ b a)^2 + (inner ℝ b (Complex.I*a))^2 = ‖a‖^2 * ‖b‖^2 := by
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

lemma jac_energy {f : ℂ → ℂ} {g : ℂ → ℝ} {a : ℂ}
    (hf : HasFDerivAt f (jac a) w) (hg : DifferentiableAt ℝ g (f w)) :
    |(jac a).det| • (‖∇ g (f w)‖^2) = ‖∇ (g ∘ f) w‖^2 := by
  have h := (hg.hasFDerivAt.comp w hf).fderiv
  have ha (x : ℂ) : inner ℝ (∇ (g ∘ f) w) x = inner ℝ (∇ g (f w)) (x*a) := by
    rw [inner_gradient_left,inner_gradient_left,h];rfl
  have hx := conformal_product 1 (∇ (g ∘ f) w)
  rw [ha,ha,one_mul,mul_one,norm_one,one_pow,one_mul] at hx
  rw [smul_eq_mul,jac_det,abs_of_nonneg (sq_nonneg _),← hx,conformal_product]

theorem jouk_energy (hp : -2 < p) (hw : 1 < ‖w‖) :
    |(jac (dj p w)).det| • (‖∇ (refC p) (jouk p w)‖^2) = (‖w‖^2)⁻¹ := by
  have hw' := zero_lt_one.trans hw
  have h : HasGradientAt (refC p ∘ jouk p) ((‖w‖^2)⁻¹ • w) w := by
    have hg := grad_log_rad (z:=w) 0 (by simpa using hw')
    simp only [sub_zero] at hg
    apply hg.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hw)] with u hu
    exact ref_jouk hp hu
  rw [jac_energy (jouk_deriv p hw) (ref_diff hp hw),h.gradient,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

def preDisk (p R : ℝ) : Set ℂ := {w | 1 < ‖w‖ ∧ ‖jouk p w‖ < R}

lemma preDisk_meas (p R : ℝ) : MeasurableSet (preDisk p R) := by
  change MeasurableSet ({w : ℂ | 1 < ‖w‖} ∩ {w : ℂ | ‖jouk p w‖ < R})
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_const measurable_norm
  · exact measurableSet_lt (show Measurable (fun w => ‖jouk p w‖) by unfold jouk; fun_prop)
      measurable_const

lemma im_ne_zero : ∀ᵐ z : ℂ, z.im ≠ 0 := by
  rw [ae_iff]
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((MeasurableSet.univ.prod (measurableSet_singleton (0:ℝ))).nullMeasurableSet)
  change volume _ = ((volume:Measure ℝ).prod volume) _ at h
  rw [Measure.prod_prod,measure_singleton,mul_zero] at h
  simpa only [ne_eq,not_not,preimage,Complex.measurableEquivRealProd_apply,
    mem_prod,mem_univ,true_and,mem_singleton_iff] using h

lemma preDisk_image (hp : -2 < p) (R : ℝ) :
    jouk p '' preDisk p R =ᵐ[volume] ball (0:ℂ) R := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have ha' : (ratio p : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  filter_upwards [im_ne_zero] with z hz
  apply propext
  change z ∈ jouk p '' preDisk p R ↔ z ∈ ball (0 : ℂ) R
  rw [mem_ball,dist_zero_right]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hw.2
  intro h
  let t := scaleOut p z
  have hn : t ∉ slit := by
    intro ht
    have him : t.im = 0 := ht.1
    simp [t,scaleOut,Complex.div_ofReal_im,ha.ne',hz] at him
  obtain ⟨d,hd,hw⟩ := outside_branch hn
  let w := (t+d)/2
  have hw' : 1 < ‖w‖ := hw
  have hw0 := norm_pos_iff.mp (zero_lt_one.trans hw')
  have ht : w + w⁻¹ = t := by
    field_simp
    unfold w
    linear_combination hd/4
  have hj : jouk p w = z := by
    rw [jouk,ht]
    unfold t scaleOut
    rw [mul_div_cancel₀ _ ha', add_sub_cancel]
  exact ⟨w,⟨hw',by rwa [hj]⟩,hj⟩

lemma ref_energy (hp : -2 < p) (R : ℝ) :
    pairing (U p) (U p) R = ∫ w in preDisk p R, (‖w‖^2)⁻¹ := by
  have hu : planeOf (refC p) = U p := by ext x y;exact (U_is_slit hp x y).symm
  have hm : MeasurableSet (disk R) := by
    exact (isOpen_lt (show Continuous (fun z : ℝ × ℝ => ‖xy z.1 z.2‖) by
      unfold xy; fun_prop) continuous_const).measurableSet
  have h : pairing (U p) (U p) R = ∫ z in jouk p '' preDisk p R, ‖∇ (refC p) z‖^2 := by
    rw [← hu,pairing, setIntegral_congr_set (preDisk_image hp R),
      ← integral_indicator hm, ← integral_indicator measurableSet_ball]
    change (∫ p' : ℝ × ℝ, (disk R).indicator (dotGrad _ _) p') = _
    rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [preDisk_image hp R] with z hz
    simp only [Complex.measurableEquivRealProd_apply,indicator,disk,mem_ofPred_eq,
      to_plane,mem_ball,dist_zero_right]
    split_ifs with h
    · have hmem : z ∈ jouk p '' preDisk p R := by
        exact hz.mpr (show z ∈ ball (0 : ℂ) R by rwa [mem_ball,dist_zero_right])
      obtain ⟨w,hw,rfl⟩ := hmem
      exact pairing_grad (ref_diff hp hw.1)
    · rfl
  rw [h,integral_image_eq_integral_abs_det_fderiv_smul volume (preDisk_meas _ _)
    (f' := fun w => jac (dj p w)) (fun w hw => (jouk_deriv p hw.1).hasFDerivWithinAt)
    ((jouk_inj hp).mono (by intro w hw;exact hw.1))]
  exact setIntegral_congr_fun (preDisk_meas _ _) (fun w hw => jouk_energy hp hw.1)

end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {o w z : ℂ} {r p s x d : ℝ}

def ann (T : ℝ) : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ ≤ T}
lemma ann_meas (T : ℝ) : MeasurableSet (ann T) :=
  by
    change MeasurableSet ({w : ℂ | 1 < ‖w‖} ∩ {w : ℂ | ‖w‖ ≤ T})
    exact (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)

lemma ann_ker {T : ℝ} {w : ℂ} (hw : w ∈ ann T) :
    inner ℝ (annField 0 1 T w) (annField 0 1 T w) = (‖w‖^2)⁻¹ := by
  have hn := zero_lt_one.trans hw.1
  unfold annField
  rw [sub_zero,indicator_of_mem (show ‖w‖ ∈ Ioc 1 T from hw),real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

lemma ann_int {T : ℝ} (ht : 1 ≤ T) : IntegrableOn (fun w : ℂ => (‖w‖^2)⁻¹) (ann T) := by
  have h : ann T ⊆ closedBall (0:ℂ) T := by
    intro w hw;rw [mem_closedBall,dist_zero_right];exact hw.2
  refine ((field_integrable zero_lt_one ht 0 0 T).mono_set h).congr_fun ?_ (ann_meas T)
  exact fun _ hw => ann_ker hw

lemma ann_log {T : ℝ} (ht : 1 ≤ T) :
    (∫ w in ann T, (‖w‖^2)⁻¹) = 2*π*log T := by
  have hpair : ∀ᵐ w : ℂ, (ann T).indicator (fun z => (‖z‖^2)⁻¹) w =
      inner ℝ (∇ (qlog 1 T 0) w) (annField 0 1 T w) := by
    filter_upwards [grad_qlog zero_lt_one ht 0] with w hw
    rw [hw]
    by_cases h : w ∈ ann T
    · rw [indicator_of_mem h,ann_ker h]
    · have h' : ‖w‖ ∉ Ioc 1 T := h
      rw [indicator_of_notMem h]
      simp [annField,indicator_of_notMem h']
  have htop : circleAverage (qlog 1 T 0) 0 T = log T := by
    rw [← circleAverage_const (log T) 0 T]
    apply circleAverage_congr_sphere
    intro w hw
    rw [mem_sphere,dist_zero_right,abs_of_pos (zero_lt_one.trans_le ht)] at hw
    simp [qlog,clipped, hw,max_eq_right ht]
  have hbot : circleAverage (qlog 1 T 0) 0 1 = 0 := by
    rw [← circleAverage_const (0:ℝ) 0 1]
    apply circleAverage_congr_sphere
    intro w hw
    rw [mem_sphere,dist_zero_right,abs_one] at hw
    simp [qlog,clipped,hw,min_eq_left (log_nonneg ht)]
  rw [← integral_indicator (ann_meas _),integral_congr_ae hpair,
    radial_identity (lip_qlog zero_lt_one 0 T) 0 zero_lt_one ht,htop,hbot,sub_zero]

lemma outer_radius (hp : -2 < p) (hp' : p < 2) (hw : 1 < ‖w‖) :
    |‖jouk p w‖ - ratio p * ‖w‖| ≤ 3 := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have hb : ratio p ≤ 1 := by unfold ratio;linarith
  have hm : |midpoint p| ≤ 2 := by rw [abs_le];unfold midpoint;constructor <;> linarith
  have he := abs_norm_sub_norm_le (jouk p w) ((ratio p : ℂ)*w)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    show jouk p w - (ratio p : ℂ)*w = (midpoint p : ℂ) + (ratio p : ℂ)*w⁻¹ by
      unfold jouk;ring] at he
  refine he.trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos ha]
  linarith [mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hw.le) ha.le]

lemma comparison_ann (hp : -2 < p) (hp' : p < 2) {R : ℝ} (hR : 5 ≤ R) :
    2*π*log ((R-4)/ratio p) ≤ pairing (U p) (U p) R ∧
    pairing (U p) (U p) R ≤ 2*π*log ((R+4)/ratio p) := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  have hb : ratio p ≤ 1 := by unfold ratio;linarith
  have h₁ : 1 ≤ (R-4)/ratio p := (le_div_iff₀ ha).mpr (by linarith)
  have h₂ : 1 ≤ (R+4)/ratio p := (le_div_iff₀ ha).mpr (by linarith)
  have hsub : ann ((R-4)/ratio p) ⊆ preDisk p R := by
    intro w hw
    refine ⟨hw.1,?_⟩
    linarith [ (le_div_iff₀ ha).mp hw.2, (abs_le.mp (outer_radius hp hp' hw.1)).2]
  have hsup : preDisk p R ⊆ ann ((R+4)/ratio p) := by
    intro w hw
    refine ⟨hw.1,(le_div_iff₀ ha).mpr ?_⟩
    linarith [hw.2,(abs_le.mp (outer_radius hp hp' hw.1)).1]
  rw [ref_energy hp,← ann_log h₁,← ann_log h₂]
  exact ⟨setIntegral_mono_set ((ann_int h₂).mono_set hsup)
      (Eventually.of_forall (fun _ => by exact inv_nonneg.mpr (sq_nonneg _))) (Eventually.of_forall hsub),
    setIntegral_mono_set (ann_int h₂)
      (Eventually.of_forall (fun _ => by exact inv_nonneg.mpr (sq_nonneg _))) (Eventually.of_forall hsup)⟩

lemma log_reference (a c : ℝ) (ha : 0 < a) :
    Tendsto (fun R : ℝ => 2*π*log ((R+c)/a) - referenceEnergy a R) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => 1+c/R) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=c)).div_atTop tendsto_id).const_add (1:ℝ)
  have h := (ht.log one_ne_zero).const_mul (2*π)
  rw [log_one,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (-c)] with R hR hRc
  rw [show 1+c/R = (R+c)/R by rw [add_div,div_self hR.ne'],
    log_div (by linarith : R+c ≠ 0) hR.ne',log_div (by linarith : R+c ≠ 0) ha.ne',referenceEnergy]
  ring

theorem slit_limit (hp : -2 < p) (hp' : p < 2) :
    Tendsto (fun R => pairing (U p) (U p) R - referenceEnergy (ratio p) R) atTop (𝓝 0) := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (log_reference _ (-4) ha) (log_reference _ 4 ha)
  · filter_upwards [eventually_ge_atTop 5] with R hR
    exact sub_le_sub (comparison_ann hp hp' hR).1 le_rfl
  · filter_upwards [eventually_ge_atTop 5] with R hR
    exact sub_le_sub (comparison_ann hp hp' hR).2 le_rfl
end Split509
end


section
open Set Filter Topology MeasureTheory Real
namespace Split509

def stretch (E : Set ℝ) (a e : ℝ) :=
  ((fun t => t + e) ⁻¹' (E ∩ Iic (a+e))) ∪ ((fun t => t + -e) ⁻¹' (E ∩ Ici (a-e)))

lemma stretch_mem {E : Set ℝ} {a e t : ℝ} :
    t ∈ stretch E a e ↔ (t+e ∈ E ∧ t ≤ a) ∨ (t-e ∈ E ∧ a ≤ t) := by
  simp [stretch,sub_eq_add_neg]

lemma compact_shift {E : Set ℝ} (h : IsCompact E) (e : ℝ) :
    IsCompact ((fun t => t+e) ⁻¹' E) := by
  have he : (fun t => t+e) ⁻¹' E = (fun t => t-e) '' E := by
    ext x
    exact ⟨fun hx => ⟨x+e,hx,add_sub_cancel_right _ _⟩,by
      rintro ⟨y,hy,rfl⟩; simpa using hy⟩
  rw [he]; exact h.image (by fun_prop)

lemma stretch_compact {E : Set ℝ} (h : IsCompact E) (a e : ℝ) :
    IsCompact (stretch E a e) :=
  (compact_shift (h.inter_right isClosed_Iic) e).union
    (compact_shift (h.inter_right isClosed_Ici) (-e))

lemma stretch_size {E : Set ℝ} (h : IsCompact E) (a e : ℝ) :
    volume.real (stretch E a e) =
      volume.real (E ∩ Iic (a+e)) + volume.real (E ∩ Ici (a-e)) := by
  let L := (fun t => t + e) ⁻¹' (E ∩ Iic (a+e))
  let R := (fun t => t + -e) ⁻¹' (E ∩ Ici (a-e))
  have hl : IsCompact L := compact_shift (h.inter_right isClosed_Iic) e
  have hr : IsCompact R := compact_shift (h.inter_right isClosed_Ici) (-e)
  have hz : L ∩ R ⊆ {a} := by
    rintro x ⟨⟨_,hx⟩,⟨_,hy⟩⟩
    change x + e ≤ a+e at hx
    change a-e ≤ x + -e at hy
    exact le_antisymm (by linarith : x ≤ a) (by linarith)
  have h0 : volume.real (L ∩ R) = 0 := by
    simp [Measure.real,measure_mono_null hz (measure_singleton a)]
  have he := measureReal_union_add_inter (μ := volume) hr.measurableSet
    hl.measure_ne_top hr.measure_ne_top
  rw [h0,add_zero] at he
  refine he.trans ?_
  simp only [Measure.real,L,R,measure_preimage_add_right]

theorem stretch_length {E : Set ℝ} {a e : ℝ} (h : IsCompact E) (he : 0 ≤ e)
    (hi : Icc (a-e) (a+e) ⊆ E) :
    volume.real (stretch E a e) = volume.real E + 2*e ∧
    volume.real (stretch E a (-e)) = volume.real E - 2*e := by
  have hu : (E ∩ Iic (a+e)) ∪ (E ∩ Ici (a-e)) = E := by
    ext x
    simp only [mem_union,mem_inter_iff,mem_Iic,mem_Ici,← and_or_left]
    exact and_iff_left_of_imp (fun _ => by by_cases h' : x ≤ a+e <;> [left;right] <;> linarith)
  have ht : E ∩ Iic (a+e) ∩ (E ∩ Ici (a-e)) = Icc (a-e) (a+e) :=
    Set.ext fun x => ⟨fun hx => ⟨hx.2.2,hx.1.2⟩,fun hx => ⟨⟨hi hx,hx.2⟩,⟨hi hx,hx.1⟩⟩⟩
  have h₁ := measureReal_union_add_inter (μ := volume)
    (h.inter_right (isClosed_Ici (a := a-e))).measurableSet
    (h.inter_right (isClosed_Iic (a := a+e))).measure_ne_top (h.inter_right isClosed_Ici).measure_ne_top
  rw [hu,ht,volume_real_Icc_of_le (by linarith)] at h₁
  have h₂ (u : ℝ) : volume.real (E ∩ Iic u) + volume.real (E ∩ Ici u) = volume.real E := by
    simpa [stretch,Iic_union_Ici,← inter_union_distrib_left] using (stretch_size h u 0).symm
  rw [stretch_size h,stretch_size h,sub_neg_eq_add,← sub_eq_add_neg]
  constructor <;> linarith [h₂ (a+e),h₂ (a-e)]

lemma stretch_indicator {E : Set ℝ} {a e : ℝ} (t : ℝ) (f : ℝ → ℝ)
    (hi : Icc (a-e) (a+e) ⊆ E) (he : 0 ≤ e) :
    (stretch E a e).indicator f t + (stretch E a (-e)).indicator f t =
      ((fun u => u + e) ⁻¹' E).indicator f t + ((fun u => u + -e) ⁻¹' E).indicator f t := by
  classical
  have ha := hi (left_mem_Icc.mpr (by linarith : a-e ≤ a+e))
  have hb := hi (right_mem_Icc.mpr (by linarith : a-e ≤ a+e))
  rcases lt_trichotomy t a with h|rfl|h
  · simp [indicator,stretch_mem,h.le,not_le.mpr h,sub_eq_add_neg]
  · simp [indicator,stretch_mem,ha,hb,← sub_eq_add_neg]
  · simp [indicator,stretch_mem,h.le,not_le.mpr h,sub_eq_add_neg,add_comm]

lemma stretch_Icc {y e : ℝ} (h : |e| ≤ y) :
    stretch (Icc (-y) y) 0 e = Icc (-(y+e)) (y+e) := by
  rw [abs_le] at h
  ext t
  simp only [stretch_mem,mem_Icc]
  constructor
  · rintro (⟨⟨_,_⟩,_⟩|⟨⟨_,_⟩,_⟩) <;> constructor <;> linarith
  · rintro ⟨_,_⟩
    rcases le_total t 0 with ht|ht
    · left; exact ⟨⟨by linarith,by linarith⟩,ht⟩
    · right; exact ⟨⟨by linarith,by linarith⟩,ht⟩

end Split509
end


section
open Set Filter Topology MeasureTheory Real Polynomial
namespace Split509

def masked (g : ℝ → ℝ → ℝ) (x : ℝ) (E I : Set ℝ) (v t : ℝ) :=
  g x t - G x t + I.indicator (fun _ => G x t) v - E.indicator (fun _ => g x t) v
def signedLine (g : ℝ → ℝ → ℝ) (x : ℝ) (E I : Set ℝ) (t : ℝ) :=
  masked g x E I t t
def moved (g : ℝ → ℝ → ℝ) (x : ℝ) (E I : Set ℝ) (e t : ℝ) :=
  masked g x E I t (t+e)

variable {q : ℂ[X]} {r x y e a : ℝ} {E I : Set ℝ} {g : ℝ → ℝ → ℝ}

lemma signed_integral (hc : Continuous (g x)) (h : Integrable (fun t => g x t - G x t))
    (hE : IsCompact E) (hI : IsCompact I) :
    Integrable (signedLine g x E I) ∧ (∫ t, signedLine g x E I t) =
      W g x + (∫ t in I, G x t) - ∫ t in E, g x t := by
  have he := (hc.continuousOn.integrableOn_compact hE (μ := volume)).integrable_indicator
    hE.measurableSet
  have hi := ((G_cont x).continuousOn.integrableOn_compact hI (μ := volume)).integrable_indicator
    hI.measurableSet
  have eq : signedLine g x E I = fun t =>
      g x t - G x t + I.indicator (G x) t - E.indicator (g x) t := by
    funext t
    simp [signedLine,masked,indicator]
  rw [eq]
  refine ⟨(h.add hi).sub he,?_⟩
  erw [integral_sub (h.add hi) he,integral_add h hi,
    integral_indicator hI.measurableSet,integral_indicator hE.measurableSet,W]

lemma moved_integral (hc : Continuous (g x)) (h : Integrable (fun t => g x t - G x t))
    (hE : IsCompact E) (hI : IsCompact I) (e : ℝ) :
    Integrable (moved g x E I e) ∧ (∫ t, moved g x E I e t) =
      ∫ t, signedLine g x ((fun u => u + -e) ⁻¹' E) ((fun u => u + -e) ⁻¹' I) t := by
  let f := signedLine g x ((fun u => u + -e) ⁻¹' E) ((fun u => u + -e) ⁻¹' I)
  have he : moved g x E I e = fun t => f (t+e) := by
    funext t
    have hr (S : Set ℝ) : t+e ∈ (fun u => u + -e) ⁻¹' S ↔ t ∈ S := by
      rw [mem_preimage]; simp
    have hid (S : Set ℝ) (u : ℝ) : S.indicator (fun _ => u) t =
        ((fun v => v + -e) ⁻¹' S).indicator (fun _ => u) (t+e) := by
      by_cases ht : t ∈ S
      · rw [indicator_of_mem ht,indicator_of_mem ((hr S).mpr ht)]
      · rw [indicator_of_notMem ht,indicator_of_notMem (mt (hr S).mp ht)]
    unfold f moved signedLine masked
    rw [hid I,hid E]
  rw [he]
  exact ⟨(signed_integral hc h (compact_shift hE _) (compact_shift hI _)).1.comp_add_right e,
    integral_add_right_eq_self f e⟩

lemma stretch_sum (hc : Continuous (g x)) (h : Integrable (fun t => g x t - G x t))
    (hE : IsCompact E) (hi : Icc (a-e) (a+e) ⊆ E) (he : 0 ≤ e) (hey : e ≤ y) :
    (∫ t, moved g x E (Icc (-y) y) e t + moved g x E (Icc (-y) y) (-e) t) =
      (∫ t, signedLine g x (stretch E a e) (Icc (-(y+e)) (y+e)) t) +
      (∫ t, signedLine g x (stretch E a (-e)) (Icc (-(y-e)) (y-e)) t) := by
  let I := Icc (-y) y
  have hI : IsCompact I := isCompact_Icc
  have h₁ := moved_integral hc h hE hI e
  have h₂ := moved_integral hc h hE hI (-e)
  have h₃ (u : ℝ) := (signed_integral hc h (compact_shift hE u) (compact_shift hI u)).1
  have h₄ (u : ℝ) := (signed_integral hc h (stretch_compact hE a u) (stretch_compact hI 0 u)).1
  have hy : |e| ≤ y := by rwa [abs_of_nonneg he]
  rw [integral_add h₁.1 h₂.1,h₁.2,h₂.2,neg_neg,← integral_add (h₃ (-e)) (h₃ e),
    ← stretch_Icc hy, sub_eq_add_neg y e, ← stretch_Icc (show |-e| ≤ y by rwa [abs_neg]),
    ← integral_add (h₄ e) (h₄ (-e))]
  apply integral_congr_ae
  filter_upwards with t
  have hb : Icc (0-e) (0+e) ⊆ I := Icc_subset_Icc (by linarith) (by linarith)
  have hu := stretch_indicator t (fun _ => g x t) hi he
  have hv := stretch_indicator t (fun _ => G x t) hb he
  unfold signedLine masked
  unfold I at *
  linarith only [hu,hv]

theorem angle_bound (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (h : Integrable (fun t => profile q r x t - G x t))
    (hE : IsCompact E) (hlen : volume.real E = 2*y) (hi : Icc (a-e) (a+e) ⊆ E)
    (he : 0 ≤ e) (hey : e ≤ y) :
    (∫ t, moved (profile q r) x E (Icc (-y) y) e t +
      moved (profile q r) x E (Icc (-y) y) (-e) t) ≤
      Wstar (profile q r) x (y+e) + Wstar (profile q r) x (y-e) := by
  have hc := prof_cont hr q x
  have hl := stretch_length hE he hi
  rw [stretch_sum hc h hE hi he hey,
    (signed_integral hc h (stretch_compact hE a e) isCompact_Icc).2,
    (signed_integral hc h (stretch_compact hE a (-e)) isCompact_Icc).2]
  exact add_le_add (star_trial hn hr (stretch_compact hE a e) (by linarith [hl.1]) x)
    (star_trial hn hr (stretch_compact hE a (-e)) (by linarith [hl.2]) x)

end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

def sample (q : ℂ[X]) (x y : ℝ) := ‖q.eval (xy x y)‖
def baseProfile (q : ℂ[X]) (r R : ℝ) :=
  (q.natDegree : ℝ)⁻¹ * (log (max (r ^ q.natDegree) R) - log (r ^ q.natDegree))

lemma sample_cont (q : ℂ[X]) (x : ℝ) : Continuous (sample q x) :=
  (q.continuous.comp (xy_cont x)).norm

lemma sample_compact (hn : q.natDegree ≠ 0) (x H : ℝ) :
    IsCompact {t | sample q x t ≤ H} := by
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  have hc := (q.isProperMap_eval hd).isCompact_preimage (isCompact_closedBall (0 : ℂ) H)
  obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
  refine isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le (sample_cont q x) continuous_const,?_⟩
  apply (isCompact_Icc (a := -B) (b := B)).isBounded.subset
  intro t ht
  have he : ‖xy x t‖ ≤ B := hB _ (by rw [mem_preimage,mem_closedBall,dist_zero_right];exact ht)
  simpa [abs_le] using (Complex.abs_im_le_norm _).trans he

lemma sample_finite (hn : q.natDegree ≠ 0) (x H : ℝ) :
    {t | sample q x t = H}.Finite := by
  let f := pulled q (x:ℂ) Complex.I
  let g := f.map (starRingEnd ℂ)
  have hf : f.natDegree ≠ 0 := by rwa [show f.natDegree = q.natDegree from pulled_degree Complex.I_ne_zero]
  have hg : g.natDegree = f.natDegree := natDegree_map _
  have hfn : f ≠ 0 := by intro h;rw [h,natDegree_zero] at hf;exact hf rfl
  have hgn : g ≠ 0 := by intro h;rw [h,natDegree_zero] at hg;exact hf hg.symm
  have hne : f*g - C ((H:ℂ)^2) ≠ 0 := by
    intro h
    have hu := congrArg natDegree h
    rw [natDegree_sub_C,natDegree_mul hfn hgn,hg,natDegree_zero] at hu
    omega
  apply ((finite_setOfPred_isRoot hne).preimage Complex.ofReal_injective.injOn).subset
  intro t ht
  have he : g.eval (t:ℂ) = (starRingEnd ℂ) (f.eval (t:ℂ)) := by
    simpa [g] using (eval_map_apply (p:=f) (starRingEnd ℂ) (t:ℂ))
  have hs : f.eval (t:ℂ) = q.eval (xy x t) := by
    simp only [f,pulled,eval_comp,eval_add,eval_mul,eval_C,eval_X,xy];congr 1;ring
  change sample q x t = H at ht
  change (f*g - C ((H:ℂ)^2)).eval (t:ℂ) = 0
  rw [eval_sub,eval_mul,eval_C,he,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    hs,← show ‖q.eval (xy x t)‖ = H from ht,Complex.ofReal_pow,sub_self]

lemma sample_length (hn : q.natDegree ≠ 0) (x : ℝ) :
    Continuous (fun H => volume.real {t | sample q x t ≤ H}) := by
  let E := fun H => {t | sample q x t ≤ H}
  let f := fun H => (E H).indicator (fun _ => (1:ℝ))
  have hi (H : ℝ) : Integrable (f H) := (integrableOn_const
    (sample_compact hn x H).measure_ne_top).integrable_indicator (sample_compact hn x H).measurableSet
  have he : (fun H => volume.real {t | sample q x t ≤ H}) = (fun H => ∫ t, f H t) := by
    funext H
    unfold f E
    rw [integral_indicator (sample_compact hn x H).measurableSet,
      setIntegral_const,smul_eq_mul,mul_one]
  rw [he,continuous_iff_continuousAt]
  intro H
  refine continuousAt_of_dominated (Eventually.of_forall fun h => (hi h).aestronglyMeasurable) ?_
    (hi (H+1)) ?_
  · filter_upwards [gt_mem_nhds (lt_add_one H)] with h hh
    filter_upwards with t
    change h < H+1 at hh
    simp only [f,indicator,E,mem_ofPred_eq]
    split_ifs <;> norm_num
    all_goals linarith
  · have hm : ∀ᵐ t : ℝ, sample q x t ≠ H := by
      rw [ae_iff]
      simpa only [ne_eq,not_not] using (sample_finite hn x H).measure_zero volume
    filter_upwards [hm] with t ht
    rcases ht.lt_or_gt with h|h
    · refine (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with T hT
      exact indicator_of_mem (show t ∈ E T from (show sample q x t < T from hT).le) _
    · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with T hT
      exact indicator_of_notMem (show t ∉ E T from not_le.mpr hT) _

theorem sample_threshold (hn : q.natDegree ≠ 0) (hy : 0 ≤ y)
    {H : ℝ} (h : ∀ t ∈ Icc (-y) y, sample q x t ≤ H) :
    ∃ T ∈ Icc (-1) H, volume.real {t | sample q x t ≤ T} = 2*y := by
  have hn' : 0 ≤ H := (norm_nonneg _).trans (h 0 ⟨neg_nonpos.mpr hy,hy⟩)
  have he : {t | sample q x t ≤ -1} = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr (fun _ ht => (not_lt.mpr (norm_nonneg _))
      (lt_of_le_of_lt ht (show (-1:ℝ) < 0 by norm_num)))
  have hb : 2*y ∈ Icc (volume.real {t | sample q x t ≤ -1}) (volume.real {t | sample q x t ≤ H}) := by
    have hu := measureReal_mono (μ:=volume) (show Icc (-y) y ⊆ {t | sample q x t ≤ H} from fun _ ht => h _ ht)
      (sample_compact hn x H).measure_ne_top
    rw [volume_real_Icc_of_le (by linarith)] at hu
    rw [he,measureReal_empty]
    exact ⟨by linarith, by linarith⟩
  exact intermediate_value_Icc (show (-1:ℝ) ≤ H by linarith) (sample_length hn x).continuousOn hb

lemma threshold_interval (hn : q.natDegree ≠ 0) (hy : 0 < y)
    {T : ℝ} (he : volume.real {t | sample q x t ≤ T} = 2*y) :
    ∃ a : ℝ, ∃ d : ℝ, 0 < d ∧ Icc (a-d) (a+d) ⊆ {t | sample q x t ≤ T} := by
  have hc : ∃ t, sample q x t < T := by
    by_contra! h
    have hsub : {t | sample q x t ≤ T} ⊆ {t | sample q x t = T} :=
      fun t ht => le_antisymm ht (h t)
    have hz := (sample_finite hn x T).subset hsub |>.measure_zero volume
    rw [Measure.real,hz,ENNReal.toReal_zero] at he
    linarith
  obtain ⟨a,ha⟩ := hc
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp
    ((sample_cont q x).continuousAt.preimage_mem_nhds (gt_mem_nhds ha))
  refine ⟨a,d/2, by positivity, ?_⟩
  intro t ht
  have ht' : t ∈ ball a d := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  exact (show sample q x t < T from h ht').le
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

def payoff (g : Field2) (x y u : ℝ) :=
  2*y*u - ∫ t, max (u-g x t) 0

def starCost (g : Field2) (x y : ℝ) := W g x + ∫ t in Icc (-y) y, G x t

lemma profile_mono (q : ℂ[X]) (hr : 0 < r) : Monotone (baseProfile q r) := by
  intro u v huv
  unfold baseProfile
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (by positivity)
  exact log_le_log ((pow_pos hr q.natDegree).trans_le (le_max_left _ _)) (max_le_max le_rfl huv)

lemma profile_minint (hn : q.natDegree ≠ 0) (hr : 0 < r) (x u : ℝ) :
    Integrable (fun t => max (u - profile q r x t) 0) := by
  have hc : Continuous (fun t => max (u - profile q r x t) 0) :=
    (continuous_const.sub (prof_cont hr q x)).max continuous_const
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (compact_low hn hr x u) ?_)
  intro t ht
  change profile q r x t ≤ u
  by_contra! h
  exact ht (max_eq_right (sub_nonpos.mpr h.le))

lemma payoff_le (hn : q.natDegree ≠ 0) (hr : 0 < r) {E : Set ℝ}
    (hm : MeasurableSet E) (hb : IsBounded E) (hlen : volume.real E = 2*y) (x u : ℝ) :
    payoff (profile q r) x y u ≤ ∫ t in E, profile q r x t := by
  have hi := ((prof_cont hr q x).continuousOn.integrableOn_compact
    (μ:=volume) hb.isCompact_closure).mono_set subset_closure
  have hc : IntegrableOn (fun _ => u) E := integrableOn_const hb.measure_lt_top.ne
  have ht := profile_minint hn hr x u
  have h := (setIntegral_mono_on (hc.sub hi) ht.integrableOn hm
    (fun t _ => le_max_left (u-profile q r x t) 0)).trans
      (setIntegral_le_integral ht (Eventually.of_forall fun _ => le_max_right _ _))
  simp only [Pi.sub_apply] at h
  rw [integral_sub hc hi,setIntegral_const,hlen,smul_eq_mul] at h
  unfold payoff
  linarith

lemma payoff_eq (hn : q.natDegree ≠ 0) (hr : 0 < r) {T : ℝ}
    (he : volume.real {t | sample q x t ≤ T} = 2*y) :
    payoff (profile q r) x y (baseProfile q r T) =
      ∫ t in {t | sample q x t ≤ T}, profile q r x t := by
  let E := {t | sample q x t ≤ T}
  let u := baseProfile q r T
  have hc : IsCompact E := sample_compact hn x T
  have h : (∫ t, max (u-profile q r x t) 0) = ∫ t in E, u - profile q r x t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=E) ?_).symm.trans ?_
    · intro t ht
      exact max_eq_right (sub_nonpos.mpr
        (profile_mono q hr (le_of_not_ge (show ¬ sample q x t ≤ T from ht))))
    · exact setIntegral_congr_fun hc.measurableSet
        (fun _ ht => max_eq_left (sub_nonneg.mpr (profile_mono q hr ht)))
  unfold payoff
  have hi : IntegrableOn (fun _ => u) E volume := integrableOn_const hc.measure_ne_top
  have hi' : IntegrableOn (profile q r x) E volume := (prof_cont hr q x).continuousOn.integrableOn_compact hc
  change volume.real E = _ at he
  rw [h,integral_sub hi hi',setIntegral_const,he,smul_eq_mul]
  unfold u E
  ring

lemma star_by_threshold (hn : q.natDegree ≠ 0) (hr : 0 < r) {T : ℝ}
    (he : volume.real {t | sample q x t ≤ T} = 2*y) :
    Wstar (profile q r) x y =
      starCost (profile q r) x y - ∫ t in {t | sample q x t ≤ T}, profile q r x t := by
  refine le_antisymm (csSup_le ?_ ?_) (star_trial hn hr (sample_compact hn x T) he x)
  · exact ⟨_,_,(sample_compact hn x T).measurableSet,(sample_compact hn x T).isBounded,he,rfl⟩
  · rintro _ ⟨E,hm,hb,hl,rfl⟩
    exact sub_le_sub le_rfl ((payoff_eq hn hr he).symm.le.trans (payoff_le hn hr hm hb hl x _))

lemma star_optimal (hn : q.natDegree ≠ 0) (hr : 0 < r) (x : ℝ) (hy : 0 < y) :
    ∃ (E : Set ℝ) (a d : ℝ), IsCompact E ∧ volume.real E = 2*y ∧
      0 < d ∧ Icc (a-d) (a+d) ⊆ E ∧
      Wstar (profile q r) x y = starCost (profile q r) x y - ∫ t in E, profile q r x t := by
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-y) y).Nonempty from ⟨0,neg_nonpos.mpr hy.le,hy.le⟩)
    (sample_cont q x).continuousOn
  obtain ⟨T,_,he⟩ := sample_threshold (x:=x) hn hy.le (H:=sample q x t) (fun _ h => ht h)
  obtain ⟨a,d,hd,hi⟩ := threshold_interval hn hy he
  exact ⟨_,a,d,sample_compact hn x T,he,hd,hi,star_by_threshold hn hr he⟩
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

structure VerticalGrowth (g : Field2) : Prop where
  cont : Continuous (Function.uncurry g)
  nonneg : ∀ x t, 0 ≤ g x t
  large : ∀ H : ℝ, ∃ B : ℝ, ∀ x t, g x t ≤ H → |t| ≤ B

lemma G_growth : VerticalGrowth G where
  cont := by
    exact slit_continuous.comp (show Continuous (fun p : ℝ × ℝ => xy p.1 p.2) by unfold xy;fun_prop)
  nonneg := G_nonneg
  large := by
    intro H
    refine ⟨exp H + 1, ?_⟩
    intro x t ht
    have hu := (Complex.abs_im_le_norm _).trans (radial_slit (xy x t))
    rw [xy_im] at hu
    exact hu.trans (add_le_add_left (exp_le_exp.mpr ht) _)

lemma profile_growth (hn : q.natDegree ≠ 0) (hr : 0 < r) : VerticalGrowth (profile q r) where
  cont := (green_continuous q hr).comp
    (show Continuous (fun p : ℝ × ℝ => xy p.1 p.2) by unfold xy;fun_prop)
  nonneg := prof_nn hn hr
  large := by
    intro H
    have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
    have hc := (q.isProperMap_eval hd).isCompact_preimage
      (isCompact_closedBall (0 : ℂ) (exp (H*q.natDegree+log (r^q.natDegree))))
    obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
    refine ⟨B,?_⟩
    intro x t ht
    have hh : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [profile,green,inv_mul_eq_div,div_le_iff₀ hh,sub_le_iff_le_add] at ht
    have hz := (log_le_iff_le_exp
      ((pow_pos hr q.natDegree).trans_le (le_max_left _ _))).mp ht
    have h : ‖xy x t‖ ≤ B := hB _ (by
      rw [mem_preimage,mem_closedBall,dist_zero_right];exact (le_max_right _ _).trans hz)
    simpa using (Complex.abs_im_le_norm _).trans h

variable {g : Field2}

lemma payoff_cont (hg : VerticalGrowth g) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => payoff g p.1.1 p.1.2 p.2) := by
  let v := fun (p : (ℝ × ℝ) × ℝ) t => max (p.2 - g p.1.1 t) 0
  have hc : Continuous (fun p => ∫ t, v p t) := by
    rw [continuous_iff_continuousAt]
    intro p
    let H := |p.2| + 1
    have hp : p.2 < H := by unfold H;linarith [le_abs_self p.2]
    have hH : 0 < H := by unfold H;positivity
    obtain ⟨B,hB⟩ := hg.large H
    have hInt : IntegrableOn (fun _ => H) (Icc (-B) B) volume :=
      integrableOn_const (measure_Icc_lt_top.ne)
    apply continuousAt_of_dominated (bound_integrable := hInt.integrable_indicator measurableSet_Icc)
    · filter_upwards with p'
      have h : Continuous (v p') :=
        (continuous_const.sub (hg.cont.comp (continuous_const.prodMk continuous_id))).max continuous_const
      exact h.aestronglyMeasurable
    · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hp)] with p' hp'
      filter_upwards with t
      change p'.2 < H at hp'
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _ : 0 ≤ v p' t)]
      by_cases h : t ∈ Icc (-B) B
      · rw [indicator_of_mem h];exact max_le (by linarith [hg.nonneg p'.1.1 t]) hH.le
      rw [indicator_of_notMem h]
      have ht : H < g p'.1.1 t := lt_of_not_ge (fun hh => h (abs_le.mp (hB _ _ hh)))
      exact max_le (by linarith) le_rfl
    · filter_upwards with t
      have h : Continuous (fun p : (ℝ × ℝ) × ℝ => v p t) :=
        (continuous_snd.sub (hg.cont.comp ((continuous_fst.comp continuous_fst).prodMk
          continuous_const))).max continuous_const
      exact h.continuousAt
  exact (show Continuous (fun p : (ℝ × ℝ) × ℝ => 2*p.1.2*p.2) by fun_prop).sub hc

lemma integral_G_payoff (x : ℝ) (hy : 0 ≤ y) :
    (∫ t in Icc (-y) y, G x t) = payoff G x y (G x y) := by
  let I := Icc (-y) y
  have hc : IntegrableOn (fun _ => G x y) I volume := integrableOn_const measure_Icc_lt_top.ne
  have hi : IntegrableOn (G x) I volume := (G_cont x).continuousOn.integrableOn_compact isCompact_Icc
  have h : (∫ t, max (G x y - G x t) 0) = ∫ t in I, G x y - G x t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=I) ?_).symm.trans ?_
    · intro t ht
      have hh : y < |t| := lt_of_not_ge (fun he => ht (abs_le.mp he))
      exact max_eq_right (sub_nonpos.mpr (vertical_mono (by rw [abs_of_nonneg hy]; exact hh.le) x))
    · exact setIntegral_congr_fun measurableSet_Icc (fun t ht =>
        max_eq_left (sub_nonneg.mpr (vertical_mono (by rw [abs_of_nonneg hy];exact abs_le.mpr ht) x)))
  have he : volume.real I = 2*y := by
    unfold I
    rw [volume_real_Icc_of_le (by linarith)]
    ring
  rw [payoff,h,integral_sub hc hi,setIntegral_const,he,smul_eq_mul]
  unfold I
  ring

lemma star_envelope (hn : q.natDegree ≠ 0) (hr : 0 < r) (hy : 0 ≤ y)
    {H : ℝ} (h : ∀ t ∈ Icc (-y) y, sample q x t ≤ H) :
    Wstar (profile q r) x y =
      W (profile q r) x + payoff G x y (G x y) -
      sSup (payoff (profile q r) x y '' Icc 0 (baseProfile q r H)) := by
  obtain ⟨T,ht,he⟩ := sample_threshold hn hy h
  have h₀ : 0 ≤ baseProfile q r T :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (log_le_log (by positivity) (le_max_left _ _)))
  have h₁ := profile_mono q hr ht.2
  have hx : IsGreatest (payoff (profile q r) x y '' Icc 0 (baseProfile q r H))
      (payoff (profile q r) x y (baseProfile q r T)) := by
    refine ⟨⟨baseProfile q r T,⟨h₀,h₁⟩,rfl⟩,?_⟩
    rintro a ⟨u,_,rfl⟩
    rw [payoff_eq hn hr he]
    exact payoff_le hn hr (sample_compact hn x T).measurableSet (sample_compact hn x T).isBounded he x u
  rw [star_by_threshold hn hr he,starCost,hx.csSup_eq,payoff_eq hn hr he,integral_G_payoff _ hy]

lemma star_cont (hn : q.natDegree ≠ 0) (hr : 0 < r) (hw : Continuous (W (profile q r)))
    (a R : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => Wstar (profile q r) (a+z.1) z.2)
      (Icc (-R,0) (R,R)) := by
  let g := profile q r
  let f := fun z : ℝ × ℝ => (a+z.1,z.2)
  have hf : Continuous f := by unfold f;fun_prop
  obtain ⟨H,hH⟩ := (isCompact_Icc (a:=(-R,-R)) (b:=(R,R))).exists_bound_of_continuousOn
    (f:=fun z : ℝ × ℝ => q.eval (xy (a+z.1) z.2)) (q.continuous.comp (by unfold xy;fun_prop)).continuousOn
  have hg := payoff_cont (profile_growth hn hr)
  have hs : Continuous (fun z : ℝ × ℝ => sSup (payoff g z.1 z.2 '' Icc 0 (baseProfile q r H))) :=
    isCompact_Icc.continuous_sSup (f:=fun (z : ℝ × ℝ) u => payoff g z.1 z.2 u) hg
  have hG := (payoff_cont G_growth).comp (continuous_id.prodMk G_growth.cont)
  apply ContinuousOn.congr (((hw.comp (continuous_fst.comp hf)).add
    (hG.comp hf)).sub (hs.comp hf)).continuousOn
  intro z hz
  have hsub : Icc (-z.2) z.2 ⊆ Icc (-R) R :=
    Icc_subset_Icc (neg_le_neg hz.2.2) hz.2.2
  exact star_envelope hn hr hz.1.2 (H:=H) (fun t ht =>
    hH (z.1,t) ⟨⟨hz.1.1,(hsub ht).1⟩,hz.2.1,(hsub ht).2⟩)
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

def centroid (q : ℂ[X]) : ℂ := q.roots.sum / q.natDegree

structure Balanced (q : ℂ[X]) (r : ℝ) : Prop where
  degree : q.natDegree ≠ 0
  radius : 0 < r
  leading : ‖q.leadingCoeff‖ = r ^ q.natDegree
  vanishing : q.nextCoeff = 0

lemma pulled_balanced (hm : q.Monic) (hn : q.natDegree ≠ 0) {w : ℂ}
    (hw : w ≠ 0) : Balanced (pulled q (centroid q) w) ‖w‖ where
  degree := by rwa [pulled_degree hw]
  radius := norm_pos_iff.mpr hw
  leading := by
    have h : (C w * X + C (centroid q)).natDegree ≠ 0 := by
      simp [natDegree_add_C,natDegree_C_mul hw]
    rw [pulled_degree hw,pulled,leadingCoeff_comp h,
      leadingCoeff_add_of_degree_lt' (degree_C_lt_degree_C_mul_X hw),leadingCoeff_C_mul_X,
      hm.leadingCoeff,one_mul,norm_pow]
  vanishing := by
    rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff]
    suffices (pulled q (centroid q) w).roots.sum = 0 by rw [this,mul_zero]
    rw [pulled,roots_comp_C_mul_X_add_C _ _ _ (isUnit_iff_ne_zero.mpr hw),
      Multiset.sum_map_mul_left,Multiset.sum_map_sub,Multiset.map_id']
    have h : (q.roots.map (fun _ => centroid q)).sum = q.roots.sum := by
      change (q.roots.map (Function.const ℂ (centroid q))).sum = _
      rw [Multiset.map_const,Multiset.sum_replicate,← (IsAlgClosed.splits q).natDegree_eq_card_roots,
        nsmul_eq_mul,centroid,mul_div_cancel₀ _ (by exact_mod_cast hn : (q.natDegree : ℂ) ≠ 0)]
    rw [h,sub_self,mul_zero]

lemma Balanced.order (h : Balanced q r) : (q.eraseLead * X^2).degree ≤ (X^q.natDegree : ℂ[X]).degree := by
  have hd := natDegree_eraseLead_le_of_nextCoeff_eq_zero h.vanishing
  by_cases hn : 2 ≤ q.natDegree
  · rw [degree_X_pow]
    apply degree_le_of_natDegree_le
    exact natDegree_mul_le.trans (by rw [natDegree_X_pow];omega)
  have he : q.natDegree = 1 := by have := h.degree;omega
  have hf := h.vanishing
  simp [nextCoeff,he] at hf
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (show q.eraseLead.natDegree = 0 by omega)
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) hc
  simp [eraseLead_coeff,he,hf] at h0
  rw [← hc,h0]
  simp

lemma relative_log {a b C t : ℝ} (hb : 0 < b) (hC : 0 < C) (ht : 2*C ≤ t^2)
    (h : |a-b| *t^2 ≤ C*b) :
    |log a - log b| *t^2 ≤ 2*C := by
  have he : |a-b| ≤ b/2 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < t^2)
    nlinarith
  have ha : b/2 ≤ a := by linarith [(abs_le.mp he).1]
  have ha' : 0 < a := by linarith
  rcases le_total b a with hba|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hb hba))]
    refine (mul_le_mul_of_nonneg_right (log_tangent ha' hb) (sq_nonneg t)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hb]
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log ha' hab)),neg_sub]
    refine (mul_le_mul_of_nonneg_right (log_tangent hb ha') (sq_nonneg t)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ ha']
    rw [abs_of_nonpos (sub_nonpos.mpr hab),neg_sub] at h
    nlinarith

lemma Balanced.green_decay (h : Balanced q r) :
    ∃ B > 0, ∀ᶠ z : ℂ in cobounded ℂ, |green q r z - log ‖z‖| *‖z‖^2 ≤ B := by
  obtain ⟨C,hC,hb⟩ := (Polynomial.isBigO_cobounded_of_degree_le h.order).exists_pos
  have hd : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h.degree
  have hr := h.radius
  let D := C/(r^q.natDegree)
  have hD : 0 < D := by unfold D;positivity
  have ht := q.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h.degree))
    (tendsto_norm_cobounded_atTop (E := ℂ))
  refine ⟨(q.natDegree : ℝ)⁻¹*(2*D),by positivity,?_⟩
  filter_upwards [hb.bound,ht.eventually (eventually_ge_atTop (r^q.natDegree)),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2*D+1))] with z hz hv h0 hD0
  have hD' : 2*D ≤ ‖z‖^2 := by nlinarith
  have he : |‖q.eval z‖ - r^q.natDegree*‖z‖^q.natDegree| * ‖z‖^2 ≤
      D * (r^q.natDegree*‖z‖^q.natDegree) := by
    rw [← h.leading,← norm_pow,← norm_mul]
    refine (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (sq_nonneg _)).trans ?_
    have he := congrArg (eval z) (eraseLead_add_C_mul_X_pow q)
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at he
    rw [sub_eq_iff_eq_add.mpr he.symm]
    simp only [eval_mul,eval_pow,eval_X,norm_mul,norm_pow] at hz
    rw [norm_mul,h.leading,norm_pow,← mul_assoc,show D * r^q.natDegree = C from
      div_mul_cancel₀ _ (by positivity)]
    exact hz
  have hem := relative_log (by positivity) hD hD' he
  rw [log_mul (by positivity) (by positivity),log_pow ‖z‖] at hem
  rw [green,max_eq_right hv,
    show (q.natDegree : ℝ)⁻¹ * (log ‖q.eval z‖ - log (r^q.natDegree)) - log ‖z‖ =
      (q.natDegree : ℝ)⁻¹ * (log ‖q.eval z‖ - (log (r^q.natDegree) + (q.natDegree : ℝ)*log ‖z‖))
      by field_simp;ring,
    abs_mul,abs_of_pos (inv_pos.mpr hd),mul_assoc]
  exact mul_le_mul_of_nonneg_left hem (inv_pos.mpr hd).le

lemma slit_decay (z : ℂ) (hz : 3 ≤ ‖z‖) : |slitGreen z - log ‖z‖| * ‖z‖^2 ≤ 4 := by
  have hn : z ∉ slit := by
    intro hs
    have := radial_slit z
    rw [(slit_zero _).mpr hs,exp_zero] at this
    linarith
  obtain ⟨d,hd,hw⟩ := outside_branch hn
  let w := (z+d)/2
  have hw' : 1 < ‖w‖ := hw
  have hw0 := norm_pos_iff.mp (zero_lt_one.trans hw')
  have ht : w + w⁻¹ = z := by field_simp; unfold w; linear_combination hd/4
  have hv : z * w = w^2 + 1 := by rw [← ht,add_mul,inv_mul_cancel₀ hw0,sq]
  rw [slit_formula hw'.le hv,show (4:ℝ) = 2*2 by norm_num]
  apply relative_log (by linarith) (by norm_num) (by nlinarith)
  refine (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (sq_nonneg _)).trans ?_
  have hdw : ‖z‖ ≤ ‖w‖ + 1 := by
    rw [← ht]
    exact (norm_add_le _ _).trans (add_le_add_right
      (by rw [norm_inv];exact inv_le_one_of_one_le₀ hw'.le) _)
  rw [show w-z = -w⁻¹ by rw [←ht];ring,norm_neg,norm_inv,inv_mul_eq_div,
    div_le_iff₀ (by linarith : 0 < ‖w‖)]
  nlinarith

theorem Balanced.decay (h : Balanced q r) :
    ∃ B > 0, ∀ x t : ℝ, |profile q r x t - G x t| ≤ B/(1+x^2+t^2) := by
  obtain ⟨C,hC,hh⟩ := h.green_decay
  have hb : IsBounded {z : ℂ | ¬ |green q r z - log ‖z‖| * ‖z‖^2 ≤ C} := by
    rw [isBounded_def]
    exact hh.mono fun _ hz => not_not.mpr hz
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  let f := fun z => (green q r z - slitGreen z)*(1+‖z‖^2)
  have hc : Continuous f := ((green_continuous q h.radius).sub slit_continuous).mul
    (continuous_const.add (continuous_norm.pow 2))
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℂ) (max R 3)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max D (2*(C+4)),lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro x t
  let z := xy x t
  have he : ‖z‖^2 = x^2+t^2 := by simpa [z] using xy_dist x t 0
  rw [le_div_iff₀ (by positivity),add_assoc,← he]
  change |green q r z - slitGreen z| * (1+‖z‖^2) ≤ _
  rcases le_or_gt ‖z‖ (max R 3) with hz|hz
  · have hb := hD z (by rwa [mem_closedBall,dist_zero_right])
    unfold f at hb
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 1+‖z‖^2)] at hb
    exact hb.trans (le_max_left _ _)
  have hz1 := (le_max_left R 3).trans_lt hz
  have hz3 := (le_max_right R 3).trans_lt hz
  have h1 : |green q r z - log ‖z‖| * ‖z‖^2 ≤ C :=
    Classical.byContradiction fun hc => (not_le.mpr hz1) (hR z hc)
  have h2 := slit_decay z hz3.le
  have h3 := abs_sub_le (green q r z) (log ‖z‖) (slitGreen z)
  rw [abs_sub_comm (log ‖z‖)] at h3
  apply le_trans _ (le_max_right _ _)
  calc
    _ ≤ (|green q r z - log ‖z‖| + |slitGreen z - log ‖z‖|) * (2*‖z‖^2) :=
      mul_le_mul h3 (by nlinarith) (by positivity) (by positivity)
    _ ≤ _ := by linarith

end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

lemma Balanced.base (h : Balanced q r) :
    ∃ B > 0, ∀ x t : ℝ, ‖profile q r x t - G x t‖ ≤ B*(1+t^2)⁻¹ := by
  obtain ⟨B,hB,hh⟩ := h.decay
  refine ⟨B,hB,?_⟩
  intro x t
  rw [Real.norm_eq_abs,←div_eq_mul_inv]
  exact (hh x t).trans (div_le_div_of_nonneg_left hB.le (by positivity) (by nlinarith))

lemma Balanced.integrable (h : Balanced q r) (x : ℝ) :
    Integrable (fun t => profile q r x t - G x t) := by
  obtain ⟨B,_,hh⟩ := h.base
  exact (integrable_inv_one_add_sq.const_mul B).mono'
    ((prof_cont h.radius q x).sub (G_cont x)).aestronglyMeasurable (Eventually.of_forall (hh x))

lemma Balanced.W_cont (h : Balanced q r) : Continuous (W (profile q r)) := by
  obtain ⟨B,_,hh⟩ := h.base
  apply continuous_of_dominated
    (F:=fun x t => profile q r x t - G x t)
    (fun x => ((prof_cont h.radius q x).sub (G_cont x)).aestronglyMeasurable)
    (fun x => Eventually.of_forall (hh x)) (integrable_inv_one_add_sq.const_mul B)
  filter_upwards with t
  exact ((profile_growth h.degree h.radius).cont.sub G_growth.cont).comp
    (continuous_id.prodMk continuous_const)

def tailB (B L t : ℝ) := 2*B/(1+L+t^2)

lemma tail_dom {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) (t : ℝ) :
    ‖tailB B L t‖ ≤ 2*B*(1+t^2)⁻¹ := by
  rw [tailB,Real.norm_eq_abs,abs_of_pos (by positivity),←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

lemma tail_int {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) :
    Integrable (tailB B L) :=
  (integrable_inv_one_add_sq.const_mul (2*B)).mono'
    (show Continuous (tailB B L) by unfold tailB;fun_prop (disch:=intro x;positivity)).aestronglyMeasurable
    (Eventually.of_forall (tail_dom hB hL))

lemma tail_small {B ε : ℝ} (hB : 0 < B) (he : 0 < ε) :
    ∃ L > (1:ℝ), (∫ t, tailB B L t) < ε := by
  have hh : Tendsto (fun n : ℕ => ∫ t, tailB B n t) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F:=fun n => tailB B n)
      (f:=fun _ => 0) (fun t => 2*B*(1+t^2)⁻¹)
      (fun n => (tail_int hB (Nat.cast_nonneg n)).aestronglyMeasurable)
      (integrable_inv_one_add_sq.const_mul (2*B))
      (fun n => Eventually.of_forall (tail_dom hB (Nat.cast_nonneg n))) (by
        filter_upwards with t
        have h : Tendsto (fun n : ℕ => 1+(n:ℝ)+t^2) atTop atTop :=
          (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop h)
    simpa using this
  obtain ⟨n,h1,h2⟩ := ((hh.eventually (gt_mem_nhds he)).and (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1:ℝ)))).exists
  exact ⟨n,h2,h1⟩

lemma tail_major {B L x t : ℝ} (hB : 0 < B) (hL : 1 < L)
    (h : L ≤ |x| ∨ L ≤ |t|) :
    B/(1+x^2+t^2) ≤ tailB B L t := by
  have hh : L ≤ x^2+t^2 := by
    rcases h with hx|ht
    · nlinarith [sq_abs x,sq_nonneg t]
    · nlinarith [sq_abs t,sq_nonneg x]
  rw [tailB,div_le_div_iff₀ (by positivity) (by linarith [sq_nonneg t])]
  nlinarith [mul_le_mul_of_nonneg_right hh hB.le,mul_nonneg (sq_nonneg x) hB.le]

lemma Balanced.W_zero (h : Balanced q r) : Tendsto (W (profile q r)) (cobounded ℝ) (𝓝 0) := by
  obtain ⟨B,hB,hh⟩ := h.decay
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨L,hL,hS⟩ := tail_small hB he
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop L)] with x hx
  rw [Real.norm_eq_abs] at hx
  rw [dist_zero_right,W]
  refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono
    (h.integrable x).norm (tail_int hB (by linarith : 0 ≤ L)) ?_).trans_lt hS)
  intro t
  exact (hh x t).trans (tail_major hB hL (Or.inl hx))

def clippedDiff (g : Field2) (x u t : ℝ) := max (g x t) u - max (G x t) u

lemma Balanced.clipped_int (h : Balanced q r) (x u : ℝ) : Integrable (clippedDiff (profile q r) x u) :=
  (h.integrable x).norm.mono'
    ((((prof_cont h.radius q x).max continuous_const).sub
      ((G_cont x).max continuous_const))).aestronglyMeasurable
    (Eventually.of_forall fun _ => abs_max_sub_max_le_abs _ _ _)

lemma Balanced.clip_star (h : Balanced q r) (x : ℝ) (hy : 0 ≤ y) :
    Wstar (profile q r) x y ≤ ∫ t, clippedDiff (profile q r) x (G x y) t := by
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-y) y).Nonempty from ⟨0,neg_nonpos.mpr hy,hy⟩) (sample_cont q x).continuousOn
  obtain ⟨T,_,he⟩ := sample_threshold (x:=x) h.degree hy (H:=sample q x t) (fun _ h => ht h)
  let E := {t | sample q x t ≤ T}
  let u := G x y
  have hc : IsCompact E := sample_compact h.degree x T
  have hi : Integrable (fun t => max (u-G x t) 0) := by
    have hg : Continuous (fun t => max (u-G x t) 0) :=
      (continuous_const.sub (G_cont x)).max continuous_const
    refine hg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-y) (b:=y)) ?_)
    intro t ht
    by_contra ht'
    have hh : y < |t| := lt_of_not_ge (fun he => ht' (abs_le.mp he))
    exact ht (max_eq_right (sub_nonpos.mpr (vertical_mono (by rw [abs_of_nonneg hy];exact hh.le) x)))
  have ht := payoff_le h.degree h.radius hc.measurableSet hc.isBounded he x u
  have heq : clippedDiff (profile q r) x u = fun t =>
      profile q r x t - G x t + max (u-profile q r x t) 0 - max (u-G x t) 0 := by
    funext t
    unfold clippedDiff
    grind
  rw [star_by_threshold h.degree h.radius he,starCost,integral_G_payoff x hy,heq]
  erw [integral_sub ((h.integrable x).add (profile_minint h.degree h.radius x u)) hi,
    integral_add (h.integrable x) (profile_minint h.degree h.radius x u)]
  unfold payoff at *
  unfold W
  unfold u E at ht
  unfold u
  linarith

theorem Balanced.star_tail (h : Balanced q r) {p : ℝ} (hp : 0 < W (profile q r) p) (a L : ℝ) :
    ∃ R : ℝ, 0 < R ∧ L ≤ R ∧
    ∀ x y, -R ≤ x → x ≤ R → 0 ≤ y → y ≤ R →
      (x = -R ∨ x = R ∨ y = R) → Wstar (profile q r) (a+x) y ≤ W (profile q r) p / 2 := by
  obtain ⟨B,hB,hh⟩ := h.decay
  obtain ⟨N,hN,hS⟩ := tail_small hB (half_pos hp)
  obtain ⟨H,hH⟩ := (isCompact_Icc (a:=(-N,-N)) (b:=(N,N))).exists_bound_of_continuousOn
    (profile_growth h.degree h.radius).cont.continuousOn
  let R := max L (max (|a|+N+1) (exp H + 2))
  have hl : L ≤ R := le_max_left _ _
  have hr : |a|+N+1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have he : exp H + 2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR : 0 < R := by linarith [exp_pos H]
  refine ⟨R,hR,hl,?_⟩
  intro x y _ _ hy _ hd
  refine (h.clip_star (a+x) hy).trans ((integral_mono (h.clipped_int (a+x) (G (a+x) y))
    (tail_int hB (by linarith : 0 ≤ N)) ?_).trans hS.le)
  intro t
  by_cases ho : N ≤ |a+x| ∨ N ≤ |t|
  · exact (le_abs_self _).trans ((abs_max_sub_max_le_abs _ _ _).trans
      ((hh (a+x) t).trans (tail_major hB hN ho)))
  push Not at ho
  have heq : y = R := by
    rcases hd with hx|hx|hy'
    · linarith [(abs_lt.mp ho.1).1,le_abs_self a]
    · linarith [(abs_lt.mp ho.1).2,neg_le_abs a]
    · exact hy'
  subst y
  have hg : profile q r (a+x) t ≤ H := (le_abs_self _).trans (hH (a+x,t)
    ⟨⟨(abs_le.mp ho.1.le).1,(abs_le.mp ho.2.le).1⟩,(abs_le.mp ho.1.le).2,(abs_le.mp ho.2.le).2⟩)
  have hG : H ≤ G (a+x) R := by
    have hu := (Complex.abs_im_le_norm _).trans (radial_slit (xy (a+x) R))
    rw [xy_im,abs_of_pos hR] at hu
    apply exp_le_exp.mp
    unfold G
    linarith
  have hn : 0 < N := by linarith
  apply le_trans _ (show 0 ≤ tailB B N t by unfold tailB; positivity)
  rw [clippedDiff,max_eq_right (hg.trans hG)]
  exact sub_nonpos.mpr (le_max_right _ _)

end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {E I : Set ℝ} {a s v : ℝ} {g : Field2}

def angular (g : Field2) (x s v θ : ℝ) := g (x+s*cos θ) (v+s*sin θ)
def drift (g : Field2) (E I : Set ℝ) (x s v θ : ℝ) :=
  moved g (x+s*cos θ) E I (s*sin θ) v

lemma circle_xy (x v s θ : ℝ) :
    circleMap (xy x v) s θ = xy (x+s*cos θ) (v+s*sin θ) := by
  apply Complex.ext <;> simp [xy,circleMap,Complex.exp_mul_I]

lemma angular_cont (hg : VerticalGrowth g) (x s : ℝ) :
    Continuous (Function.uncurry (angular g x s)) :=
  hg.cont.comp (show Continuous (fun z : ℝ × ℝ => (x+s*cos z.2,z.1+s*sin z.2)) by fun_prop)

lemma angular_int (hg : VerticalGrowth g) (x s v : ℝ) :
    IntervalIntegrable (angular g x s v) volume (-π) π :=
  ((angular_cont hg x s).comp ((continuous_const (y:=v)).prodMk continuous_id)).intervalIntegrable _ _

lemma angular_avg (f : ℂ → ℝ) (x s v : ℝ) :
    (∫ θ in -π..π, angular (fun a b => f (xy a b)) x s v θ) =
      2*π*circleAverage f (xy x v) s := by
  rw [←ray_average,setIntegral_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le (by linarith [pi_pos])]
  simp_rw [circle_xy]
  rfl

lemma angular_single (hg : VerticalGrowth g) (x s v : ℝ) : Continuous (angular g x s v) :=
  (angular_cont hg x s).comp ((continuous_const (y:=v)).prodMk continuous_id)

lemma drift_cont (hg : VerticalGrowth g) (E I : Set ℝ) (x s v : ℝ) :
    Continuous (drift g E I x s v) := by
  have ha : Continuous (angular g x s v) :=
    angular_single hg x s v
  have hb : Continuous (angular G x s v) :=
    angular_single G_growth x s v
  unfold angular at ha hb
  change Continuous (fun θ => drift g E I x s v θ)
  by_cases hv : v ∈ E <;> by_cases hw : v ∈ I <;>
    simp [drift,moved,masked,hv,hw]
  · exact continuous_const
  · exact hb.neg
  · exact ha
  · exact ha.sub hb

lemma drift_pair (hg : VerticalGrowth g) (E I : Set ℝ) (x s v : ℝ) :
    (∫ θ in (0:ℝ)..π, drift g E I x s v θ + drift g E I x s v (-θ)) =
      ∫ θ in -π..π, drift g E I x s v θ := by
  have hc := drift_cont hg E I x s v
  erw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((hc.comp continuous_neg).intervalIntegrable _ _),intervalIntegral.integral_comp_neg,
    neg_zero,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

lemma drift_lower (h : Balanced q r) (hs : 0 < s) (hV : v ∉ I →
    circleAverage slitGreen (xy x v) s = G x v) (E : Set ℝ) :
    2*π*signedLine (profile q r) x E I v ≤ ∫ θ in (0:ℝ)..π,
      drift (profile q r) E I x s v θ + drift (profile q r) E I x s v (-θ) := by
  have hg := profile_growth h.degree h.radius
  have h1 : 2*π*profile q r x v ≤ ∫ θ in -π..π, angular (profile q r) x s v θ := by
    exact (mul_le_mul_of_nonneg_left (green_submean h.radius q (xy x v) hs)
      (by positivity : 0 ≤ 2*π)).trans_eq (angular_avg (green q r) x s v).symm
  have h2 (hv : v ∉ I) : (∫ θ in -π..π, angular G x s v θ) = 2*π*G x v :=
    (angular_avg slitGreen x s v).trans (congrArg (fun w => 2*π*w) (hV hv))
  rw [drift_pair hg]
  by_cases hv : v ∈ E <;> by_cases hw : v ∈ I <;> simp [signedLine,drift,moved,masked,hv,hw]
  all_goals
    try erw [intervalIntegral.integral_sub (angular_int hg x s v) (angular_int G_growth x s v)]
    try rw [intervalIntegral.integral_neg]
    try unfold angular at *
    try linarith [h2 hw]
    try linarith

def semis : Measure ℝ := volume.restrict (Ioc (0:ℝ) π)

lemma angular_local {f : ℝ → ℝ} (hf : Continuous f) (hg : VerticalGrowth g) (hE : IsCompact E) (x s : ℝ) :
    Integrable ((Prod.fst ⁻¹' E).indicator
      (fun z : ℝ × ℝ => angular g x s z.1 (f z.2))) (volume.prod semis) := by
  have hc : Continuous (fun z : ℝ × ℝ => angular g x s z.1 (f z.2)) :=
    (angular_cont hg x s).comp (continuous_fst.prodMk (hf.comp continuous_snd))
  have hi := hc.continuousOn.integrableOn_compact
    (μ:= (volume : Measure ℝ).prod volume) (hE.prod (isCompact_Icc (a:=0) (b:=π)))
  have hm : MeasurableSet ((Prod.fst:ℝ×ℝ→ℝ) ⁻¹' E) := hE.measurableSet.preimage measurable_fst
  apply IntegrableOn.integrable_indicator _ hm
  have ht : (volume : Measure ℝ).prod semis = (volume.prod volume).restrict (univ ×ˢ Ioc (0:ℝ) π) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]; rfl
  rw [ht,IntegrableOn, Measure.restrict_restrict hm]
  exact hi.mono_set (fun z hz => ⟨hz.1,hz.2.2.1.le,hz.2.2.2⟩)

lemma Balanced.drift_int (h : Balanced q r) {f : ℝ → ℝ} (hf : Continuous f) (hE : IsCompact E)
    (hI : IsCompact I) (x s : ℝ) :
    Integrable (fun z : ℝ × ℝ => drift (profile q r) E I x s z.1 (f z.2)) (volume.prod semis) := by
  have hg := profile_growth h.degree h.radius
  let A (g : Field2) (z : ℝ × ℝ) := angular g x s z.1 (f z.2)
  have heq : (fun z : ℝ × ℝ => drift (profile q r) E I x s z.1 (f z.2)) =
      A (profile q r) - A G + (Prod.fst ⁻¹' I).indicator (A G) -
        (Prod.fst ⁻¹' E).indicator (A (profile q r)) := by
    funext z
    have hid (S : Set ℝ) (P : ℝ×ℝ→ℝ) :
        S.indicator (fun _ => P z) z.1 = (Prod.fst ⁻¹' S).indicator P z := by
      by_cases ht : z.1 ∈ S
      · rw [indicator_of_mem ht,indicator_of_mem (show z ∈ Prod.fst ⁻¹' S from ht)]
      · rw [indicator_of_notMem ht,indicator_of_notMem (show z ∉ Prod.fst ⁻¹' S from ht)]
    simp only [Pi.sub_apply,Pi.add_apply,← hid]
    rfl
  rw [heq]
  refine Integrable.sub (Integrable.add ?_ (angular_local hf G_growth hI x s)) (angular_local hf hg hE x s)
  obtain ⟨B,hB,hh⟩ := h.base
  have : IsFiniteMeasure semis := ⟨by simp [semis]⟩
  let D := 2+2*s^2
  have hi := (integrable_inv_one_add_sq.const_mul (B*D)).comp_fst semis
  have hc (g : Field2) (ha : VerticalGrowth g) : Continuous (A g) :=
    (angular_cont ha x s).comp (continuous_fst.prodMk (hf.comp continuous_snd))
  apply hi.mono' ((hc _ hg).sub (hc _ G_growth)).aestronglyMeasurable
  filter_upwards with z
  refine (hh (x+s*cos (f z.2)) (z.1+s*sin (f z.2))).trans ?_
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB.le
  have ht : (s*sin (f z.2))^2 ≤ s^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sin_sq_add_cos_sq (f z.2),sq_nonneg (cos (f z.2))])
  unfold D
  nlinarith [sq_nonneg (z.1+2*(s*sin (f z.2))),mul_nonneg (sq_nonneg s)
    (sq_nonneg (z.1+s*sin (f z.2)))]

lemma star_pair_cont (h : Balanced q r) (hs : 0 < s) (hsy : s ≤ y) (a x : ℝ) :
    Continuous (pair (fun X y => Wstar (profile q r) (a+X) y) x y s) := by
  let R := |x|+y+s
  let H := fun z : ℝ × ℝ => Wstar (profile q r) (a+z.1) z.2
  have hc : ContinuousOn H (Icc (-R,0) (R,R)) := star_cont h.degree h.radius h.W_cont a R
  have hu (u : ℝ → ℝ) (hu : Continuous u) (hb : ∀ t, |u t| ≤ s) :
      Continuous (fun t => H (x+s*cos t,y+u t)) := by
    refine hc.comp_continuous (f:=fun t => (x+s*cos t,y+u t)) (by fun_prop) ?_
    intro t
    have hh := abs_le.mp (hb t)
    have h1 := mul_le_mul_of_nonneg_left (cos_le_one t) hs.le
    have h2 := mul_le_mul_of_nonneg_left (neg_one_le_cos t) hs.le
    unfold R
    exact ⟨⟨by linarith [neg_le_abs x],by linarith⟩,by linarith [le_abs_self x],by linarith [abs_nonneg x]⟩
  have hb (t : ℝ) : |s*sin t| ≤ s := by
    rw [abs_mul,abs_of_pos hs];exact mul_le_of_le_one_right hs.le (abs_sin_le_one _)
  have he := (hu (fun t => s*sin t) (by fun_prop) hb).add
    (hu (fun t => -(s*sin t)) (by fun_prop) (by simpa using hb))
  unfold pair
  simp only [sub_eq_add_neg]
  exact he

set_option maxHeartbeats 600000 in
theorem Balanced.star_mean (h : Balanced q r) (a : ℝ) :
    Submean (fun X y => Wstar (profile q r) (a+X) y) := by
  intro x y hy δ hδ
  obtain ⟨E,z,d,hE,hlen,hd,hI,ho⟩ := star_optimal h.degree h.radius (a+x) hy
  obtain ⟨s,hs,hb⟩ := exists_between (lt_min hδ (lt_min hd hy))
  obtain ⟨hsδ,hsd,hsy⟩ := show s < δ ∧ s < d ∧ s < y by simpa [lt_min_iff] using hb
  have hc := (star_pair_cont h hs hsy.le a x).intervalIntegrable (μ := volume) 0 π
  refine ⟨s,hs,hsδ,hc,?_⟩
  have ht := signed_integral (prof_cont h.radius q (a+x)) (h.integrable (a+x)) hE
    (isCompact_Icc (a:=-y) (b:=y))
  let D := drift (profile q r) E (Icc (-y) y) (a+x) s
  refine paired_submean (fun X y => Wstar (profile q r) (a+X) y) x y s (signedLine (profile q r) (a+x) E (Icc (-y) y)) (fun v θ => D v θ + D v (-θ)) ht.1
    (ho.trans ht.2.symm) ?_ ?_ ?_ hc
  · exact (h.drift_int continuous_id hE isCompact_Icc (a+x) s).add
      (h.drift_int continuous_neg hE isCompact_Icc (a+x) s)
  · intro v
    refine drift_lower (I:=Icc (-y) y) (x:=a+x) (v:=v) h hs ?_ E
    intro hv
    exact slit_mean (by
      rw [xy_im,abs_of_pos hs]; exact hsy.trans (lt_of_not_ge (fun ht => hv (abs_le.mp ht))))
  · intro θ hθ
    have he := mul_nonneg hs.le (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)
    have hu := mul_le_of_le_one_right hs.le (sin_le_one θ)
    simp only [D,drift,cos_neg,sin_neg,mul_neg,pair,←add_assoc]
    exact angle_bound (a:=z) h.degree h.radius (h.integrable _) hE hlen
      (Subset.trans (Icc_subset_Icc (by linarith) (by linarith)) hI) he (hu.trans hsy.le)
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509

def H (g : Field2) (p x s : ℝ) : ℝ := (∫ y, hinge g G x y s) - deficit g p x
def dx (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (1,0)
def ds (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (0,1)

namespace Weak
variable {f g : ℂ → ℝ} {K : ℝ≥0} {z : ℂ}

def ed (e : ℂ) (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z e

end Weak
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509

namespace Weak
variable {f g : ℂ → ℝ} {K : ℝ≥0} {z : ℂ}

lemma ed_product (e : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ed e (f * g) z = f z * ed e g z + g z * ed e f z := by
  simp only [ed,fderiv_mul hf hg,add_apply,smul_apply,smul_eq_mul]

end Weak
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509

namespace Weak
abbrev Test := ℝ × ℝ → ℝ

structure OffH (h : ℂ → ℝ) : Prop where
  cont : Continuous h
  harmonic : ∀ z, h z ≠ 0 → HarmonicAt h z

lemma green_off {q : ℂ[X]} {r : ℝ} (hr : 0 < r) : OffH (green q r) :=
  ⟨green_continuous q hr,fun _ hn => green_harmonic hr (fun h => hn (green_zero h))⟩

lemma slit_off : OffH slitGreen :=
  ⟨slit_continuous,fun _ hn => slit_harmonic (fun h => hn ((slit_zero _).mpr h))⟩

def atGraph (h : ℂ → ℝ) (B : Test) (z : ℂ) : ℝ := B (z.re,h z)

variable {B : Test} {h : ℂ → ℝ} {z : ℂ} {χ : ℝ → ℝ}

lemma ed_graph_diff (e : ℂ) (hB : DifferentiableAt ℝ B (z.re,h z))
    (hh : DifferentiableAt ℝ h z) :
    ed e (atGraph h B) z = dx B (z.re,h z) * e.re + ds B (z.re,h z) * ed e h z := by
  have h' := Complex.reCLM.hasFDerivAt.prodMk hh.hasFDerivAt
  have h'' : HasFDerivAt (atGraph h B)
      ((fderiv ℝ B (z.re,h z)).comp (Complex.reCLM.prod (fderiv ℝ h z))) z :=
    hB.hasFDerivAt.comp z h'
  rw [ed,h''.fderiv]
  change fderiv ℝ B (z.re,h z) (e.re,ed e h z) = _
  rw [show (e.re,ed e h z) = e.re • ((1,0) : ℝ × ℝ) + ed e h z • ((0,1) : ℝ × ℝ)
    by ext <;> simp,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  unfold dx ds; ring

end Weak
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509

namespace Weak
variable {B P A : Test} {h : ℂ → ℝ} {χ : ℝ → ℝ}

lemma norm_ed (h : ℂ → ℝ) (z : ℂ) :
    ‖∇ h z‖ ^ 2 = ed 1 h z ^ 2 + ed Complex.I h z ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply,ed,ed,← inner_gradient_left,← inner_gradient_left]
  simp [-inner_gradient_left,pow_two]

end Weak
end Split509
end


section
open Set Real Filter Topology
namespace Split509
variable {p x s : ℝ}

lemma b_continuous : Continuous b := by
  exact slit_continuous.comp (show Continuous (fun x => xy x 0) by simp; fun_prop)

lemma upper_abscissa (hb : b x ≤ s) : |x| ≤ 2 * cosh s := by
  have hc : cosh (b x) ≤ cosh s := cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (show 0 ≤ b x from G_nonneg x 0)]
    exact hb.trans (le_abs_self _))
  rw [b,G,slitGreen,cosh_arcosh (major_ge _),major_formula,xy_zero,← Complex.ofReal_sub,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hc
  rw [abs_le]
  constructor
  · linarith [neg_le_abs (x - -2),neg_le_abs (x-2)]
  · linarith [le_abs_self (x - -2),le_abs_self (x-2)]

def htSq (x s : ℝ) := (4 * cosh s ^ 2 - x^2) * (tanh s)^2
def focus (x s : ℝ) := 2 * cosh s + x / cosh s
def distP (p x s : ℝ) := √((x-p)^2 + htSq x s)
def axisP (p x s : ℝ) := (focus x s + distP p x s) / (p+2)

lemma height_sq (hb : b x ≤ s) : height x s ^ 2 = htSq x s := by
  have hc := upper_abscissa hb
  have h : x ^ 2 ≤ 4 * cosh s ^ 2 := by
    nlinarith [sq_abs x,abs_nonneg x,cosh_pos s]
  exact sq_sqrt (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))

lemma htSq_smooth (x s : ℝ) : ContDiffAt ℝ ⊤ (Function.uncurry htSq) (x,s) := by
  have hc := (cosh_pos s).ne'
  unfold Function.uncurry htSq
  simp only [tanh_eq_sinh_div_cosh]
  fun_prop (disch := assumption)

lemma focus_smooth (x s : ℝ) : ContDiffAt ℝ ⊤ (Function.uncurry focus) (x,s) := by
  have hc := (cosh_pos s).ne'
  unfold Function.uncurry focus
  fun_prop (disch := assumption)

lemma focus_sq (x s : ℝ) : (x - -2)^2 + htSq x s = focus x s ^ 2 := by
  have hc := cosh_pos s
  rw [htSq,focus,tanh_eq_sinh_div_cosh,div_pow,sinh_sq]
  field_simp
  ring

lemma bound_focus (hb : b x ≤ s) : -2 ≤ x / cosh s ∧ x / cosh s ≤ 2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp (upper_abscissa hb)
  exact ⟨(le_div_iff₀ (cosh_pos _)).mpr (by linarith), (div_le_iff₀ (cosh_pos _)).mpr hr⟩

lemma focus_norm (hb : b x ≤ s) :
    ‖xy x (height x s) - ((-2:ℝ):ℂ)‖ = focus x s := by
  have hf : 0 ≤ focus x s := by
    unfold focus; linarith [one_le_cosh s,(bound_focus hb).1]
  rw [← sq_eq_sq₀ (norm_nonneg _) hf,xy_dist,height_sq hb,focus_sq]

lemma distP_norm (hb : b x ≤ s) (p : ℝ) :
    ‖xy x (height x s) - (p:ℂ)‖ = distP p x s := by
  rw [distP,← height_sq hb,← xy_dist,Real.sqrt_sq (norm_nonneg _)]

lemma focus_other (hb : b x ≤ s) :
    ‖xy x (height x s) - ((2:ℝ):ℂ)‖ = focus (-x) s := by
  have hf : 0 ≤ focus (-x) s := by
    rw [focus,neg_div]; linarith [one_le_cosh s,(bound_focus hb).2]
  rw [← sq_eq_sq₀ (norm_nonneg _) hf,xy_dist,height_sq hb,← focus_sq]
  simp only [htSq, neg_sq]
  ring

lemma G_height (hb : b x ≤ s) : G x (height x s) = s := by
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  rw [G,slitGreen,major_formula,focus_norm hb,focus_other hb,
    show (focus x s + focus (-x) s) / 4 = cosh s by unfold focus; ring,arcosh_cosh hs]

lemma F_axis (hb : b x ≤ s) (p : ℝ) : F p x s = arcosh (axisP p x s) := by
  rw [F,if_pos hb,U,focus_norm hb,distP_norm hb,axisP]

lemma distP_pos (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : x ≠ p ∨ s ≠ 0) : 0 < distP p x s := by
  rw [← distP_norm hb,norm_pos_iff]
  intro hz
  have hx : x = p := by simpa using congrArg Complex.re (sub_eq_zero.mp hz)
  have he : height x s = 0 := by simpa using congrArg Complex.im (sub_eq_zero.mp hz)
  apply (h.resolve_left (not_not.mpr hx))
  rw [← G_height hb,he,hx]
  exact (slit_zero _).mpr (by simp [slit,abs_le,hp.le,hp'.le])

lemma distP_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : x ≠ p ∨ s ≠ 0) :
    ContDiffAt ℝ ⊤ (Function.uncurry (distP p)) (x,s) := by
  have hpos := distP_pos hp hp' hb h
  rw [distP,Real.sqrt_pos] at hpos
  refine ContDiffAt.sqrt (f := fun z : ℝ × ℝ => (z.1-p)^2 + htSq z.1 z.2)
    (ContDiffAt.add (by fun_prop) (htSq_smooth x s)) hpos.ne'

lemma axisP_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : x ≠ p ∨ s ≠ 0) :
    ContDiffAt ℝ ⊤ (Function.uncurry (axisP p)) (x,s) :=
  ((focus_smooth x s).add (distP_smooth hp hp' hb h)).div_const _

lemma axisP_large (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : p < x ∨ s ≠ 0) : 1 < axisP p x s := by
  have ha : 0 < p+2 := by linarith
  rw [axisP,lt_div_iff₀ ha,one_mul]
  have hx : p-x ≤ distP p x s := by
    rw [← distP_norm hb]
    have ht := Complex.abs_re_le_norm (xy x (height x s) - (p:ℂ))
    simp only [Complex.sub_re,xy_re,Complex.ofReal_re,abs_le] at ht
    linarith
  rcases h with hx'|hs
  · have hf : x+2 ≤ focus x s := by
      rw [← focus_norm hb]
      have ht := Complex.abs_re_le_norm (xy x (height x s) - ((-2:ℝ):ℂ))
      simp only [Complex.sub_re,xy_re,Complex.ofReal_re,abs_le] at ht
      linarith
    linarith [show 0 ≤ distP p x s from sqrt_nonneg _]
  have he : 1 < cosh s := one_lt_cosh.mpr hs
  rcases lt_or_ge (x / cosh s) 2 with hx'|hx'
  · have hf : x + 2 < focus x s := by
      have h := mul_pos (sub_pos.mpr he) (sub_pos.mpr hx')
      have hc := cosh_pos s
      unfold focus
      rw [sub_mul,mul_sub,mul_div_cancel₀ _ hc.ne'] at h
      linarith
    linarith
  · have hx'' := (le_div_iff₀ (cosh_pos _)).mp hx'
    have hpos : 2 < x := by linarith
    have hnn : 0 ≤ distP p x s := sqrt_nonneg _
    unfold focus; linarith

def axisCoef (p x s : ℝ) :=
  (2 - x / cosh s + (cosh s + 1) * (4 - (x / cosh s) ^ 2) / (distP p x s + (p-x))) / (p+2)

lemma axisCoef_pos (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    0 < axisCoef p x s := by
  obtain ⟨hl,hr⟩ := bound_focus hb
  have hd : 0 < distP p x s + (p-x) :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sub_pos.mpr hx)
  have he : x / cosh s < 2 := (div_lt_iff₀ (cosh_pos _)).mpr (by linarith [one_le_cosh s])
  have hc : 0 ≤ 4 - (x / cosh s) ^ 2 := by nlinarith
  unfold axisCoef
  exact div_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr he)
    (div_nonneg (mul_nonneg (by linarith [cosh_pos s]) hc) hd.le)) (by linarith)

lemma axisCoef_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    ContDiffAt ℝ ⊤ (Function.uncurry (axisCoef p)) (x,s) := by
  have hd : 0 < distP p x s + (p-x) :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sub_pos.mpr hx)
  have hc := (cosh_pos s).ne'
  have hu : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => distP p z.1 z.2) (x,s) :=
    distP_smooth hp hp' hb (.inl hx.ne)
  unfold Function.uncurry axisCoef
  fun_prop (disch := first | exact hc | exact hd.ne')

lemma htSq_factor (x s : ℝ) :
    htSq x s = (cosh s-1)*((cosh s+1)*(4-(x / cosh s)^2)) := by
  have hc := cosh_pos s
  rw [htSq,tanh_eq_sinh_div_cosh,div_pow,sinh_sq]
  field_simp
  ring

lemma axis_factor (hp : -2 < p) (hb : b x ≤ s) (hx : x < p) :
    axisP p x s - 1 = (cosh s - 1) * axisCoef p x s := by
  have ha : 0 < p+2 := by linarith
  have hd : 0 < distP p x s + (p-x) :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (sub_pos.mpr hx)
  have hsq : (distP p x s) ^ 2 = (x-p)^2 + htSq x s := by
    rw [← distP_norm hb,xy_dist,height_sq hb]
  have h₁ : distP p x s - (p-x) =
      (cosh s-1) * ((cosh s+1)*(4-(x / cosh s)^2)) / (distP p x s + (p-x)) := by
    rw [eq_div_iff hd.ne',← htSq_factor]
    nlinarith
  have h₂ : focus x s - (x+2) = (cosh s-1) * (2-x / cosh s) := by
    have hc := cosh_pos s
    rw [focus]; field_simp; ring
  unfold axisP axisCoef
  rw [← mul_div_assoc, mul_add,← h₂,← mul_div_assoc,← h₁]
  field_simp
  ring

def axisBranch (p x s : ℝ) :=
  log (axisP p x s + sinh (s/2) * √(2 * axisCoef p x s * (axisP p x s + 1)))

lemma axis_square (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    √(axisP p x s ^ 2 - 1) =
      sinh (s/2) * √(2 * axisCoef p x s * (axisP p x s + 1)) := by
  have ht := axisCoef_pos hp hp' hb hx
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  have hn := sinh_nonneg_iff.mpr (show 0 ≤ s/2 by positivity)
  have he : 1 ≤ axisP p x s :=
    sub_nonneg.mp ((axis_factor hp hb hx).symm ▸
      mul_nonneg (sub_nonneg.mpr (one_le_cosh s)) ht.le)
  have htrig : cosh s - 1 = 2*sinh (s/2)^2 := by
    have hu := cosh_two_mul (s/2)
    rw [show 2*(s/2) = s by ring,cosh_sq] at hu
    linarith
  have hq := axis_factor hp hb hx
  rw [htrig] at hq
  rw [← sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg hn (sqrt_nonneg _)),
    sq_sqrt (by nlinarith),mul_pow,sq_sqrt (by positivity)]
  linear_combination (axisP p x s + 1) * hq

lemma F_axisBranch (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    F p x s = axisBranch p x s := by
  rw [F_axis hb,arcosh,axis_square hp hp' hb hx,axisBranch]

lemma axisBranch_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hx : x < p) :
    ContDiffAt ℝ ⊤ (Function.uncurry (axisBranch p)) (x,s) := by
  have hq : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => axisP p z.1 z.2) (x,s) :=
    axisP_smooth hp hp' hb (.inl hx.ne)
  have ha : ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => axisCoef p z.1 z.2) (x,s) :=
    axisCoef_smooth hp hp' hb hx
  have ht := axisCoef_pos hp hp' hb hx
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  have hn := sinh_nonneg_iff.mpr (show 0 ≤ s/2 by positivity)
  have he : 1 ≤ axisP p x s := by
    rw [← sub_nonneg,axis_factor hp hb hx]
    exact mul_nonneg (sub_nonneg.mpr (one_le_cosh s)) ht.le
  unfold Function.uncurry axisBranch
  apply ContDiffAt.log
  · refine hq.add (ContDiffAt.mul (by fun_prop) (ContDiffAt.sqrt ?_ ?_))
    · exact (contDiffAt_const.mul ha).mul (hq.add contDiffAt_const)
    · dsimp; positivity
  · dsimp; positivity

theorem F_upper_extension (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s)
    (h : x ≠ p ∨ s ≠ 0) :
    ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ ⊤ f (x,s) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (x,s), b z.1 ≤ z.2 → F p z.1 z.2 = f z := by
  rcases lt_or_ge x p with hx|hx
  · refine ⟨_,axisBranch_smooth hp hp' hb hx,?_⟩
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hx)] with z hz h'
    exact F_axisBranch hp hp' h' hz
  have hq := axisP_smooth hp hp' hb h
  have hi := axisP_large hp hp' hb (h.imp_left (fun hn => lt_of_le_of_ne hx hn.symm))
  exact ⟨_, (contDiffAt_arcosh (n := ⊤) (x := Function.uncurry (axisP p) (x,s))
    hi).fun_comp _ hq, Eventually.of_forall fun _ h' => F_axis h' _⟩

end Split509
end


section
open Set Real Filter Topology MeasureTheory
open scoped ContDiff
namespace Split509
namespace Chart
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : E × ℝ → V} {K : Set ℝ} {x : E}

def part (f : E × ℝ → V) (z : E × ℝ) : E →L[ℝ] V :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [FiniteDimensional ℝ E] [CompleteSpace V] in
lemma part_derivative {u : E} {t : ℝ} (hd : DifferentiableAt ℝ f (u,t)) :
    HasFDerivAt (fun v => f (v,t)) (part f (u,t)) u :=
  hd.hasFDerivAt.comp (f := fun v => (v,t)) u ((hasFDerivAt_id u).prodMk (hasFDerivAt_const _ _))

omit [CompleteSpace V] in
lemma tube_C1 (hK : IsCompact K) (h : ∀ t ∈ K, ContDiffAt ℝ 1 f (x,t)) :
    ∃ B : Set E, B ∈ 𝓝 x ∧ IsCompact B ∧ ∀ u ∈ B, ∀ t ∈ K, ContDiffAt ℝ 1 f (u,t) := by
  let S := {z | ContDiffAt ℝ 1 f z}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hz =>
    (show ContDiffAt ℝ 1 f _ from hz).eventually (by simp)
  have hc : {x} ×ˢ K ⊆ S := by
    rintro ⟨u,t⟩ ⟨(rfl : u = x),ht⟩
    exact h t ht
  obtain ⟨U,T,hU,_,hx,ht,hsub⟩ := generalized_tube_lemma isCompact_singleton hK ho hc
  obtain ⟨B,hB,hx',hbu⟩ := exists_compact_subset hU (hx (mem_singleton x))
  exact ⟨B,mem_interior_iff_mem_nhds.mp hx',hB,fun _ hu _ hu' => hsub ⟨hbu hu,ht hu'⟩⟩

omit [FiniteDimensional ℝ E] [CompleteSpace V] in
lemma part_smooth {z : E × ℝ} {n : ℕ∞ω} (h : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (part f) z :=
  (h.fderiv_right le_rfl).clm_comp contDiffAt_const

omit [CompleteSpace V] in
lemma smooth_tube_derivative (hK : IsCompact K) (h : ∀ t ∈ K, ContDiffAt ℝ 1 f (x,t)) :
    HasFDerivAt (fun u => ∫ t in K, f (u,t)) (∫ t in K, part f (x,t)) x := by
  obtain ⟨B,hB,hc,hv⟩ := tube_C1 hK h
  have hf (u : E) (hu : u ∈ B) : ContinuousOn (fun t => f (u,t)) K := by
    intro t ht
    exact ((hv u hu t ht).continuousAt.comp
      (f := fun t => (u,t)) (by fun_prop)).continuousWithinAt
  have hh (u : E) (hu : u ∈ B) (t : ℝ) (ht : t ∈ K) : ContinuousAt (part f) (u,t) :=
    (part_smooth (n := 0) (by simpa using hv u hu t ht)).continuousAt
  have hd : ContinuousOn (fun t => part f (x,t)) K := by
    intro t ht
    exact ((hh _ (mem_of_mem_nhds hB) t ht).comp
      (f := fun t => (x,t)) (by fun_prop)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hc.prod hK).exists_bound_of_continuousOn (f := part f)
    (fun z hz => (hh _ hz.1 _ hz.2).continuousWithinAt)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun u t => f (u,t))
    (F' := fun u t => part f (u,t)) (bound := fun _ => C) hB ?_
    ((hf x (mem_of_mem_nhds hB)).integrableOn_compact hK) (hd.aestronglyMeasurable hK.measurableSet)
    ?_ (integrableOn_const hK.measure_ne_top) ?_
  · filter_upwards [hB] with u hu
    exact (hf u hu).aestronglyMeasurable hK.measurableSet
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht u hu
    exact hC _ ⟨hu,ht⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht u hu
    exact part_derivative ((hv u hu t ht).differentiableAt one_ne_zero)

theorem integral_smooth (hK : IsCompact K) (h : ∀ t ∈ K, ContDiffAt ℝ ∞ f (x,t)) :
    ContDiffAt ℝ ∞ (fun u => ∫ t in K, f (u,t)) x := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing V with
  | zero =>
    obtain ⟨B,hB,_,hv⟩ := tube_C1 hK (f := f) (x := x)
      (fun t ht => (h t ht).of_le (by simp))
    rw [Nat.cast_zero,contDiffAt_zero]
    refine ⟨B,hB,fun u hu => ?_⟩
    exact (smooth_tube_derivative hK (hv u hu)).continuousAt.continuousWithinAt
  | succ n ih =>
    obtain ⟨B,hB,_,hv⟩ := tube_C1 hK (f := f) (x := x)
      (fun t ht => (h t ht).of_le (by simp))
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun u => ∫ t in K, part f (u,t),⟨B,hB, fun u hu => smooth_tube_derivative hK (hv u hu)⟩,
      ih (f := part f) ?_⟩
    exact fun t ht => part_smooth (by simpa using h t ht)

end Chart
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

def dev (q : ℂ[X]) (r x s v : ℝ) :=
  ((∫ θ in -π..π, angular (profile q r) x s v θ) - 2*π*profile q r x v) -
  ((∫ θ in -π..π, angular G x s v θ) - 2*π*G x v)

lemma Balanced.dev_cont (h : Balanced q r) (x s : ℝ) : Continuous (dev q r x s) :=
  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (angular_cont (profile_growth h.degree h.radius) x s) (-π) π).sub
      (continuous_const.mul (prof_cont h.radius q x))).sub
  ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (angular_cont G_growth x s) (-π) π).sub (continuous_const.mul (G_cont x)))

lemma dev_eq (h : Balanced q r) (x s v : ℝ) :
    dev q r x s v = (∫ θ in (0:ℝ)..π, drift (profile q r) ∅ ∅ x s v θ +
      drift (profile q r) ∅ ∅ x s v (-θ)) - 2*π*(profile q r x v - G x v) := by
  have hg := profile_growth h.degree h.radius
  rw [drift_pair hg,dev]
  have he : drift (profile q r) ∅ ∅ x s v = fun θ =>
      angular (profile q r) x s v θ - angular G x s v θ := by
    funext θ
    simp [drift,moved,masked,angular]
  rw [he, intervalIntegral.integral_sub (angular_int hg x s v) (angular_int G_growth x s v)]
  ring

def projectedAvg (f : ℝ → ℝ) (x s : ℝ) := ∫ θ in (0:ℝ)..π, f (x+s*cos θ)

theorem Balanced.dev_int (h : Balanced q r) (x s : ℝ) :
    Integrable (dev q r x s) ∧ (∫ v, dev q r x s v) =
      2*projectedAvg (W (profile q r)) x s - 2*π*W (profile q r) x := by
  have : IsFiniteMeasure semis := ⟨by simp [semis]⟩
  let g := profile q r
  let D := drift g ∅ ∅ x s
  let A (v θ : ℝ) := D v θ + D v (-θ)
  have hi : Integrable (Function.uncurry A) (volume.prod semis) :=
    (h.drift_int continuous_id isCompact_empty isCompact_empty x s).add
      (h.drift_int continuous_neg isCompact_empty isCompact_empty x s)
  have he (θ : ℝ) : (∫ v, D v θ) = W g (x+s*cos θ) := by
    have hh := moved_integral (prof_cont h.radius q (x+s*cos θ))
      (h.integrable (x+s*cos θ)) isCompact_empty isCompact_empty (s*sin θ)
    apply hh.2.trans
    have hu := (signed_integral (prof_cont h.radius q (x+s*cos θ))
      (h.integrable (x+s*cos θ)) isCompact_empty isCompact_empty).2
    simpa [g] using hu
  have hA (θ : ℝ) : (∫ v, A v θ) = 2*W g (x+s*cos θ) := by
    have hd (θ : ℝ) : Integrable (fun v => D v θ) := (moved_integral
      (prof_cont h.radius q (x+s*cos θ)) (h.integrable (x+s*cos θ))
      isCompact_empty isCompact_empty _).1
    unfold A
    rw [integral_add (hd θ) (hd (-θ)),he,he,cos_neg,two_mul]
  have heq : dev q r x s = fun v => (∫ θ, A v θ ∂semis) - 2*π*(g x v - G x v) := by
    funext v
    rw [dev_eq h,intervalIntegral.integral_of_le pi_pos.le]
    rfl
  rw [heq]
  have hI : Integrable (fun v => ∫ θ, A v θ ∂semis) := hi.integral_prod_left
  refine ⟨hI.sub ((h.integrable x).const_mul (2*π)),?_⟩
  erw [integral_sub hI ((h.integrable x).const_mul (2*π)),integral_const_mul,
    integral_integral_swap hi]
  simp_rw [hA,integral_const_mul,projectedAvg,intervalIntegral.integral_of_le pi_pos.le]
  rfl

lemma outer_mean (h : s+2 < x) (hs : 0 < s) (v : ℝ) :
    circleAverage slitGreen (xy x v) s = G x v := by
  apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
  intro u hu
  apply slit_harmonic
  intro hm
  have ht := Complex.abs_re_le_norm (xy x v-u)
  rw [Complex.sub_re,xy_re] at ht
  rw [mem_closedBall,dist_comm,dist_eq_norm,abs_of_pos hs] at hu
  linarith [le_abs_self (x-u.re),le_abs_self u.re,hm.2]

lemma Balanced.dev_nn (h : Balanced q r) (hs : 0 < s)
    (ht : circleAverage slitGreen (xy x v) s = G x v) :
    0 ≤ dev q r x s v := by
  rw [dev_eq h]
  apply sub_nonneg.mpr
  simpa only [signedLine,masked,indicator_empty,Pi.zero_apply,add_zero,sub_zero]
    using drift_lower (I:=∅) h hs (fun _ => ht) ∅

lemma Balanced.outer_subavg (h : Balanced q r) (hs : 0 < s) (ht : s+2 < x) :
    π*W (profile q r) x ≤ projectedAvg (W (profile q r)) x s := by
  have he : 0 ≤ ∫ v, dev q r x s v := integral_nonneg (fun v => h.dev_nn hs (outer_mean ht hs v))
  linarith [(h.dev_int x s).2]

theorem Balanced.boundary_strict (h : Balanced q r) (hs : 0 < s) (ht : s+2 < x)
    (hz : xy x v ∈ body q r) (hu : xy (x+s) v ∉ body q r) :
    π*W (profile q r) x < projectedAvg (W (profile q r)) x s := by
  have hc : 0 < ∫ θ in -π..π, angular (profile q r) x s v θ := by
    refine intervalIntegral.integral_pos (by linarith [pi_pos])
      (angular_single (profile_growth h.degree h.radius) x s v).continuousOn
      (fun _ _ => prof_nn h.degree h.radius _ _) ⟨0,⟨by linarith [pi_pos],pi_pos.le⟩,?_⟩
    simpa [angular,profile] using green_pos h.degree h.radius hu
  have hd : 0 < dev q r x s v := by
    have hg : (∫ θ in -π..π, angular G x s v θ) = 2*π*G x v :=
      (angular_avg slitGreen x s v).trans (congrArg (fun w => 2*π*w) (outer_mean ht hs v))
    rw [dev,hg,show profile q r x v = 0 from green_zero hz]
    linarith
  have he := integral_pos_of_integrable_nonneg_nonzero (h.dev_cont x s) (h.dev_int x s).1
    (fun v => h.dev_nn hs (outer_mean ht hs v)) hd.ne'
  linarith [(h.dev_int x s).2]

end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

lemma projected_quad (hw : Continuous w) (x s c d f : ℝ)
    (ht : ∀ t : ℝ, |t| ≤ 1 → w (x+s*t) ≤ c + d*t + f*t^2) :
    projectedAvg w x s ≤ π*c + π*f/2 := by
  let v (θ : ℝ) := c + d*cos θ + f*(cos θ)^2
  have h : (∫ θ in (0:ℝ)..π, v θ) = π*c + π*f/2 := by
    unfold v
    rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_cos,integral_cos_sq]
    · simp [smul_eq_mul];ring
    all_goals apply Continuous.intervalIntegrable;fun_prop
  rw [← h]
  apply intervalIntegral.integral_mono_on pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold v;fun_prop) _ _)
  exact fun θ _ => ht _ (abs_cos_le_one θ)

lemma Balanced.outer_chord (h : Balanced q r) (ha : 2 ≤ a)
    (hx : x ∈ Icc a u) {c : ℝ}
    (h1 : W (profile q r) a ≤ c + d*a) (h2 : W (profile q r) u ≤ c+d*u) :
    W (profile q r) x ≤ c + d*x := by
  let w := W (profile q r)
  have hc : Continuous w := h.W_cont
  by_contra! h'
  change c+d*x < w x at h'
  change w a ≤ _ at h1
  change w u ≤ _ at h2
  have hx1 : a < x := lt_of_le_of_ne hx.1 (by rintro rfl;linarith)
  have hx2 : x < u := lt_of_le_of_ne hx.2 (by rintro rfl;linarith)
  obtain ⟨e,he,he'⟩ := exists_between (div_pos (sub_pos.mpr h')
    (mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hx2)))
  rw [lt_div_iff₀ (by nlinarith : 0 < (x-a)*(u-x))] at he'
  let H (z : ℝ) := w z - (c+d*z) - e*((z-a)*(u-z))
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩
    (show Continuous H by unfold H;fun_prop).continuousOn
  have hh : 0 < H z := (show 0 < H x by unfold H;linarith).trans_le (hz' hx)
  have hz1 : a < z := lt_of_le_of_ne hz.1 (by rintro rfl; unfold H at hh; nlinarith)
  have hz2 : z < u := lt_of_le_of_ne hz.2 (by rintro rfl; unfold H at hh; nlinarith)
  obtain ⟨s,hs,hb⟩ := exists_between (lt_min (sub_pos.mpr hz1) (sub_pos.mpr hz2))
  have hs1 := (lt_min_iff.mp hb).1
  have hs2 := (lt_min_iff.mp hb).2
  have hu := projected_quad hc z s (w z) ((d+e*(a+u-2*z))*s) (-e*s^2) (by
    intro t ht
    have hh := abs_le.mp ht
    have hv : z+s*t ∈ Icc a u :=
      ⟨by nlinarith [hh.1],by nlinarith [hh.2]⟩
    have he := hz' hv
    change H (z+s*t) ≤ H z at he
    unfold H at he
    linarith)
  have hl : π*w z ≤ projectedAvg w z s := h.outer_subavg hs (by linarith)
  linarith [mul_pos (mul_pos pi_pos he) (sq_pos_of_pos hs)]

lemma Balanced.outer_nonneg (h : Balanced q r) (hx : 2 ≤ x) : 0 ≤ W (profile q r) x := by
  let w := W (profile q r)
  have hh : Tendsto w atTop (𝓝 0) := h.W_zero.mono_left IsOrderBornology.atTop_le_cobounded
  by_contra! hx'
  change w x < 0 at hx'
  obtain ⟨z,hz,hz'⟩ := ((hh.eventually (lt_mem_nhds (show w x/2 < 0 by linarith))).and
    (eventually_gt_atTop x)).exists
  obtain ⟨u,hu,hu'⟩ := ((hh.eventually (gt_mem_nhds (show 0 < -w x/2 by linarith))).and
    (eventually_gt_atTop (4*z-3*x))).exists
  let d := (-w x)/(2*(z-x))
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  have he : d*(2*(z-x)) = -w x := div_mul_cancel₀ _ (by linarith)
  have hc : w z ≤ (w x-d*x) + d*z :=
    h.outer_chord (u:=u) (d:=d) (c:=w x-d*x) hx ⟨hz'.le,by linarith⟩ (by change w x ≤ _;linarith)
      (by change w u ≤ _; nlinarith [mul_lt_mul_of_pos_left hu' hd])
  linarith

theorem Balanced.W_positive (h : Balanced q r) {z : ℂ} (hz : z ∈ body q r) (hx : 2 < z.re) :
    ∃ x, 0 < W (profile q r) x := by
  obtain ⟨u,hu,hmax⟩ := (body_compact h.degree r).exists_isMaxOn ⟨z,hz⟩ Complex.continuous_re.continuousOn
  have hU : 2 < u.re := hx.trans_le (hmax hz)
  obtain ⟨s,hs,hs'⟩ := exists_between (sub_pos.mpr hU)
  have ht := h.boundary_strict (v:=u.im) hs (by linarith : s+2 < u.re)
    (by simpa [xy] using hu) (by
      intro hh
      have hh' : (xy (u.re+s) u.im).re ≤ u.re := hmax hh
      rw [xy_re] at hh'
      linarith)
  by_contra! h'
  have hl := projected_quad h.W_cont u.re s 0 0 0 (fun t _ => by simpa using h' (u.re+s*t))
  linarith [mul_nonneg pi_pos.le (h.outer_nonneg hU.le)]

end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}

lemma Balanced.dev_bound (h : Balanced q r) (hs : 0 < s) {ε : ℝ}
    (ht : ∀ v θ : ℝ, |v| ≤ s → G (x+s*cos θ) (v+s*sin θ) ≤ ε) :
    π*W (profile q r) x - 2*π*s*ε ≤ projectedAvg (W (profile q r)) x s := by
  let c := -(2*π*ε)
  have he : (∫ v, (Icc (-s) s).indicator (fun _ => c) v) ≤ ∫ v, dev q r x s v := by
    have hc : IntegrableOn (fun _ => c) (Icc (-s) s) := integrableOn_const measure_Icc_lt_top.ne
    refine integral_mono (hc.integrable_indicator measurableSet_Icc) (h.dev_int x s).1 ?_
    intro v
    by_cases hv : v ∈ Icc (-s) s
    · rw [indicator_of_mem hv]
      have h1 : 2*π*profile q r x v ≤ ∫ θ in -π..π, angular (profile q r) x s v θ :=
        (mul_le_mul_of_nonneg_left (green_submean h.radius q (xy x v) hs)
          (by positivity : 0 ≤ 2*π)).trans_eq (angular_avg (green q r) x s v).symm
      have h2 : (∫ θ in -π..π, angular G x s v θ) ≤ ∫ _ in -π..π, ε :=
        intervalIntegral.integral_mono_on (by linarith [pi_pos]) (angular_int G_growth x s v)
          intervalIntegrable_const (fun θ _ => ht v θ (abs_le.mpr hv))
      rw [intervalIntegral.integral_const,smul_eq_mul] at h2
      unfold c dev
      linarith [mul_nonneg pi_pos.le (G_nonneg x v)]
    · rw [indicator_of_notMem hv]
      apply h.dev_nn hs
      exact slit_mean (by
        rw [abs_of_pos hs,xy_im];exact lt_of_not_ge (fun hh => hv (abs_le.mp hh)))
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
    volume_real_Icc_of_le (by linarith),(h.dev_int x s).2] at he
  unfold c at he
  linarith

lemma Balanced.exclude_right (h : Balanced q r) (hm : ∀ x, W (profile q r) x ≤ W (profile q r) p)
    (hp : 0 < W (profile q r) p) : p < 2 := by
  let w := W (profile q r)
  by_contra! h'
  have ht : Tendsto w atTop (𝓝 0) := h.W_zero.mono_left IsOrderBornology.atTop_le_cobounded
  obtain ⟨u,hu,hu'⟩ := ((ht.eventually (gt_mem_nhds hp)).and (eventually_gt_atTop p)).exists
  let c := (w p - w u)/(u-p)
  have hc : 0 < c := div_pos (sub_pos.mpr hu) (by linarith)
  have he : c*(u-p) = w p - w u := div_mul_cancel₀ _ (by linarith)
  obtain ⟨δ,hδ,hb⟩ : ∃ δ > 0, ∀ s, 0 < s → s < δ →
      π*w p - 2*π*s*(c/16) ≤ projectedAvg w p s := by
    rcases h'.eq_or_lt with he|hl
    · subst p
      have h0 : slitGreen 2 = 0 := (slit_zero _).mpr (by norm_num [slit])
      obtain ⟨b,hb,hb'⟩ := Metric.continuousAt_iff.mp
        (slit_continuous.continuousAt (x:=(2:ℂ))) (c/16) (by positivity)
      refine ⟨b/2,by positivity,?_⟩
      intro s hs hs'
      apply h.dev_bound hs
      intro v θ hv
      have hd : dist (circleMap (xy 2 v) s θ) 2 < b := by
        have h1 : dist (circleMap (xy 2 v) s θ) (xy 2 v) = s :=
          (circleMap_mem_sphere _ hs.le θ)
        have h2 : dist (xy 2 v) 2 = |v| := by
          rw [dist_eq_norm,xy,show (↑(2:ℝ) : ℂ) = 2 by norm_num,add_comm,add_sub_cancel_right,
            norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
        exact (dist_triangle _ (xy 2 v) _).trans_lt (by linarith)
      have := hb' hd
      rw [circle_xy,h0,dist_zero_right,Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this.le
    · refine ⟨p-2,by linarith,?_⟩
      intro s hs hδ
      exact (sub_le_self _ (by positivity)).trans (h.outer_subavg hs (by linarith))
  obtain ⟨s,hs,hb'⟩ := exists_between (lt_min hδ (sub_pos.mpr hu'))
  have hs' := (lt_min_iff.mp hb').2
  have hh := projected_quad h.W_cont p s (w p) (-c*s/2) (-c*s/2) (by
    intro t ht
    have ht' := abs_le.mp ht
    change w (p+s*t) ≤ _
    rcases le_total t 0 with hx|hx
    · have h1 : w (p+s*t) ≤ w p := hm _
      have h2 : t+t^2 ≤ 0 := by nlinarith [ht'.1]
      linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hc hs).le h2]
    · have h1 : p+s*t ∈ Icc p u := ⟨by nlinarith,by nlinarith [ht'.2]⟩
      have h2 : w (p+s*t) ≤ (w p+c*p) + (-c)*(p+s*t) :=
        h.outer_chord h' h1 (by change w p ≤ _;linarith) (by change w u ≤ _;linarith)
      have h3 : t^2 ≤ t := by nlinarith [ht'.2]
      linarith [mul_le_mul_of_nonneg_left h3 (mul_pos hc hs).le])
  change projectedAvg w p s ≤ _ at hh
  linarith [hb s hs (lt_min_iff.mp hb').1,mul_pos (mul_pos pi_pos hc) hs]

lemma Balanced.star (h : Balanced q r) (hp : 0 < W (profile q r) p)
    (hm : ∀ x, W (profile q r) x ≤ W (profile q r) p) : StarInput (profile q r) p where
  positive := hp
  maximum := hm
  integrable := h.integrable
  mean := h.star_mean
  cont := star_cont h.degree h.radius h.W_cont
  tail := h.star_tail hp

theorem Balanced.star_exists (h : Balanced q r) {z : ℂ} (hz : z ∈ body q r) (hx : 2 < z.re) :
    ∃ p < 2, StarInput (profile q r) p := by
  obtain ⟨x,hx⟩ := h.W_positive hz hx
  let w := W (profile q r)
  have hc : IsCompact {t | w x ≤ w t} := by
    refine isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le continuous_const h.W_cont,?_⟩
    rw [isBounded_def]
    exact (h.W_zero.eventually (gt_mem_nhds hx)).mono (fun t ht => not_le.mpr ht)
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn ⟨x,(le_refl (w x))⟩ h.W_cont.continuousOn
  have hh (t : ℝ) : w t ≤ w p := by
    rcases le_total (w x) (w t) with h|h
    · exact hm (show t ∈ {t | w x ≤ w t} from h)
    · exact h.trans hp
  exact ⟨p,h.exclude_right hh (hx.trans_le hp),h.star (hx.trans_le hp) hh⟩

lemma pulled_reflect (q : ℂ[X]) (o w : ℂ) (r x : ℝ) :
    W (profile (pulled q o (-w)) r) x = W (profile (pulled q o w) r) (-x) := by
  have he (v : ℝ) : xy (-x) (-v) = -xy x v := by
    apply Complex.ext <;> simp
  unfold W
  conv_rhs => rw [←integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with v
  have hg : G (-x) (-v) = G x v := by
    rw [G,G,he,slitGreen,slitGreen,major,major,
      show -xy x v+2 = -(xy x v-2) by ring, show -xy x v-2 = -(xy x v+2) by ring,
      norm_neg,norm_neg,add_comm]
  rw [hg,profile,profile,green,green,he]
  by_cases hw : w = 0
  · simp [hw,pulled]
  · rw [pulled_degree hw,pulled_degree (neg_ne_zero.mpr hw)]
    simp [pulled,eval_comp]

theorem normalized_split (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r) :
    (∃ o, body q r ⊆ closedBall o (2*r)) ∨
    ∃ (o w : ℂ) (p : ℝ), ‖w‖ = r ∧ -2 < p ∧ p < 2 ∧
      Balanced (pulled q o w) r ∧ Balanced (pulled q o (-w)) r ∧
      StarInput (profile (pulled q o w) r) p ∧ StarInput (profile (pulled q o (-w)) r) (-p) := by
  let o := centroid q
  by_cases hc : body q r ⊆ closedBall o (2*r)
  · exact Or.inl ⟨o,hc⟩
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hc
  rw [mem_closedBall,dist_eq_norm,not_le] at hz'
  have hu : 0 < ‖z-o‖ := by linarith
  let w : ℂ := (z-o)/↑‖z-o‖*r
  have hw : ‖w‖ = r := by
    unfold w
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,
      div_self hu.ne',one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hw' : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hr : 0 < ‖w‖)
  have h1 : Balanced (pulled q o w) r := hw ▸ pulled_balanced hm hn hw'
  have h2 : Balanced (pulled q o (-w)) r := by
    have := pulled_balanced hm hn (neg_ne_zero.mpr hw')
    rwa [norm_neg,hw] at this
  have hρ : 2 < ((z-o)/w).re := by
    have he : (z-o)/w = ↑(‖z-o‖/r : ℝ) := by
      have h := norm_pos_iff.mp hu
      have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have ht : (↑‖z-o‖ : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      unfold w
      push_cast
      field_simp
    rw [he,Complex.ofReal_re,lt_div_iff₀ hr]
    exact hz'
  obtain ⟨p,hp,hs⟩ := h1.star_exists ((pulled_body hw').mpr hz) hρ
  have hn' : 0 < W (profile (pulled q o (-w)) r) (-p) := by
    rw [pulled_reflect,neg_neg];exact hs.positive
  have hh (t : ℝ) : W (profile (pulled q o (-w)) r) t ≤ W (profile (pulled q o (-w)) r) (-p) := by
    rw [pulled_reflect,pulled_reflect,neg_neg];exact hs.maximum _
  exact Or.inr ⟨o,w,p,hw,by linarith [h2.exclude_right hh hn'],hp,h1,h2,hs,h2.star hn' hh⟩
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}
variable {E E₁ E₂ : Set ℂ} {f : ℂ → ℝ} {z : ℂ}

lemma lip_piece (hc : IsClosed E) (hf : LocallyLipschitzOn E f) (z : ℂ) :
    ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith K f (ball z r ∩ E) := by
  by_cases hz : z ∈ E
  · obtain ⟨K,t,ht,hk⟩ := hf hz
    obtain ⟨r,hr,hu⟩ := Metric.mem_nhdsWithin_iff.mp ht
    exact ⟨K,r,hr,hk.mono hu⟩
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hz)
  exact ⟨0,r,hr,LipschitzOnWith.of_dist_le_mul fun _ hv => False.elim (hu hv.1 hv.2)⟩

lemma lip_glue (h₁ : IsClosed E₁) (h₂ : IsClosed E₂) (hu : ∀ z, z ∈ E₁ ∨ z ∈ E₂)
    (hf₁ : LocallyLipschitzOn E₁ f) (hf₂ : LocallyLipschitzOn E₂ f) : LocallyLipschitz f := by
  intro z
  obtain ⟨K₁,r₁,hr₁,hl₁⟩ := lip_piece h₁ hf₁ z
  obtain ⟨K₂,r₂,hr₂,hl₂⟩ := lip_piece h₂ hf₂ z
  let K := max K₁ K₂
  let R := min r₁ r₂
  let S := ball z R
  have he : LipschitzOnWith K f (S ∩ E₁) := (hl₁.weaken (le_max_left _ K₂)).mono
    (fun _ h => ⟨ball_subset_ball (min_le_left _ _) h.1,h.2⟩)
  have ht : LipschitzOnWith K f (S ∩ E₂) := (hl₂.weaken (le_max_right K₁ _)).mono
    (fun _ h => ⟨ball_subset_ball (min_le_right _ _) h.1,h.2⟩)
  have hcross (u v : ℂ) (hx : u ∈ S) (hy : v ∈ S) (hu₁ : u ∈ E₁) (hv₂ : v ∈ E₂) :
      dist (f u) (f v) ≤ (K:ℝ) * dist u v := by
    obtain ⟨w,hw,hw₁,hw₂⟩ := isPreconnected_closed_iff.mp (convex_segment (𝕜:=ℝ) u v).isPreconnected
      E₁ E₂ h₁ h₂ (fun t _ => hu t) ⟨u,left_mem_segment ℝ _ _,hu₁⟩ ⟨v,right_mem_segment ℝ _ _,hv₂⟩
    have hw' : w ∈ S := (convex_ball z R).segment_subset hx hy hw
    have hd : dist u w + dist w v = dist u v := by
      obtain ⟨a,b,ha,hb,hab,rfl⟩ := hw
      have h₀ : u - (a • u + b • v) = b • (u-v) := by
        rw [smul_sub]
        have hu : a • u + b • u = u := by rw [←add_smul,hab,one_smul]
        linear_combination (norm := module) -hu
      have h₁ : a • u + b • v - v = a • (u-v) := by
        rw [smul_sub]
        have hv : a • v + b • v = v := by rw [←add_smul,hab,one_smul]
        linear_combination (norm := module) hv
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,h₀,h₁,norm_smul,norm_smul,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,←add_mul,add_comm b,hab,one_mul]
    exact (dist_triangle _ (f w) _).trans ((add_le_add
      (he.dist_le_mul u ⟨hx,hu₁⟩ w ⟨hw',hw₁⟩)
      (ht.dist_le_mul w ⟨hw',hw₂⟩ v ⟨hy,hv₂⟩)).trans_eq (by rw [←mul_add,hd]))
  refine ⟨K,S,ball_mem_nhds _ (lt_min hr₁ hr₂),LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hx v hy
  rcases hu u with h1|h1 <;> rcases hu v with h2|h2
  · exact he.dist_le_mul _ ⟨hx,h1⟩ _ ⟨hy,h2⟩
  · exact hcross u v hx hy h1 h2
  · rw [dist_comm,dist_comm u]; exact hcross v u hy hx h2 h1
  · exact ht.dist_le_mul _ ⟨hx,h1⟩ _ ⟨hy,h2⟩

lemma green_local_lipschitz (q : ℂ[X]) (hr : 0 < r) : LocallyLipschitz (green q r) := by
  let A (z : ℂ) := max (r^q.natDegree) ‖q.eval z‖
  let B (t : ℝ) := (q.natDegree:ℝ)⁻¹*(log t - log (r^q.natDegree))
  have hq : LocallyLipschitz (fun z => q.eval z) := fun z =>
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q z (mem_univ _)).contDiffAt.exists_lipschitzOnWith
  have hc : LocallyLipschitz (fun _ : ℂ => r^q.natDegree) :=
    fun z => (contDiffAt_const (𝕜:=ℝ) (x:=z)).exists_lipschitzOnWith
  have hA : LocallyLipschitz A := hc.max (lipschitzWith_one_norm.locallyLipschitz.comp hq)
  intro z
  have hz : 0 < A z := (pow_pos hr q.natDegree).trans_le (le_max_left _ _)
  have hB : ContDiffAt ℝ 1 B (A z) := by
    exact contDiffAt_const.mul ((Real.contDiffAt_log.mpr hz.ne').sub contDiffAt_const)
  obtain ⟨K,t,ht,hk⟩ := hB.exists_lipschitzOnWith
  obtain ⟨L,u,hu,hl⟩ := hA z
  exact ⟨K*L,u ∩ A ⁻¹' t,inter_mem hu (hA.continuous.continuousAt.preimage_mem_nhds ht),
    hk.comp (hl.mono inter_subset_left) (fun _ h => h.2)⟩

lemma lip_smooth_region {V : Set (ℝ × ℝ)} {φ : ℂ → ℝ × ℝ} {M : ℝ × ℝ → ℝ}
    (hφ : LocallyLipschitz φ) (hV : MapsTo φ E V)
    (h : ∀ z ∈ E, ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 f (φ z) ∧
      ∀ᶠ u in 𝓝 (φ z), u ∈ V → M u = f u) :
    LocallyLipschitzOn E (M ∘ φ) := by
  intro z hz
  obtain ⟨f,hf,he⟩ := h z hz
  obtain ⟨L,u,hu,hL⟩ := hf.exists_lipschitzOnWith
  obtain ⟨K,t,ht,hK⟩ := hφ z
  let W := {u | u ∈ V → M u = f u}
  have hw : W ∈ 𝓝 (φ z) := he
  let S := (t ∩ φ ⁻¹' (u ∩ W)) ∩ E
  have hs : S ∈ 𝓝[E] z := by
    unfold S;rw [inter_comm]
    exact inter_mem_nhdsWithin E (inter_mem ht (hφ.continuous.continuousAt.preimage_mem_nhds (inter_mem hu hw)))
  have hb : LipschitzOnWith (L*K) (f ∘ φ) S :=
    hL.comp (hK.mono (fun _ hx => hx.1.1)) (fun _ hx => hx.1.2.1)
  have heq (x : ℂ) (hx : x ∈ S) : (M ∘ φ) x = (f ∘ φ) x := hx.1.2.2 (hV hx.2)
  refine ⟨L*K,S,hs,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [heq x hx,heq y hy]
  exact hb.dist_le_mul x hx y hy

lemma trial_local_from_lower (h : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p)
    (lower : ∀ x s, 0 ≤ s → s ≤ b x → 2 ≤ |x| →
      ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 f (x,s) ∧
        ∀ᶠ u : ℝ × ℝ in 𝓝 (x,s), 2 ≤ |u.1| → 0 ≤ u.2 → u.2 ≤ b u.1 → F p u.1 u.2 = f u) :
    LocallyLipschitz (trialC q r p) := by
  let φ (z : ℂ) := (z.re, green q r z)
  let M (u : ℝ × ℝ) := F p u.1 u.2
  have hφ : LocallyLipschitz φ :=
    Complex.reCLM.lipschitz.locallyLipschitz.prodMk (green_local_lipschitz q h.radius)
  have hb : Continuous b := G_growth.cont.comp (continuous_id.prodMk (continuous_const (y:=(0:ℝ))))
  let E₁ : Set ℂ := {z | b z.re ≤ green q r z}
  let E₂ : Set ℂ := {z | 2 ≤ |z.re| ∧ green q r z ≤ b z.re}
  have h₁ : IsClosed E₁ := isClosed_le (hb.comp Complex.continuous_re) (green_continuous q h.radius)
  have h₂ : IsClosed E₂ := (isClosed_le continuous_const Complex.continuous_re.abs).inter
    (isClosed_le (green_continuous q h.radius) (hb.comp Complex.continuous_re))
  have hg (z : ℂ) : 0 ≤ green q r z := by
    simpa [profile,to_plane] using prof_nn h.degree h.radius z.re z.im
  refine lip_glue (f:=M ∘ φ) h₁ h₂ ?_ ?_ ?_
  · intro z
    rcases le_total (b z.re) (green q r z) with ht|ht
    · exact Or.inl ht
    rcases le_or_gt 2 |z.re| with hu|hu
    · exact Or.inr ⟨hu,ht⟩
    have h0 : b z.re = 0 := (slit_zero _).mpr (by simp [slit,hu.le])
    exact Or.inl (h0.le.trans (hg z))
  · apply lip_smooth_region (V:={u | b u.1 ≤ u.2}) hφ (fun _ hz => hz)
    intro z hz
    have he : z.re ≠ p ∨ green q r z ≠ 0 := by
      by_cases hh : z.re = p
      · right
        apply (green_pos h.degree h.radius _).ne'
        have ht := gap h.degree h.radius hs z.im
        rwa [← hh,to_plane] at ht
      exact Or.inl hh
    obtain ⟨f,hf,he⟩ := F_upper_extension hp hp' hz he
    exact ⟨f,hf.of_le le_top,he⟩
  · apply lip_smooth_region (E:=E₂) (V:={u | 2 ≤ |u.1| ∧ 0 ≤ u.2 ∧ u.2 ≤ b u.1}) hφ (fun z hz => ⟨hz.1,hg z,hz.2⟩)
    intro z hz
    obtain ⟨f,hf,he⟩ := lower z.re (green q r z) (hg z) hz.2 hz.1
    refine ⟨f,hf,?_⟩
    filter_upwards [he] with u hu
    exact fun h => hu h.1 h.2.1 h.2.2

end Split509
end


section
open Set Real Filter Topology MeasureTheory
open scoped ContDiff
namespace Split509
variable {p x s a : ℝ}

def arcNorm (a : ℝ) := ∫ t in Icc (0:ℝ) 1, (√(1+a*t^2))⁻¹

lemma arcNorm_smooth (ha : 0 ≤ a) : ContDiffAt ℝ ∞ arcNorm a := by
  refine Chart.integral_smooth (f := fun z : ℝ × ℝ => (√(1+z.1*z.2^2))⁻¹) isCompact_Icc ?_
  intro t _
  fun_prop (disch := dsimp; positivity)

lemma arcNorm_running {u : ℝ} (hu : 0 ≤ u) : sinh u * arcNorm ((sinh u)^2) = u := by
  let f := fun t => log (sinh u*t + √(1+(sinh u)^2*t^2))
  let f' := fun t => sinh u * (√(1+(sinh u)^2*t^2))⁻¹
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hu' := sinh_nonneg_iff.mpr hu
    have ht' := ht.1
    have hs : 0 < 1+(sinh u)^2*t^2 := by positivity
    have hf := ((hasDerivAt_id' t).const_mul (sinh u)).add
      (((((hasDerivAt_id' t).pow 2).const_mul ((sinh u)^2)).const_add 1).sqrt hs.ne')
    have hne : 0 < sinh u*t + √(1+(sinh u)^2*t^2) := by positivity
    convert! hf.log hne.ne' using 1
    dsimp [f']
    have hr := Real.sqrt_pos.mpr hs
    field_simp
    ring
  have hi : IntervalIntegrable f' volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f'
    fun_prop (disch := intro; positivity)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [arcNorm,integral_Icc_eq_integral_Ioc,← integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one,he]
  simp [f, ← cosh_sq',Real.sqrt_sq (cosh_pos u).le,sinh_add_cosh]

lemma arcNorm_ne (ha : 0 ≤ a) : arcNorm a ≠ 0 := by
  let t := arcosh (1+2*a)
  have ht := arcosh_nonneg (show 1 ≤ 1+2*a by linarith)
  have he : sinh (t/2)^2 = a := by
    have hu := cosh_two_mul (t/2)
    rw [show 2*(t/2) = t by ring,cosh_sq] at hu
    linarith [show cosh t = 1+2*a from cosh_arcosh (by linarith)]
  have hu := arcNorm_running (u := t/2) (by linarith)
  rw [he] at hu
  intro h
  rw [h,mul_zero] at hu
  rw [← hu] at he
  rw [← he] at h
  norm_num [arcNorm] at h

def leftParam (x : ℝ) := -(x+2)/4
def leftSlope (p x : ℝ) :=
  √(4/(p+2)) * arcNorm ((4/(p+2))*leftParam x) / arcNorm (leftParam x)

lemma leftSlope_smooth (hp : -2 < p) (hx : x ≤ -2) : ContDiffAt ℝ ∞ (leftSlope p) x := by
  have ha : 0 ≤ leftParam x := by unfold leftParam; linarith
  have hk : 0 < 4/(p+2) := div_pos (by norm_num) (by linarith)
  have ht : ContDiffAt ℝ ∞ leftParam x := by unfold leftParam; fun_prop
  exact ContDiffAt.div (contDiffAt_const.mul
    ((arcNorm_smooth (mul_nonneg hk.le ha)).fun_comp x (f := fun u => 4/(p+2) * leftParam u) (contDiffAt_const.mul ht)))
    ((arcNorm_smooth ha).fun_comp x (f := leftParam) ht) (arcNorm_ne ha)

lemma sinh_half_sq (u : ℝ) : sinh (u/2)^2 = (cosh u-1)/2 := by
  have hu := cosh_two_mul (u/2)
  rw [show 2*(u/2) = u by ring,cosh_sq] at hu
  linarith

lemma b_left (hx : x ≤ -2) : b x = arcosh (-x/2) := by
  rw [b,G,slitGreen,major_formula,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by linarith : x - -2 ≤ 0),abs_of_nonpos (by linarith : x-2 ≤ 0)]
  congr 1;ring

lemma U_left (hp : -2 < p) (hx : x ≤ -2) :
    U p x 0 = arcosh (1+2*((4/(p+2))*leftParam x)) := by
  rw [U,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (by linarith : x - -2 ≤ 0),abs_of_nonpos (by linarith : x-p ≤ 0)]
  have he : 0 < p+2 := by linarith
  congr 1;unfold leftParam;field_simp;ring

lemma U_slope (hp : -2 < p) (hx : x ≤ -2) : U p x 0 = b x * leftSlope p x := by
  let k := 4/(p+2)
  have hk : 0 < k := div_pos (by norm_num) (by linarith)
  have ht : 0 ≤ leftParam x := by unfold leftParam; linarith
  have hu : 0 ≤ U p x 0 / 2 := by
    rw [U_left hp hx]
    exact div_nonneg (arcosh_nonneg (by linarith [mul_nonneg hk.le ht])) (by norm_num)
  have hb : 0 ≤ b x / 2 := div_nonneg (G_nonneg x 0) (by norm_num)
  have h₁ : sinh (U p x 0 /2)^2 = k * leftParam x := by
    rw [sinh_half_sq,U_left hp hx,cosh_arcosh (by linarith [mul_nonneg hk.le ht])]
    unfold k;ring
  have h₂ : sinh (b x /2)^2 = leftParam x := by
    rw [sinh_half_sq,b_left hx,cosh_arcosh (by linarith),leftParam]
    ring
  have h₃ : sinh (U p x 0 /2) = √k * sinh (b x /2) := by
    rw [← sq_eq_sq₀ (sinh_nonneg_iff.mpr hu)
      (mul_nonneg (sqrt_nonneg _) (sinh_nonneg_iff.mpr hb)), mul_pow, h₁,h₂,sq_sqrt hk.le]
  have h₄ := arcNorm_running hu
  have h₅ := arcNorm_running hb
  rw [h₁,h₃] at h₄
  rw [h₂] at h₅
  have hn := arcNorm_ne ht
  change U p x 0 = b x * (√k * arcNorm (k*leftParam x) / arcNorm (leftParam x))
  rw [← mul_div_assoc, eq_div_iff hn]
  linear_combination -2 * arcNorm (leftParam x) * h₄ + 2 * √k * arcNorm (k*leftParam x) * h₅

lemma F_left (hp : -2 < p) (hx : x ≤ -2) (hs : 0 ≤ s) (hu : s ≤ b x) :
    F p x s = s * leftSlope p x := by
  rcases eq_or_lt_of_le hu with h|h
  · rw [h, show b x = G x 0 from rfl, transplant_slit,U_slope hp hx];rfl
  have hb : 0 < b x := hs.trans_lt h
  have ht : x < -2 := lt_of_le_of_ne hx (by
    rintro rfl
    have hh := b_left le_rfl
    norm_num at hh
    exact hb.ne' hh)
  rw [F,if_neg (not_le.mpr h),if_pos ht,U_slope hp hx]
  field_simp

lemma U_right (hp' : p < 2) (hx : 2 ≤ x) :
    U p x 0 = arcosh ((2*x+2-p)/(p+2)) := by
  rw [U,xy_zero,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ x - -2),abs_of_nonneg (by linarith : 0 ≤ x-p)]
  congr 1;ring

lemma F_right (hp' : p < 2) (hx : 2 ≤ x) (hu : s ≤ b x) :
    F p x s = arcosh ((2*x+2-p)/(p+2)) := by
  rw [← U_right hp' hx]
  rcases eq_or_lt_of_le hu with h|h
  · rw [h,b,transplant_slit]
  rw [F,if_neg (not_le.mpr h),if_neg (by linarith : ¬ x < -2)]

theorem F_lower_extension (hp : -2 < p) (hp' : p < 2) (hx : 2 ≤ |x|) (s : ℝ) :
    ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ f (x,s) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (x,s), 2 ≤ |z.1| → 0 ≤ z.2 → z.2 ≤ b z.1 → F p z.1 z.2 = f z := by
  rcases le_abs'.mp hx with h|h
  · refine ⟨fun z => z.2 * leftSlope p z.1,contDiffAt_snd.mul
      ((leftSlope_smooth hp h).fun_comp (x,s) (f := Prod.fst) contDiffAt_fst),?_⟩
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (show x < 2 by linarith))]
      with z hz hx' hs hu
    exact F_left hp ((le_abs'.mp hx').resolve_right (not_le.mpr hz)) hs hu
  · have hh : 1 < (2*x+2-p)/(p+2) := (lt_div_iff₀ (by linarith : 0 < p+2)).mpr (by linarith)
    refine ⟨fun z => arcosh ((2*z.1+2-p)/(p+2)),(contDiffAt_arcosh hh).fun_comp
      (x,s) (f := fun z : ℝ × ℝ => (2*z.1+2-p)/(p+2)) (by fun_prop),?_⟩
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (show -2 < x by linarith))]
      with z hz hx' _ hu
    exact F_right hp' ((le_abs'.mp hx').resolve_left (not_le.mpr hz)) hu

end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}

variable {S : Set ℂ} {o w₀ : ℂ} {T B H : ℝ} {v u₀ : ℂ → ℝ} {L : ℝ≥0}

lemma pairing_local (hv : EqOn v u₀ (closedBall 0 T)) (hu : LipschitzWith L u₀) :
    pairing (planeOf v) (planeOf v) T = energyBall u₀ T := by
  rw [← ball_pairing hu,pairing,pairing]
  apply setIntegral_congr_fun
  · exact (isOpen_lt (show Continuous (fun z : ℝ × ℝ => ‖xy z.1 z.2‖) by
      unfold xy;fun_prop) continuous_const).measurableSet
  intro z hz
  have he : v =ᶠ[𝓝 (xy z.1 z.2)] u₀ := by
    have hh : xy z.1 z.2 ∈ ball (0:ℂ) T := by rw [mem_ball,dist_zero_right];exact hz
    filter_upwards [isOpen_ball.mem_nhds hh] with w hw
    exact hv (ball_subset_closedBall hw)
  have h1 : (fun x => planeOf v x z.2) =ᶠ[𝓝 z.1] (fun x => planeOf u₀ x z.2) :=
    he.comp_tendsto (show Continuous (fun x => xy x z.2) by unfold xy;fun_prop).continuousAt
  have h2 : planeOf v z.1 =ᶠ[𝓝 z.2] planeOf u₀ z.1 :=
    he.comp_tendsto (xy_cont z.1).continuousAt
  rw [dotGrad,dotGrad,h1.deriv_eq,h2.deriv_eq]

variable {u : ℂ}
lemma large_local (hv : LipschitzWith L v) (hu : ‖u‖ ≤ B)
    (hd : 0 < d) (ht : 2*B + H ≤ T) (ht' : 2*B + 2*B/d < T)
    (hinf : ∀ z, ‖z‖ ≤ T → H ≤ ‖z‖ → log ‖z‖ - log a - d ≤ v z) :
    log T - log a - 2*d ≤ circleAverage v u (T-B) := by
  have hb : 0 ≤ B := (norm_nonneg u).trans hu
  have hp : 0 < T - 2*B := by linarith [div_nonneg (show 0 ≤ 2*B by positivity) hd.le]
  have h := log_tangent (show 0 < T by linarith) hp
  have hx : (T - (T-2*B))/(T-2*B) ≤ d := by
    rw [div_le_iff₀ hp]
    have := (div_lt_iff₀ hd).mp (show 2*B/d < T - 2*B by linarith)
    linarith
  have hr : 0 < T-B := by linarith
  rw [← circleAverage_const (log T - log a - 2*d) u (T-B)]
  refine circleAverage_mono (circleIntegrable_const _ _ _)
    (hv.continuous.continuousOn.circleIntegrable hr.le) ?_
  intro z hz
  rw [mem_sphere,abs_of_pos hr,dist_eq_norm] at hz
  have hz' : T-2*B ≤ ‖z‖ := by linarith [norm_sub_le z u]
  have hlog := log_le_log hp hz'
  have hzu : ‖z‖ ≤ T := by linarith [norm_le_norm_sub_add z u]
  linarith [hinf z hzu (by linarith)]

theorem cap_upper_local (hc : IsCompact S) (o w : ℂ) (hw : 0 < ‖w‖) (ha : 0 < a)
    (h : ∀ d : ℝ, 0 < d → ∃ (v : ℂ → ℝ) (H : ℝ), LocallyLipschitz v ∧
      (∀ z ∈ S, v ((z-o)/w) ≤ d) ∧
      (∀ z, H ≤ ‖z‖ → log ‖z‖ - log a - d ≤ v z) ∧
      ∃ᶠ T in atTop, pairing (planeOf v) (planeOf v) T ≤ 2*π*(log T - log a + d)) :
    cap S ≤ ‖w‖ * a := by
  rcases S.eq_empty_or_nonempty with h0|hne
  · subst S
    refine le_trans (b := 0) ?_ (mul_pos hw ha).le
    exact csInf_le (show BddBelow (scales ∅) from ⟨0,fun _ h => h.1⟩)
      ⟨le_rfl,Polynomial.X,Polynomial.monic_X, by simp, by simp⟩
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f := fun z => (z-o)/w) (by fun_prop)
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB _ hne.choose_spec)
  apply cap_from_circleEnergy ha hne o w hw
  intro δ hδ
  let d := δ / 9
  have hd : 0 < d := by unfold d; positivity

  obtain ⟨f,H,hf,hz,hinf,hen⟩ := h d hd
  obtain ⟨T,ht,ht₁,ht₂,ht₃⟩ := (hen.and_eventually ((eventually_ge_atTop (2*B+H)).and
    ((eventually_gt_atTop (2*B+2*B/d)).and (eventually_ge_atTop (1+3*B))))).exists
  obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0:ℂ) T)
  obtain ⟨v,hv,heq⟩ := hL.extend_real
  rw [pairing_local heq hv] at ht
  let ε := min 1 (d/(L+1))
  have he : 0 < ε := by unfold ε;positivity
  have he' : ε ≤ 1 := min_le_left _ _
  have hs : L*ε ≤ d := by
    have hh := (le_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp (min_le_right (1:ℝ) (d/(L+1)))
    change ε*(L+1) ≤ d at hh
    linarith
  have hinf' (z : ℂ) (h1 : ‖z‖ ≤ T) (h2 : H ≤ ‖z‖) : log ‖z‖ - log a - d ≤ v z := by
    rw [←heq (show z ∈ closedBall (0:ℂ) T by rwa [mem_closedBall,dist_zero_right])]
    exact hinf z h2
  have hz' (z : ℂ) (h : z ∈ S) : v ((z-o)/w) ≤ d := by
    rw [← heq (show (z-o)/w ∈ closedBall (0:ℂ) T by
      rw [mem_closedBall,dist_zero_right]
      linarith [hB z h])]
    exact hz z h
  refine ⟨ε,he,?_⟩
  intro n hn z hz''
  have hu (i : Fin n) : ‖(z i-o)/w‖ ≤ B := hB _ (hz'' i)
  have hav (i : Fin n) : log T - log a - 4*d ≤
      circleAverage v ((z i-o)/w) (T-B) - circleAverage v ((z i-o)/w) ε := by
    linarith [large_local hv (hu i) hd ht₁ ht₂ hinf',small_average hv he (hz' _ (hz'' i)) hs]
  have hr : ε + 2*B ≤ T-B := by linarith
  have ht' : energyBall v (T-B+B) ≤ 2*π*(log T - log a + d) := by rwa [sub_add_cancel]
  have hlog := log_le_log (show 0 < T-B by linarith) (show T-B ≤ T by linarith)
  refine (finite_comparison hv he hb hr hn (fun i => (z i-o)/w) hu hav ht').trans ?_
  unfold d
  linarith

variable {w : ℂ}
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}
variable {E E₁ E₂ : Set ℂ} {f : ℂ → ℝ} {z : ℂ}

theorem Balanced.trial_local (h : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) : LocallyLipschitz (trialC q r p) := by
  apply trial_local_from_lower h hp hp' hs
  intro x s _ _ hx
  obtain ⟨f,hf,he⟩ := F_lower_extension hp hp' hx s
  exact ⟨f,hf.of_le (by simp),he⟩

lemma local_grad_sq_integrable (hf : LocallyLipschitz f) (T : ℝ) :
    IntegrableOn (fun z : ℂ => ‖∇ f z‖ ^ 2) (closedBall 0 T) := by
  obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:ℂ) (T+1))
  obtain ⟨v,hv,heq⟩ := hL.extend_real
  apply Integrable.congr (grad_sq_integrable hv T)
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
  have he : f =ᶠ[𝓝 z] v := by
    have hh := closedBall_subset_ball (show T < T+1 by linarith) hz
    filter_upwards [isOpen_ball.mem_nhds hh] with w hw
    exact heq (ball_subset_closedBall hw)
  rw [he.gradient_eq]

end Split509
end


section
open Set Real Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff
namespace Split509
namespace Chart
open Weak
variable {p x s : ℝ} {f g : Test}

def high (p : ℝ) : Test := fun u =>
  if u.1 < p then axisBranch p u.1 u.2 else arcosh (axisP p u.1 u.2)
lemma F_high (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) :
    F p x s = high p (x,s) := by
  by_cases hx : x < p
  · exact (F_axisBranch hp hp' hb hx).trans (if_pos hx).symm
  exact (F_axis hb p).trans (if_neg hx).symm

lemma high_smooth (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hn : x ≠ p ∨ s ≠ 0) :
    ContDiffAt ℝ ⊤ (high p) (x,s) := by
  rcases lt_trichotomy x p with h|h|h
  · apply (axisBranch_smooth hp hp' hb h).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h)] with u hu
    exact if_pos hu
  · subst x
    have h₀ : b p = 0 := (slit_zero _).mpr (by simp [slit,abs_le,hp.le,hp'.le])
    have hlt : b p < s := lt_of_le_of_ne hb (by rw [h₀];exact (hn.resolve_left (by simp)).symm)
    obtain ⟨f,hf,he⟩ := F_upper_extension hp hp' hb hn
    apply hf.congr_of_eventuallyEq
    filter_upwards [(b_continuous.comp continuous_fst).continuousAt.eventually_lt
      continuousAt_snd hlt,he] with u hu hv
    exact (F_high hp hp' hu.le).symm.trans (hv hu.le)
  · have hh := axisP_large hp hp' hb (.inl h)
    apply ((contDiffAt_arcosh (n := ⊤) hh).fun_comp (x,s)
      (f := Function.uncurry (axisP p)) (axisP_smooth hp hp' hb hn)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with u hu
    exact if_neg hu.not_gt

lemma ds_vertical (hf : DifferentiableAt ℝ f (x,s)) :
    HasDerivAt (fun t => f (x,t)) (ds f (x,s)) s :=
  hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' s))

end Chart
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}

lemma grad_inverse_decay {f g : ℂ → ℝ} (hf : ContDiffAt ℝ 1 f 0)
    (he : ∀ᶠ z : ℂ in cobounded ℂ, g z = Real.log ‖z‖ + f z⁻¹) :
    ∃ C > 0, ∀ᶠ z : ℂ in cobounded ℂ,
      ‖fderiv ℝ g z - fderiv ℝ (fun u : ℂ => Real.log ‖u‖) z‖ * ‖z‖^2 ≤ C := by
  let C := ‖fderiv ℝ f 0‖ + 1
  have hc : ‖fderiv ℝ f 0‖ < C := lt_add_one _
  have hn := (hf.continuousAt_fderiv (by norm_num)).norm
  refine ⟨C,(norm_nonneg _).trans_lt hc,?_⟩
  have ht := tendsto_inv₀_cobounded (α:=ℂ)
  have he' : ∀ᶠ z : ℂ in cobounded ℂ,
      g =ᶠ[𝓝 z] ((fun u : ℂ => Real.log ‖u‖) + f ∘ Inv.inv) := by
    have hb : IsBounded {z : ℂ | g z = Real.log ‖z‖ + f z⁻¹}ᶜ := by
      rw [isBounded_def,compl_compl]; exact he
    obtain ⟨A,hA⟩ := hb.exists_norm_le
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop A)] with z hz
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with u hu
    by_contra h
    exact (hA u h).not_gt hu
  filter_upwards [he',ht.eventually (hn.eventually (gt_mem_nhds hc)),
    ht.eventually (hf.eventually (by norm_num)),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with z hz hC hdf hz'
  have hu : z ≠ 0 := norm_pos_iff.mp hz'
  have hd : DifferentiableAt ℝ (fun u : ℂ => Real.log ‖u‖) z :=
    (differentiableAt_id.norm ℂ hu).log (norm_ne_zero_iff.mpr hu)
  have hinv := (hasDerivAt_inv hu).hasFDerivAt.restrictScalars ℝ
  have hdf' := hdf.differentiableAt (by norm_num)
  rw [hz.fderiv_eq, fderiv_add hd (hdf'.comp z hinv.differentiableAt),
    add_sub_cancel_left, fderiv_comp _ hdf' hinv.differentiableAt, hinv.fderiv]
  refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (sq_nonneg _)).trans ?_
  rw [ContinuousLinearMap.norm_restrictScalars,ContinuousLinearMap.norm_toSpanSingleton,
    norm_neg,norm_inv,norm_pow,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  exact hC.le

lemma Balanced.green_grad (hb : Balanced q r) : ∃ C > 0, ∀ᶠ z : ℂ in cobounded ℂ,
    ‖fderiv ℝ (green q r) z - fderiv ℝ (fun u : ℂ => Real.log ‖u‖) z‖ * ‖z‖^2 ≤ C := by
  let f (z : ℂ) := (q.natDegree : ℝ)⁻¹ * (log ‖q.reverse.eval z‖ - log (r^q.natDegree))
  have hq : q.reverse.eval 0 ≠ 0 := by
    rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact norm_pos_iff.mp (by rw [hb.leading];exact pow_pos hb.radius _)
  have hc : ContDiffAt ℝ 1 (fun z => q.reverse.eval z) 0 :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q.reverse 0 (mem_univ _)).contDiffAt.restrict_scalars ℝ
  have hf : ContDiffAt ℝ 1 f 0 :=
    contDiffAt_const.mul (((hc.norm ℂ hq).log (norm_ne_zero_iff.mpr hq)).sub contDiffAt_const)
  apply grad_inverse_decay hf
  have ht := q.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hb.degree))
    (tendsto_norm_cobounded_atTop (E := ℂ))
  filter_upwards [ht.eventually (eventually_ge_atTop (r^q.natDegree)),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0),
    tendsto_inv₀_cobounded.eventually (hc.continuousAt.eventually_ne hq)] with z hv hz hn
  let _ : Invertible z := invertibleOfNonzero (norm_pos_iff.mp hz)
  have he : q.reverse.eval z⁻¹ * z^q.natDegree = q.eval z := by
    simpa only [eval₂_id,invOf_eq_inv] using eval₂_reverse_mul_pow (RingHom.id ℂ) z q
  have hd : 0 < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb.degree
  unfold f green
  rw [max_eq_right hv,←he,norm_mul,norm_pow,
    log_mul (norm_ne_zero_iff.mpr hn) (by positivity),log_pow]
  field_simp
  ring
end Split509
end


section
open Set Real Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace Split509.Chart
open Weak
variable {p x s : ℝ}

def compress (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.1 * exp (-u.2)^2, exp (-u.2)^2)
def farR (u : ℝ × ℝ) := 1 + u.2 + 2*u.1/(1+u.2)
def farD (p : ℝ) (u : ℝ × ℝ) :=
  √(farR u ^ 2 - (p+2) * (2*u.1+(2-p)*u.2))
def farA (p : ℝ) (u : ℝ × ℝ) := (farR u + farD p u) / (p+2)
def germ (p : ℝ) (u : ℝ × ℝ) :=
  log (farA p u + √(farA p u ^ 2 - u.2))
def asym (p : ℝ) (u : ℝ × ℝ) := u.2 + germ p (compress u)

lemma farR_eq (x s : ℝ) :
    farR (compress (x,s)) = exp (-s) * focus x s := by
  dsimp only [compress,farR,focus]
  rw [cosh_eq,exp_neg]
  have he := exp_pos s
  field_simp

lemma farD_eq (p : ℝ) (hb : b x ≤ s) :
    farD p (compress (x,s)) = exp (-s) * distP p x s := by
  have he : 0 ≤ distP p x s := sqrt_nonneg _
  have hh : distP p x s ^ 2 = (x-p)^2 + htSq x s := by
    rw [← distP_norm hb,xy_dist,height_sq hb]
  rw [farD,farR_eq,show (exp (-s) * focus x s)^2 -
      (p+2) * (2*(compress (x,s)).1+(2-p)*(compress (x,s)).2) =
      (exp (-s)*distP p x s)^2 by
    rw [mul_pow,mul_pow,← focus_sq,hh]; unfold compress; dsimp;ring]
  exact Real.sqrt_sq (by positivity)

lemma farA_eq (p : ℝ) (hb : b x ≤ s) :
    farA p (compress (x,s)) = exp (-s) * axisP p x s := by
  rw [farA,farR_eq,farD_eq p hb,axisP];ring

lemma high_asym (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hs : 0 < s) :
    high p (x,s) = asym p (x,s) := by
  have h := axisP_large hp hp' hb (.inr hs.ne')
  have hk : axisP p x s + √(axisP p x s^2-1) ≠ 0 := by positivity
  have he : farA p (compress (x,s)) ^ 2 - (compress (x,s)).2 =
      exp (-s)^2 * (axisP p x s ^ 2 - 1) := by
    rw [farA_eq p hb]; dsimp [compress];ring
  rw [← F_high hp hp' hb,F_axis hb,asym,germ,he,farA_eq p hb,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (exp_pos _).le,← mul_add,Real.log_mul (exp_pos _).ne' hk,log_exp,arcosh]
  simp

lemma germ_smooth (hp : -2 < p) : ContDiffAt ℝ ⊤ (germ p) 0 := by
  have h : 0 < p+2 := by linarith
  have hR : ContDiffAt ℝ ⊤ farR 0 := by
    unfold farR;fun_prop (disch := norm_num)
  have hD : ContDiffAt ℝ ⊤ (farD p) 0 := by
    unfold farD;fun_prop (disch := norm_num [farR])
  have hA : ContDiffAt ℝ ⊤ (farA p) 0 := (hR.add hD).div_const _
  have hp0 : 0 < farA p 0 := by norm_num [farA,farR,farD];positivity
  have hx : 0 < farA p 0 ^ 2 - (0 : ℝ × ℝ).2 := by simp;positivity
  exact ContDiffAt.log (hA.add (((hA.pow 2).sub contDiffAt_snd).sqrt hx.ne'))
    (add_pos_of_pos_of_nonneg hp0 (sqrt_nonneg _)).ne'

lemma compress_bound (hb : b x ≤ s) : ‖compress (x,s)‖ ≤ 2 * exp (-s) := by
  have hs : 0 ≤ s := (G_nonneg x 0).trans hb
  have he := exp_pos (-s)
  have ht := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  rw [Prod.norm_def]
  dsimp only [compress,Real.norm_eq_abs]
  rw [abs_mul,abs_of_nonneg (sq_nonneg (exp (-s))),max_le_iff]
  constructor
  · have hh : |x| * exp (-s) ≤ 2 := by
      have hb' := mul_le_mul_of_nonneg_right (upper_abscissa hb) he.le
      rw [cosh_eq,show 2*((exp s + exp (-s))/2) * exp (-s) =
        exp s * exp (-s) + exp (-s) * exp (-s) by ring,← exp_add,add_neg_cancel,exp_zero] at hb'
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh he.le]
  · nlinarith

lemma asym_smooth (h : ContDiffAt ℝ ⊤ (germ p) (compress (x,s))) :
    ContDiffAt ℝ ⊤ (asym p) (x,s) :=
  contDiffAt_snd.add (h.fun_comp (x,s) (f := compress) (by unfold compress;fun_prop))

lemma high_d_asym (hp : -2 < p) (hp' : p < 2) (hb : b x ≤ s) (hs : 0 < s)
    (h : ContDiffAt ℝ ⊤ (germ p) (compress (x,s))) :
    fderiv ℝ (high p) (x,s) = fderiv ℝ (asym p) (x,s) := by
  have ha := high_smooth hp hp' hb (.inr hs.ne')
  have ht : Tendsto (fun t => (x,t)) (𝓝[>] s) (𝓝 (x,s)) :=
    (show ContinuousAt (fun t => (x,t)) s by fun_prop).continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq ((ha.continuousAt_fderiv (by simp)).tendsto.comp ht)
    (((asym_smooth h).continuousAt_fderiv (by simp)).tendsto.comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
  have he : high p =ᶠ[𝓝 (x,t)] asym p := by
    filter_upwards [(b_continuous.comp continuous_fst).continuousAt.eventually_lt
      continuousAt_snd (hb.trans_lt ht)] with u hu
    exact high_asym hp hp' hu.le ((G_nonneg u.1 0).trans_lt hu)
  exact he.fderiv_eq

lemma asym_dx (h : ContDiffAt ℝ ⊤ (germ p) (compress (x,s))) :
    dx (asym p) (x,s) = fderiv ℝ (germ p) (compress (x,s)) (exp (-s)^2,0) := by
  have ht : HasDerivAt (fun t => compress (t,s)) (exp (-s)^2,0) x := by
    simpa [compress] using
      (((hasDerivAt_id' x).mul_const (exp (-s)^2)).prodMk (hasDerivAt_const _ (exp (-s)^2)))
  have he := ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x ht).const_add s
  exact ((asym_smooth h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    x (l := asym p) ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ s)) |>.unique he

lemma asym_ds (h : ContDiffAt ℝ ⊤ (germ p) (compress (x,s))) :
    ds (asym p) (x,s) - 1 = fderiv ℝ (germ p) (compress (x,s)) ((-2:ℝ) • compress (x,s)) := by
  have ht : HasDerivAt (fun t => compress (x,t)) ((-2:ℝ) • compress (x,s)) s := by
    have hu := ((hasDerivAt_id' s).neg.exp).pow 2
    convert! (hu.const_mul x).prodMk hu using 1
    ext <;> simp [compress] <;> ring
  have he := (hasDerivAt_id' s).add ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s ht)
  rw [(ds_vertical ((asym_smooth h).differentiableAt (by simp))).unique he]
  ring

theorem high_tail (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (0:ℝ), ∃ R : ℝ, ∀ {x s : ℝ}, R ≤ s → b x ≤ s →
      DifferentiableAt ℝ (high p) (x,s) ∧ |dx (high p) (x,s)| ≤ C * exp (-s)^2 ∧
        |ds (high p) (x,s)-1| ≤ C * exp (-s) := by
  let C := ‖fderiv ℝ (germ p) 0‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have hs := germ_smooth hp
  have he : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ),
      ContDiffAt ℝ ⊤ (germ p) u ∧ ‖fderiv ℝ (germ p) u‖ < C :=
    (hs.eventually (by simp)).and ((hs.continuousAt_fderiv (by simp)).norm.eventually
      (gt_mem_nhds (show ‖fderiv ℝ (germ p) 0‖ < C by unfold C; linarith)))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp he
  have ht : Tendsto (fun s => 2 * exp (-s)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (2:ℝ)
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds hε)))
  refine ⟨4*C, by positivity, R, ?_⟩
  intro x s hs' hb
  obtain ⟨hs,hsm⟩ := hR s hs'
  have hu := compress_bound hb
  obtain ⟨hg,hd⟩ := h (y := compress (x,s)) (by rw [dist_zero_right];exact hu.trans_lt hsm)
  have heq := high_d_asym hp hp' hb hs hg
  refine ⟨(high_smooth hp hp' hb (.inr hs.ne')).differentiableAt (by simp),?_,?_⟩
  · rw [show dx (high p) (x,s) = dx (asym p) (x,s) by rw [dx,heq];rfl,
      asym_dx hg,← Real.norm_eq_abs]
    refine ((fderiv ℝ (germ p) (compress (x,s))).le_opNorm _).trans ?_
    rw [Prod.norm_def]
    simp only [Real.norm_eq_abs,abs_zero,abs_of_nonneg (sq_nonneg (exp (-s))),max_eq_left (sq_nonneg (exp (-s)))]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · rw [show ds (high p) (x,s) = ds (asym p) (x,s) by rw [ds,heq];rfl,
      asym_ds hg,← Real.norm_eq_abs]
    refine ((fderiv ℝ (germ p) (compress (x,s))).le_opNorm _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    norm_num
    exact (mul_le_mul hd.le (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) hc.le).trans (by ring_nf;exact le_rfl)

end Split509.Chart
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}
variable {E E₁ E₂ : Set ℂ} {f : ℂ → ℝ} {z : ℂ}

variable {w : ℂ}
lemma preDisk_bound (hp : -2 < p) (hp' : p < 2) (T : ℝ) :
    preDisk p T ⊆ ann (max 1 ((T+4)/ratio p)) := by
  have ha : 0 < ratio p := by unfold ratio;linarith
  intro w hw
  refine ⟨hw.1, le_max_of_le_right ((le_div_iff₀ ha).mpr ?_)⟩
  linarith [hw.2,(abs_le.mp (outer_radius hp hp' hw.1)).1]

lemma ref_int (hp : -2 < p) (hp' : p < 2) (T : ℝ) :
    IntegrableOn (fun z : ℂ => ‖∇ (refC p) z‖ ^ 2) (closedBall 0 T) := by
  apply IntegrableOn.mono_set _ (closedBall_subset_ball (show T < T+1 by linarith))
  apply IntegrableOn.congr_set_ae _ (preDisk_image hp _).symm
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (preDisk_meas _ _)
    (f' := fun w => jac (dj p w)) (fun w hw => (jouk_deriv p hw.1).hasFDerivWithinAt)
    ((jouk_inj hp).mono (by intro w hw;exact hw.1))]
  apply Integrable.congr ((ann_int (le_max_left 1 _)).mono_set (preDisk_bound hp hp' (T+1)))
  filter_upwards [ae_restrict_mem (preDisk_meas p (T+1))] with w hw
  exact (jouk_energy hp hw.1).symm

lemma ref_energy_eq (hp : -2 < p) (R : ℝ) :
    pairing (U p) (U p) R = energyBall (refC p) R := by
  have hs : ∀ᵐ z : ℂ, ‖z‖ ≠ R := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Metric.sphere,dist_zero_right] using
      Measure.addHaar_sphere volume (0:ℂ) R
  have hi : jouk p '' preDisk p R =ᵐ[volume] closedBall 0 R := by
    refine (preDisk_image hp _).trans ?_
    filter_upwards [hs] with z hz
    apply propext
    change z ∈ ball (0 : ℂ) R ↔ z ∈ closedBall (0 : ℂ) R
    simp [Metric.mem_ball, Metric.mem_closedBall, lt_iff_le_and_ne,hz]
  rw [ref_energy hp, energyBall, setIntegral_congr_set hi.symm,
    integral_image_eq_integral_abs_det_fderiv_smul volume (preDisk_meas _ _)
    (f' := fun w => jac (dj p w)) (fun w hw => (jouk_deriv p hw.1).hasFDerivWithinAt)
    ((jouk_inj hp).mono (by intro w hw;exact hw.1))]
  exact (setIntegral_congr_fun (preDisk_meas _ _) (fun w hw => jouk_energy hp hw.1)).symm

lemma local_energy_eq (hf : LocallyLipschitz f) (T : ℝ) :
    pairing (planeOf f) (planeOf f) T = energyBall f T := by
  obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:ℂ) (T+1))
  obtain ⟨v,hv,heq⟩ := hL.extend_real
  rw [pairing_local (heq.mono (closedBall_subset_closedBall (show T ≤ T+1 by linarith))) hv]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  have he : f =ᶠ[𝓝 z] v := by
    have hh := closedBall_subset_ball (show T < T+1 by linarith) hz
    filter_upwards [isOpen_ball.mem_nhds hh] with w hw
    exact heq (ball_subset_closedBall hw)
  simp only [he.gradient_eq]
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

def logN (z : ℂ) := log ‖z‖
def focal (p : ℝ) (u : ℂ) := (‖1-((-2:ℝ):ℂ)*u‖ + ‖1-(p:ℂ)*u‖) / (p+2)
def far (p : ℝ) (u : ℂ) := log (focal p u + √(focal p u ^ 2 - ‖u‖^2))

lemma focal_pos (hp : -2 < p) : 0 < focal p 0 := by
  simp only [focal, mul_zero, sub_zero, norm_one]
  exact div_pos (by norm_num) (by linarith)

lemma far_smooth (hp : -2 < p) : ContDiffAt ℝ 1 (far p) 0 := by
  have hc : ContDiffAt ℝ 1 (focal p) 0 := by
    unfold focal
    apply ContDiffAt.div_const
    apply ContDiffAt.add <;> apply ContDiffAt.norm ℂ <;> first | fun_prop | simp
  have hd : 0 < focal p 0 ^ 2 - ‖(0:ℂ)‖^2 := by
    simpa using pow_pos (focal_pos hp) 2
  exact (hc.add (((hc.pow 2).sub (contDiffAt_id.norm_sq ℝ)).sqrt hd.ne')).log
    (add_pos (focal_pos hp) (Real.sqrt_pos.mpr hd)).ne'

lemma ref_repr (hp : -2 < p) (hz : z ≠ 0) (hf : 0 < focal p z⁻¹) :
    refC p z = log ‖z‖ + far p z⁻¹ := by
  have h0 := norm_pos_iff.mpr hz
  have he (a : ℝ) : ‖z - a‖ = ‖z‖ * ‖1 - (a:ℂ)*z⁻¹‖ := by
    rw [← norm_mul, mul_sub, mul_one, mul_comm z ((a:ℂ)*z⁻¹), mul_assoc,
      inv_mul_cancel₀ hz, mul_one]
  have hu : U p z.re z.im = refC p z := by
    rw [U_is_slit hp, to_plane];rfl
  have hs : (‖z‖ * focal p z⁻¹)^2 - 1 = ‖z‖ ^2 * (focal p z⁻¹^2 - ‖z⁻¹‖^2) := by
    rw [norm_inv, mul_pow, mul_sub, inv_pow, mul_inv_cancel₀ (by positivity)]
  rw [← hu, U, to_plane, he, he, ← mul_add, mul_div_assoc, arcosh]
  change log (‖z‖ * focal p z⁻¹ + √((‖z‖ * focal p z⁻¹)^2 - 1)) = _
  rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0.le, ← mul_add,
    Real.log_mul h0.ne' (by positivity)]
  rfl

lemma ref_decay (hp : -2 < p) : ∃ C > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ,
    DifferentiableAt ℝ (refC p) z ∧ |refC p z - logN z| ≤ C ∧
    ‖fderiv ℝ (refC p) z - fderiv ℝ logN z‖ * ‖z‖^2 ≤ C := by
  have ht := tendsto_inv₀_cobounded (α:=ℂ)
  have hc : Continuous (focal p) := by unfold focal; fun_prop
  have he : ∀ᶠ z : ℂ in cobounded ℂ, refC p z = log ‖z‖ + far p z⁻¹ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0),
      ht.eventually (hc.continuousAt.eventually (lt_mem_nhds (focal_pos hp)))] with z hz h
    exact ref_repr hp (norm_pos_iff.mp hz) h
  obtain ⟨C,hC,hgrad⟩ := grad_inverse_decay (far_smooth hp) he
  let D := |far p 0| + 1
  have hD : |far p 0| < D := lt_add_one _
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [he,hgrad, ht.eventually ((far_smooth hp).continuousAt.abs.eventually
    (gt_mem_nhds hD)), (tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop (E:=ℂ))).eventually
    (eventually_gt_atTop D)] with z he hg hD' hz
  have hm : |refC p z - logN z| ≤ D := by rw [he, logN, add_sub_cancel_left]; exact hD'.le
  have hpz : refC p z ≠ 0 := by
    change D < logN z at hz
    linarith [(abs_le.mp hm).1]
  exact ⟨(((slit_off.harmonic _ hpz).1.differentiableAt (by norm_num)).comp z
    (show DifferentiableAt ℝ (scaleOut p) z by unfold scaleOut; fun_prop)),
    hm.trans (le_max_right _ _),hg.trans (le_max_left _ _)⟩

lemma ref_two : refC 2 = slitGreen := by
  ext z
  norm_num [refC, scaleOut, midpoint, ratio]

variable {f : ℂ → ℝ} {e : ℂ} {C : ℝ}

lemma dir_bound (h : ‖fderiv ℝ f z - fderiv ℝ logN z‖ * ‖z‖^2 ≤ C) (he : ‖e‖ ≤ 1) :
    |ed e f z - ed e logN z| * ‖z‖^2 ≤ C := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ f z - fderiv ℝ logN z).le_opNorm e).trans
    (mul_le_of_le_one_right (norm_nonneg _) he)

lemma dir_log (hz : 0 < ‖z‖) (e : ℂ) :
    ed e logN z * ‖z‖^2 = z.re * e.re + z.im * e.im := by
  have hh : HasGradientAt logN ((‖z‖^2)⁻¹ • z) z := by
    unfold logN
    simpa only [sub_zero] using grad_log_rad (z:=z) 0 (by simpa using hz)
  rw [ed, ← inner_gradient_left, hh.gradient, real_inner_smul_left]
  simp
  field_simp

lemma dir_log_bd (hz : 0 < ‖z‖) (he : ‖e‖ ≤ 1) : |ed e logN z| * ‖z‖ ≤ 1 := by
  have hh : HasGradientAt logN ((‖z‖^2)⁻¹ • z) z := by
    unfold logN
    simpa only [sub_zero] using grad_log_rad (z:=z) 0 (by simpa using hz)
  rw [ed, ← inner_gradient_left, hh.gradient]
  refine (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) he)) hz.le).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact le_of_eq (by field_simp)

def pr : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

@[simp] lemma pr_apply (z : ℂ) : pr z = (z.re:ℂ) := rfl
lemma pr_norm (z : ℂ) : ‖pr z‖ = |z.re| := by rw [pr_apply,Complex.norm_real,Real.norm_eq_abs]

lemma pr_log (h : 1 ≤ |z.re|) (he : ‖e‖ ≤ 1) :
    |ed (pr e) logN (pr z) - ed e logN z| * ‖z‖^2 ≤ z.im^2 + |z.im| := by
  have hz : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (h.trans (Complex.abs_re_le_norm _))
  have hz' : 0 < ‖pr z‖ := by rw [pr_norm]; linarith
  have hu := dir_log hz' (pr e)
  have he' := dir_log_bd hz' (e:=pr e) (by rw [pr_norm]; exact (Complex.abs_re_le_norm _).trans he)
  have hh := (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ ‖pr z‖ by rwa [pr_norm])).trans he'
  have heq : ‖z‖^2 = ‖pr z‖^2 + z.im ^2 := by rw [pr_norm, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← abs_of_nonneg (sq_nonneg ‖z‖), ← abs_mul, sub_mul, dir_log hz, heq, mul_add, hu]
  simp only [pr_apply,Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, add_sub_add_left_eq_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg z.im)]
    exact mul_le_of_le_one_left (sq_nonneg _) hh
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_im_le_norm _).trans he)

end Flux
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

lemma off_seam (hb : Balanced q r) {u : ℝ → ℝ} (hu : Continuous u) :
    ∀ᵐ z : ℂ, 0 < green q r z → green q r z ≠ u z.re := by
  let H := fun x => exp ((q.natDegree:ℝ)*u x + log (r^q.natDegree))
  have hm : ∀ᵐ w : ℝ × ℝ, sample q w.1 w.2 ≠ H w.1 := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · have hs : Continuous (fun w : ℝ × ℝ => sample q w.1 w.2) :=
        (q.continuous.comp (by unfold xy; fun_prop)).norm
      have hH : Continuous H := by unfold H; fun_prop
      exact (measurableSet_eq_fun hs.measurable (hH.comp continuous_fst).measurable).compl
    · filter_upwards with x
      rw [ae_iff]
      simpa only [ne_eq,not_not] using (sample_finite hb.degree x (H x)).measure_zero volume
  filter_upwards [Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hm] with z hz
  intro hg he
  simp only [Complex.measurableEquivRealProd_apply, sample, to_plane, H, ← he] at hz
  have hn : (q.natDegree:ℝ) ≠ 0 := by exact_mod_cast hb.degree
  have ht : r^q.natDegree < ‖q.eval z‖ := lt_of_not_ge (fun h => hg.ne' (green_zero h))
  apply hz
  rw [green, max_eq_right ht.le, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_add_cancel,
    exp_log ((pow_pos hb.radius _).trans ht)]

lemma lower_geometry {C g : ℝ} (hC : 0 < C) (hR : 2*C+1 ≤ ‖z‖) (h1 : 3 ≤ g)
    (h2 : |g - logN z| * ‖z‖^2 ≤ C) (h3 : g < b z.re) :
    3 < |z.re| ∧ ‖z‖ ≤ 2*|z.re| ∧ z.im^2 ≤ 2*C ∧ |z.im| ≤ C+1 ∧
    |g-b z.re| * ‖z‖^2 ≤ C := by
  have hz : 1 ≤ ‖z‖ := by linarith
  have hx := b_small (show 0 < b z.re by linarith)
  have hx' : 3 < |z.re| := by linarith [Real.add_one_le_exp (b z.re)]
  have hp := (exp_pos (b z.re)).trans_le hx
  have hl := (le_log_iff_exp_le hp).mpr hx
  have hr := Complex.abs_re_le_norm z
  have hk := log_le_log hp hr
  have ha : (log ‖z‖ - g) * ‖z‖^2 ≤ C := by
    rw [show log ‖z‖ - g = -(g - logN z) by unfold logN; ring]
    exact (mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)).trans h2
  have he : (‖z‖-|z.re|)*‖z‖ ≤ C := by
    have ht := (le_div_iff₀ (zero_lt_one.trans_le hz)).mp
      (log_tangent hp (zero_lt_one.trans_le hz))
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg z),
      mul_le_mul_of_nonneg_right (h3.le.trans hl) (sq_nonneg ‖z‖)]
  have hi : z.im^2 ≤ 2*C := by
    have hs : ‖z‖^2 = |z.re|^2 + z.im^2 := by rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [sq_nonneg (‖z‖-|z.re|)]
  refine ⟨hx', ?_, hi, ?_, ?_⟩
  · linarith [le_mul_of_one_le_right (sub_nonneg.mpr hr) hz]
  · nlinarith [sq_nonneg (|z.im|-1), sq_abs z.im]
  · rw [abs_of_neg (sub_neg.mpr h3)]
    exact (mul_le_mul_of_nonneg_right (by linarith : -(g-b z.re) ≤ log ‖z‖ - g)
      (sq_nonneg _)).trans ha

def axis (p : ℝ) : ℂ → ℝ := refC p ∘ pr

lemma b_axis (z : ℂ) : b z.re = axis 2 z := by
  rw [axis, Function.comp_apply, ref_two, b, G, xy_zero, pr_apply]

lemma u_axis (hp : -2 < p) (z : ℂ) : U p z.re 0 = axis p z := by
  rw [U_is_slit hp, xy_zero]; rfl

lemma axis_decay {C D : ℝ} (h : 3 < |z.re|) (hR : ‖z‖ ≤ 2*|z.re|)
    (hi : z.im^2 ≤ 2*C) (hi' : |z.im| ≤ C+1)
    (hd : DifferentiableAt ℝ (refC p) (pr z))
    (hf : ‖fderiv ℝ (refC p) (pr z) - fderiv ℝ logN (pr z)‖ * ‖pr z‖^2 ≤ D)
    {e : ℂ} (he : ‖e‖ ≤ 1) :
    |ed e (axis p) z - ed e logN z| * ‖z‖^2 ≤ 4*D + 3*C + 1 := by
  have hh := pr_log (by linarith : 1 ≤ |z.re|) he
  have hp : ‖pr e‖ ≤ 1 := by rw [pr_norm]; exact (Complex.abs_re_le_norm e).trans he
  have ha : ed e (axis p) z = ed (pr e) (refC p) (pr z) := by
    rw [ed, axis, fderiv_comp _ hd pr.differentiableAt,pr.hasFDerivAt.fderiv]; rfl
  have ht := dir_bound hf hp
  have hsq : ‖z‖^2 ≤ 4*‖pr z‖^2 := by
    rw [pr_norm]
    nlinarith [pow_le_pow_left₀ (norm_nonneg z) hR 2]
  rw [ha]
  have hu := abs_sub_le (ed (pr e) (refC p) (pr z)) (ed (pr e) logN (pr z)) (ed e logN z)
  have hv := mul_le_mul_of_nonneg_left hsq (abs_nonneg (ed (pr e) (refC p) (pr z) - ed (pr e) logN (pr z)))
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg ‖z‖)]

end Flux
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

lemma derivative_size {R u v C : ℝ} (hR : 1 ≤ R) (hv : |v| * R ≤ 1) (h : |u-v| * R^2 ≤ C) :
    |u| * R ≤ C + 1 := by
  have h0 := zero_le_one.trans hR
  have hc := mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith) (abs_nonneg (u-v))
  have hk := abs_sub_le u v 0
  simp only [sub_zero] at hk
  linarith [mul_le_mul_of_nonneg_right hk h0]

lemma deriv_shift {u v w R A B : ℝ} (ha : |u-v| *R^2 ≤ A) (hb : |w-v| *R^2 ≤ B) :
    |u-w| *R^2 ≤ A+B := by
  rw [abs_sub_comm w v] at hb
  linarith [mul_le_mul_of_nonneg_right (abs_sub_le u v w) (sq_nonneg R)]

lemma quot_err {R g a b dg da db dt L A B C D E : ℝ}
    (hR : 1 ≤ R) (hb : 1 ≤ b) (ha : |a/b| ≤ A)
    (hg : |g-b| * R^2 ≤ B) (h1 : |dg-L| * R^2 ≤ C) (h2 : |da-L| * R^2 ≤ D)
    (h3 : |db-L| * R^2 ≤ E) (h4 : |L| * R ≤ 1)
    (he : b*dt + (g*a/b)*db = g*da + a*dg) :
    |dt-L| * R^2 ≤ D + (B*(D+1) + A*(C+E) + B*A*(E+1)) := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have h0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hj : 0 ≤ B := le_trans (by positivity) hg
  have hg' : |(g-b)/b| * R^2 ≤ B := by
    rw [abs_div, abs_of_pos hb']
    exact (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hb) (sq_nonneg _)).trans hg
  have hda := (le_mul_of_one_le_right (abs_nonneg _) hR).trans (derivative_size hR h4 h2)
  have hdb := (le_mul_of_one_le_right (abs_nonneg _) hR).trans (derivative_size hR h4 h3)
  have hdg := deriv_shift h1 h3
  have h5 : dt-da = ((g-b)/b) * da + (a/b) * (dg-db) - ((g-b)/b)*(a/b)*db := by
    field_simp at he ⊢
    linear_combination he
  have he' : |dt-da| *R^2 ≤ B*(D+1) + A*(C+E) + B*A*(E+1) := by
    rw [h5]
    refine le_trans (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add_left (abs_add_le _ _) _)) (sq_nonneg _)) ?_
    rw [add_mul,add_mul,abs_mul,abs_mul,abs_mul,abs_mul]
    have hda' := mul_le_mul hg' hda (abs_nonneg _) hj
    have hdb' := mul_le_mul (mul_le_mul hg' ha (abs_nonneg _) hj) hdb (abs_nonneg _) (mul_nonneg hj h0)
    have hdg' := mul_le_mul ha hdg (by positivity) h0
    linarith
  linarith [mul_le_mul_of_nonneg_right (abs_sub_le dt da L) (sq_nonneg R)]

lemma left_err {g a b : ℂ → ℝ} (hg : DifferentiableAt ℝ g z)
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (hb' : b z ≠ 0) (e : ℂ) :
    b z * ed e (g*a/b) z + (g z * a z / b z) * ed e b z =
    g z * ed e a z + a z * ed e g z := by
  have he : b * (g*a/b) =ᶠ[𝓝 z] g*a := by
    filter_upwards [hb.continuousAt.eventually_ne hb'] with w hw
    simp only [Pi.mul_apply, Pi.div_apply, mul_div_cancel₀ _ hw]
  have h : ed e (b * (g*a/b)) z = ed e (g*a) z := by rw [ed,ed,he.fderiv_eq]
  rw [ed_product e hb (show DifferentiableAt ℝ (g*a/b) z by
    rw [div_eq_mul_inv]; exact (hg.mul ha).mul (hb.inv hb')),ed_product e hg ha] at h
  exact h

lemma tail_norm {P : ℂ → Prop} (h : ∀ᶠ z : ℂ in cobounded ℂ, P z) :
    ∃ B : ℝ, ∀ z : ℂ, B < ‖z‖ → P z := by
  have hb : IsBounded {z : ℂ | P z}ᶜ := by
    rw [isBounded_def, compl_compl]; exact h
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  exact ⟨B, fun z hz => by by_contra ht; exact (hB z ht).not_gt hz⟩

lemma tail_green (hb : Balanced q r) : Tendsto (green q r) (cobounded ℂ) atTop := by
  obtain ⟨C,_,h⟩ := hb.green_decay
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [h, tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop (E:=ℂ))).eventually
      (eventually_ge_atTop (A+C))] with z hz hz' hA
  change A + C ≤ log ‖z‖ at hA
  have hu := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hz' (n:=2))).trans hz
  linarith [(abs_le.mp hu).1]

lemma lower_decay (hb : Balanced q r) (hp : -2 < p) :
    ∃ K > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ, green q r z < b z.re →
    ∀ e : ℂ, ‖e‖ ≤ 1 → |ed e (trialC q r p) z - ed e logN z| * ‖z‖^2 ≤ K := by
  obtain ⟨B,hB,hbnd⟩ := hb.green_decay
  obtain ⟨C,hC,hc⟩ := hb.green_grad
  obtain ⟨M,hM,hm⟩ := ref_decay hp
  obtain ⟨N,hN,hn⟩ := ref_decay (show (-2:ℝ) < 2 by norm_num)
  obtain ⟨T,hT⟩ := tail_norm (hm.and hn)
  let A := 1 + (M+N)
  let D := 4*M + 3*B + 1
  let E := 4*N + 3*B + 1
  let K := D + (B*(D+1) + A*(C+E) + B*A*(E+1))
  have hd : 0 < D := by unfold D; positivity
  have he : 0 < E := by unfold E; positivity
  have ha : 0 < A := by unfold A; positivity
  have hK : D ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,hd.trans_le hK,?_⟩
  filter_upwards [hbnd,hc,(tail_green hb).eventually (eventually_ge_atTop 3),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2*B+1)),
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (2*T))] with z h1 h2 hg hR ht
  intro hl e hle
  obtain ⟨hx,hx',hi,hi',hgb⟩ := lower_geometry hB hR hg h1 hl
  obtain ⟨⟨hf,hf',hf''⟩,⟨hb0,hb0',hb0''⟩⟩ := hT (pr z) (by rw [pr_norm]; linarith)
  have hdy := axis_decay hx hx' hi hi' hf hf'' hle
  have hdb := axis_decay hx hx' hi hi' hb0 hb0'' hle
  have hdc := dir_bound h2 hle
  have hr : 1 ≤ ‖z‖ := by linarith
  have hbl : 1 ≤ axis 2 z := by rw [← b_axis]; linarith
  have hbl' := zero_lt_one.trans_le hbl
  have hq : |axis p z / axis 2 z| ≤ A := by
    have hu : |axis p z - axis 2 z| ≤ M+N :=
      (abs_sub_le (refC p (pr z)) (logN (pr z)) (refC 2 (pr z))).trans
        (add_le_add hf' (by rwa [abs_sub_comm]))
    rw [abs_div, abs_of_pos hbl', div_le_iff₀ hbl']
    unfold A
    rw [add_mul, one_mul]
    have h := abs_sub_le (axis p z) (axis 2 z) 0
    rw [sub_zero, sub_zero, abs_of_pos hbl'] at h
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ M+N) hbl]
  have hev : ∀ᶠ w : ℂ in 𝓝 z, green q r w < b w.re :=
    (green_continuous q hb.radius).continuousAt.eventually_lt
      (b_continuous.comp Complex.continuous_re).continuousAt hl
  by_cases hx2 : z.re < -2
  · have heq : trialC q r p =ᶠ[𝓝 z] (green q r * axis p / axis 2) := by
      filter_upwards [hev, Complex.continuous_re.continuousAt.eventually
        (gt_mem_nhds hx2)] with w hw hw'
      rw [trialC, F, if_neg (not_le.mpr hw), if_pos hw', u_axis hp, b_axis]
      rfl
    have hdg := ((green_off hb.radius).harmonic z (by linarith)).1.differentiableAt (by norm_num)
    have hleft := left_err hdg (hf.comp z pr.differentiableAt) (hb0.comp z pr.differentiableAt) hbl'.ne' e
    rw [b_axis] at hgb
    have heq' : ed e (trialC q r p) z = ed e (green q r * axis p / axis 2) z :=
      congrArg (fun L : ℂ →L[ℝ] ℝ => L e) heq.fderiv_eq
    rw [heq']
    exact quot_err hr hbl hq hgb hdc hdy hdb (dir_log_bd (zero_lt_one.trans_le hr) hle) hleft
  · have hx2' : -2 < z.re := by
      exact lt_of_le_of_ne (not_lt.mp hx2) (by intro h; rw [← h] at hx; norm_num at hx)
    have heq : trialC q r p =ᶠ[𝓝 z] axis p := by
      filter_upwards [hev, Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds hx2')] with w hw hw'
      rw [trialC, F, if_neg (not_le.mpr hw), if_neg (not_lt.mpr hw'.le), u_axis hp]
    have heq' : ed e (trialC q r p) z = ed e (axis p) z :=
      congrArg (fun L : ℂ →L[ℝ] ℝ => L e) heq.fderiv_eq
    rw [heq']
    exact hdy.trans hK

end Flux
end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ENNReal
namespace Split509
namespace Flux
open Weak
variable {q : ℂ[X]} {r p : ℝ} {z : ℂ}

lemma high_scalar {C M D R u v x y a t : ℝ} (hR : 1 ≤ R) (hD : 0 < D) (hM : 0 < M)
    (hu : |u-v| * R^2 ≤ C) (hv : |v| * R ≤ 1) (hx : |x| ≤ M * t^2)
    (hy : |y-1| ≤ M * t) (ha : |a| ≤ 1) (ht : 0 < t) (ht' : t * R ≤ D) :
    |x*a+y*u-v| * R^2 ≤ M * D^2 + M * D * (C+1) + C := by
  have hr := zero_le_one.trans hR
  have h1 := (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg x) ha).trans hx)
    (sq_nonneg R))
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht.le hr) ht' 2) hM.le
  have h3 := mul_le_mul_of_nonneg_right hy hr
  have h4 := mul_le_mul_of_nonneg_left ht' hM.le
  have h5 := mul_le_mul (show |y-1| * R ≤ M*D by linarith) (derivative_size hR hv hu)
    (mul_nonneg (abs_nonneg _) hr) (mul_nonneg hM.le hD.le)
  rw [show x*a+y*u-v = x*a+(y-1)*u+(u-v) by ring]
  refine le_trans (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add_left (abs_add_le _ _) _)) (sq_nonneg _)) ?_
  rw [abs_mul, abs_mul]
  linarith

lemma upper_decay (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2) :
    ∃ K > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ, b z.re < green q r z →
    ∀ e : ℂ, ‖e‖ ≤ 1 → |ed e (trialC q r p) z - ed e logN z| * ‖z‖^2 ≤ K := by
  obtain ⟨B,hB,hbnd⟩ := hb.green_decay
  obtain ⟨C,hC,hc⟩ := hb.green_grad
  obtain ⟨M,hM,T,hm⟩ := Chart.high_tail hp hp'
  refine ⟨M * exp B ^ 2 + M * exp B * (C+1) + C, by positivity,?_⟩
  filter_upwards [hbnd,hc,(tail_green hb).eventually (eventually_ge_atTop T),
    (tail_green hb).eventually (eventually_gt_atTop 0),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z h1 h2 hg hg' hR
  intro hl e hle
  obtain ⟨hd,hx,hs⟩ := hm hg hl.le
  have hev : ∀ᶠ w : ℂ in 𝓝 z, b w.re < green q r w :=
    (b_continuous.comp Complex.continuous_re).continuousAt.eventually_lt
      (green_continuous q hb.radius).continuousAt hl
  have heq : trialC q r p =ᶠ[𝓝 z] atGraph (green q r) (Chart.high p) := by
    filter_upwards [hev] with w hw
    exact Chart.F_high hp hp' hw.le
  have hdir : ed e (trialC q r p) z = ed e (atGraph (green q r) (Chart.high p)) z :=
    congrArg (fun L : ℂ →L[ℝ] ℝ => L e) heq.fderiv_eq
  have hdg := ((green_off hb.radius).harmonic z hg'.ne').1.differentiableAt (by norm_num)
  rw [hdir, ed_graph_diff e hd hdg]
  have hpos := zero_lt_one.trans_le hR
  refine high_scalar hR (exp_pos _) hM (dir_bound h2 hle) (dir_log_bd hpos hle) hx hs
    ((Complex.abs_re_le_norm _).trans hle) (exp_pos _) ?_
  have h := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR (n:=2))).trans h1
  have hl' : -green q r z + log ‖z‖ ≤ B := by linarith [(abs_le.mp h).1]
  simpa only [exp_add,exp_log hpos] using exp_le_exp.mpr hl'

lemma trial_decay (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2) :
    ∃ K > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ, green q r z ≠ b z.re →
    ∀ e : ℂ, ‖e‖ ≤ 1 → |ed e (trialC q r p) z - ed e logN z| * ‖z‖^2 ≤ K := by
  obtain ⟨K,hK,hk⟩ := upper_decay hb hp hp'
  obtain ⟨L,_,hl⟩ := lower_decay hb hp
  refine ⟨max K L,hK.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hk,hl] with z h1 h2
  intro hz e he
  rcases hz.lt_or_gt with h|h
  · exact (h2 h e he).trans (le_max_right _ _)
  · exact (h1 h e he).trans (le_max_left _ _)

lemma square_scalar {C D R u v a : ℝ} (hR : 1 ≤ R) (ha : |a| * R ≤ 1)
    (hu : |u-a| * R^2 ≤ C) (hv : |v-a| * R^2 ≤ D) :
    |u^2-v^2| * R^3 ≤ (C+D) * (C+D+2) := by
  have hr := zero_le_one.trans hR
  have hh : |u+v| * R ≤ C+D+2 := by
    linarith [mul_le_mul_of_nonneg_right (abs_add_le u v) hr, derivative_size hR ha hu,
      derivative_size hR ha hv]
  have hd := deriv_shift hu hv
  have h := mul_le_mul hd hh (by positivity) (le_trans (by positivity) hd)
  rw [show u^2-v^2 = (u-v)*(u+v) by ring, abs_mul]
  linarith

theorem energy_decay (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2) :
    ∃ C > (0:ℝ), ∀ᶠ z : ℂ in cobounded ℂ, green q r z ≠ b z.re →
    |‖∇ (trialC q r p) z‖ ^ 2 - ‖∇ (refC p) z‖ ^ 2| * ‖z‖ ^ 3 ≤ C := by
  obtain ⟨K,hK,hk⟩ := trial_decay hb hp hp'
  obtain ⟨L,hL,hl⟩ := ref_decay hp
  refine ⟨2 * ((K+L) * (K+L+2)), by positivity,?_⟩
  filter_upwards [hk,hl,tendsto_norm_cobounded_atTop.eventually
    (eventually_ge_atTop 1)] with z h1 h2 hR
  intro hz
  have h (e : ℂ) (he : ‖e‖ ≤ 1) :=
    square_scalar hR (dir_log_bd (zero_lt_one.trans_le hR) he) (h1 hz e he)
      (dir_bound h2.2.2 he)
  rw [norm_ed, norm_ed, add_sub_add_comm]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans (by
    rw [add_mul,two_mul]; exact add_le_add (h 1 (by simp)) (h Complex.I (by simp)))

lemma integrable_inf {C R a : ℝ} (hR : 1 ≤ R) (ha : |a| * R^3 ≤ C) :
    |a| ≤ 8*C * (1+R^2)^(-(3:ℝ)/2) := by
  have hr := zero_lt_one.trans_le hR
  have hh : (1+R^2)^((3:ℝ)/2) ≤ (2*R)^3 := by
    refine le_trans (rpow_le_rpow (by positivity) (show 1+R^2 ≤ (2*R)^2 by nlinarith)
      (by norm_num : (0:ℝ) ≤ 3/2)) ?_
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(2:ℕ):ℝ)*(3/2) = 3 by norm_num,
      show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (by linarith)

end Flux
open Flux
variable {q : ℂ[X]} {r p : ℝ}

theorem Balanced.energy_diff_int (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) :
    Integrable (fun z : ℂ => ‖∇ (trialC q r p) z‖ ^ 2 - ‖∇ (refC p) z‖ ^ 2) := by
  obtain ⟨C,_,h⟩ := energy_decay hb hp hp'
  obtain ⟨T,hT⟩ := tail_norm (h.and (((tail_green hb).eventually (eventually_gt_atTop 0)).and
    (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1))))
  have hloc := (local_grad_sq_integrable (hb.trial_local hp hp' hs) T).sub (ref_int hp hp' T)
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0:ℂ) T)]
  refine IntegrableOn.union hloc ?_
  have hi : Integrable (fun z : ℂ => (1 + ‖z‖^2)^(-(3:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [Complex.finrank_real_complex];norm_num)
  refine ((hi.const_mul (8*C)).integrableOn (s:=(closedBall (0:ℂ) T)ᶜ)).mono' ?_ ?_
  · exact (((meas_grad _).norm.pow_const 2).sub ((meas_grad _).norm.pow_const 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,
    ae_restrict_of_ae (off_seam hb b_continuous)] with z hz hne
  have ht : T < ‖z‖ := by simpa [mem_closedBall] using hz
  obtain ⟨hv,hg,hR⟩ := hT z ht
  rw [Real.norm_eq_abs]
  exact integrable_inf hR (hv (hne hg))

end Split509
end


section
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped Gradient NNReal ENNReal
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}

variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}
variable {E E₁ E₂ : Set ℂ} {f : ℂ → ℝ} {z : ℂ}

def energyGap (q : ℂ[X]) (r p : ℝ) (z : ℂ) :=
  ‖∇ (trialC q r p) z‖ ^ 2 - ‖∇ (refC p) z‖ ^ 2

def EnergyComparison : Prop :=
  ∀ {q : ℂ[X]} {r p : ℝ}, Balanced q r → -2 < p → p < 2 → StarInput (profile q r) p →
    Integrable (energyGap q r p) ∧ (∫ z, energyGap q r p z) ≤ 0

lemma Balanced.gap_eq (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p) (T : ℝ) :
    (∫ z in closedBall 0 T, energyGap q r p z) =
    pairing (trial (profile q r) p) (trial (profile q r) p) T - pairing (U p) (U p) T := by
  have hl := hb.trial_local hp hp' hs
  have hu : planeOf (trialC q r p) = trial (profile q r) p := by
    ext x y;simp [planeOf,trialC,trial,profile]
  rw [←hu, local_energy_eq hl,ref_energy_eq hp]
  exact integral_sub (local_grad_sq_integrable hl T) (ref_int hp hp' T)

lemma Balanced.trial_comparison (hb : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p)
    (hi : Integrable (energyGap q r p)) (he : (∫ z, energyGap q r p z) ≤ 0)
    (hd : 0 < d) :
    ∀ᶠ T in atTop, pairing (trial (profile q r) p) (trial (profile q r) p) T ≤ 2*π*(log T - log (ratio p) + d) := by
  have hm (T : ℝ) : MeasurableSet (closedBall (0:ℂ) T) := measurableSet_closedBall
  have hmono : Monotone (fun T => closedBall (0:ℂ) T) := fun _ _ hab => closedBall_subset_closedBall hab
  have hu : ⋃ T, closedBall (0:ℂ) T = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.mpr ?_
    exact ⟨‖z‖,by rw [Metric.mem_closedBall,dist_zero_right]⟩
  have ht := tendsto_setIntegral_of_monotone hm hmono (hi.integrableOn (s := ⋃ T, closedBall (0:ℂ) T))
  rw [hu,setIntegral_univ] at ht
  have hh := (ht.add (slit_limit hp hp')).eventually_lt_const
    ((show (∫ z, energyGap q r p z) + 0 ≤ 0 by simpa using he).trans_lt
      (show 0 < 2 * π * d by positivity))
  filter_upwards [hh] with T ht'
  rw [hb.gap_eq hp hp' hs,referenceEnergy] at ht'
  linarith

variable {o w : ℂ}
theorem direct_side_bound (H : EnergyComparison) (hm : q.Monic) (hn : q.natDegree ≠ 0)
    (hr : 0 < r) (hw : ‖w‖ = r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile (pulled q o w) r) p)
    (hb : Balanced (pulled q o w) r) :
    cap (side q r o w p) ≤ r * ratio p := by
  have hw' : 0 < ‖w‖ := hw.symm ▸ hr
  have hw0 := norm_pos_iff.mp hw'
  have ha : 0 < ratio p := by unfold ratio;linarith
  refine le_trans (cap_upper_local (side_compact hn r o w p) o w hw' ha ?_) (by rw [hw])
  intro d hd
  let v := trialC (pulled q o w) r p
  let P := fun z : ℂ => log ‖z‖ - log (ratio p) - d ≤ v z
  have hbd : IsBounded {z | P z}ᶜ := by
    rw [isBounded_def, compl_compl]
    exact trial_lower_at_infinity hm hn hr o hw hp hp' hd
  obtain ⟨B,hB⟩ := hbd.exists_norm_le
  have hl := hb.trial_local hp hp' hs
  have hu : planeOf v = trial (profile (pulled q o w) r) p := by
    ext x y;simp [v,planeOf,trialC,trial,profile]
  refine ⟨v,B+1,hl,?_,?_,?_⟩
  · intro z hz
    have hx : ((z-o)/w).re ≤ p := hz.2
    have hz' := (pulled_body (q:=q) (r:=r) (z:=z) (o:=o) hw0).mpr hz.1
    unfold v trialC
    rw [green_zero hz',transplant_zero hp hx]
    exact hd.le
  · intro z hz
    by_contra ht'
    exact (hB z ht').not_gt (by linarith)

  · rw [hu]
    obtain ⟨hi,he⟩ := H hb hp hp' hs
    exact (hb.trial_comparison hp hp' hs hi he hd).frequently

theorem split_of_energy (H : EnergyComparison) : BodySplit := by
  intro q r hm hn hr
  rcases normalized_split hm hn hr with hd | ⟨o,w,p,hw,hp,hp',h₁,h₂,hl,hh⟩
  · exact Or.inl hd
  right
  have hw' : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hr : 0 < ‖w‖)
  have hL := direct_side_bound H hm hn hr hw hp hp' hl h₁
  have hR := direct_side_bound H hm hn hr ((norm_neg w).trans hw)
    (by linarith : -2 < -p) (by linarith) hh h₂
  unfold ratio at hL hR
  have hu := union_sides q r o w p
  have hc := cap_body hm hn hr
  have na : (side q r o w p).Nonempty := by
    by_contra! h
    rw [h,empty_union] at hu
    rw [← hu,hc] at hR
    nlinarith
  have nb : (side q r o (-w) (-p)).Nonempty := by
    by_contra! h
    rw [h,union_empty] at hu
    rw [← hu,hc] at hL
    nlinarith
  have ca := side_compact hn r o w p
  have cb := side_compact hn r o (-w) (-p)
  have sep : Disjoint (closedConvexHull ℝ (side q r o w p))
      (closedConvexHull ℝ (side q r o (-w) (-p))) := by
    have hgap := fun z hz => strict_cut (z := z) hn hr hw' hl hz
    refine disjoint_left.mpr fun z ha hb => ?_
    have h₁ := hull_strict ca na (o := o) (w := w) (p := p)
      (fun u h => lt_of_le_of_ne h.2 (hgap u h.1)) z ha
    have h₂ := hull_strict cb nb (o := o) (w := -w) (p := -p)
      (fun u h => lt_of_le_of_ne h.2 (by rw [coord_neg,ne_eq,neg_inj]; exact hgap u h.1)) z hb
    rw [coord_neg] at h₂
    linarith
  refine ⟨⟨_,_⟩,⟨na,nb,ca,cb,sep.mono subset_closedConvexHull
    subset_closedConvexHull,hu⟩,sep,?_⟩
  change cap (side q r o w p) + cap (side q r o (-w) (-p)) ≤ r
  linarith

end Split509
end

theorem OMA.solution : OMA.R_Erdos509_erdos_509_R4.H2 := by
  dsimp only [OMA.R_Erdos509_erdos_509_R4.H2]
  intro h q r hm hn hr
  have comparison : Split509.EnergyComparison := by
    intro q r p hb hp hp' hs
    exact ⟨hb.energy_diff_int hp hp' hs,
      h q r p hb.degree hb.radius hb.leading hb.vanishing hp hp' hs.positive hs.maximum⟩
  rcases Split509.split_of_energy comparison q r hm hn hr with disk | ⟨⟨A, B⟩, hs, sep, cost⟩
  · exact Or.inl disk
  · exact Or.inr ⟨A, B, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      hs.2.2.2.2.2, sep, cost⟩
