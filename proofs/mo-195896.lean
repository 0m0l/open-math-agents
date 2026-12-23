/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement: Alex Strick van Linschoten (@strickvl, dbd57404cf28d6236c15e4fc03ea4a1d88bed74c).
Original problem: David, https://mathoverflow.net/questions/195896.
Proof adapted from @xor2k, lefttosolve2/open-math-agents PR #182385.
PR commit credit: Michael Siebert (@xor2k).
Source: https://github.com/xor2k/open-math-agents/blob/e0e997bd5b0be79864d90c9b10593cc0d5370f60/proofs/mo-195896.lean
Source commit: e0e997bd5b0be79864d90c9b10593cc0d5370f60
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_mo_195896
import Mathlib

namespace OMA.MO195896

open Set Filter MeasureTheory Function OMA.S_mo_195896
open scoped ENNReal Topology

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}

/-- The conditional expectations of the tail diameters control all pairs of
conditional expectations in that tail. -/
private theorem condExp_converges [IsFiniteMeasure μ] (hm : G ≤ m)
    {u : ℕ → Ω → ℝ} (hu : ∀ n, Measurable[m] (u n)) {b : Ω → ℝ} (hb : Integrable b μ)
    (hbound : ∀ᵐ x ∂μ, ∀ n, |u n x| ≤ b x)
    (hconv : ∀ᵐ x ∂μ, converges (fun n => u n x)) :
    ∀ᵐ x ∂μ, converges (fun n => μ[u n | G] x) := by
  let d (N : ℕ) (x : Ω) : ℝ := ⨆ p : ℕ × ℕ, |u (N + p.1) x - u (N + p.2) x|
  have hdmeas (N : ℕ) : Measurable[m] (d N) :=
    Measurable.iSup fun p => ((hu _).sub (hu _)).abs
  have hdiam (x : Ω) (hx : ∀ n, |u n x| ≤ b x) (i j : ℕ) :
      |u i x - u j x| ≤ 2 * b x := by
    linarith [abs_sub (u i x) (u j x), hx i, hx j]
  have hupper (x : Ω) (hx : ∀ n, |u n x| ≤ b x) (N : ℕ) :
      BddAbove (range fun p : ℕ × ℕ => |u (N + p.1) x - u (N + p.2) x|) :=
    ⟨2 * b x, by rintro _ ⟨p, rfl⟩; exact hdiam x hx _ _⟩
  have hle (x : Ω) (hx : ∀ n, |u n x| ≤ b x) {N i j : ℕ} (hi : N ≤ i) (hj : N ≤ j) :
      |u i x - u j x| ≤ d N x := by
    simpa [d, Nat.add_sub_of_le hi, Nat.add_sub_of_le hj] using
      le_ciSup (hupper x hx N) (i - N, j - N)
  have hdnonneg : ∀ᵐ x ∂μ, ∀ N, 0 ≤ d N x := by
    filter_upwards [hbound] with x hx N
    exact (abs_nonneg _).trans (hle x hx le_rfl (j := N) le_rfl)
  have hdbound (N : ℕ) : ∀ᵐ x ∂μ, ‖d N x‖ ≤ 2 * b x := by
    filter_upwards [hbound, hdnonneg] with x hx hn
    rw [Real.norm_of_nonneg (hn N)]
    exact ciSup_le fun p => hdiam x hx _ _
  have htwo : Integrable (fun x => 2 * b x) μ := hb.const_mul 2
  have hdint (N : ℕ) : Integrable (d N) μ :=
    htwo.mono' (hdmeas N).aestronglyMeasurable (hdbound N)
  have huint (n : ℕ) : Integrable (u n) μ :=
    hb.mono' (hu n).aestronglyMeasurable (hbound.mono fun x hx => by simpa using hx n)
  have hdlim : ∀ᵐ x ∂μ, Tendsto (fun N => d N x) atTop (𝓝 0) := by
    filter_upwards [hdnonneg, hconv] with x hx hcx
    obtain ⟨a, ha⟩ := hcx
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha.cauchySeq (ε / 2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx n)]
    refine (ciSup_le fun p => ?_).trans_lt (show ε / 2 < ε by linarith)
    simpa [Real.dist_eq] using (hN (n + p.1) (by omega) (n + p.2) (by omega)).le
  let e (N : ℕ) : Ω → ℝ := μ[d N | G]
  let L (x : Ω) : ℝ := ⨅ N, e N x
  have henonneg : ∀ᵐ x ∂μ, ∀ N, 0 ≤ e N x :=
    ae_all_iff.2 fun N => condExp_nonneg (hdnonneg.mono fun _ hx => hx N)
  have hL : ∀ᵐ x ∂μ, 0 ≤ L x ∧ ∀ N, L x ≤ e N x := by
    filter_upwards [henonneg] with x hx
    exact ⟨le_ciInf hx, fun N => ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact hx n⟩ N⟩
  have hLint : Integrable L μ := by
    refine (integrable_condExp (f := d 0) (m := G)).mono' ?_ ?_
    · exact (Measurable.iInf fun N =>
        (stronglyMeasurable_condExp (f := d N) (m := G) (μ := μ)).measurable.mono hm le_rfl
      ).aestronglyMeasurable
    · filter_upwards [hL] with x hx using (Real.norm_of_nonneg hx.1).trans_le (hx.2 0)
  have hLzero : ∀ᵐ x ∂μ, L x = 0 := by
    have hlim : Tendsto (fun N => ∫ x, e N x ∂μ) atTop (𝓝 0) := by
      simpa only [e, integral_condExp hm, integral_zero] using
        (tendsto_integral_of_dominated_convergence (fun x => 2 * b x)
          (fun N => (hdmeas N).aestronglyMeasurable) htwo hdbound hdlim)
    have hnon := hL.mono fun _ hx => hx.1
    have hele (N : ℕ) : ∫ x, L x ∂μ ≤ ∫ x, e N x ∂μ :=
      integral_mono_ae hLint integrable_condExp (hL.mono fun _ hx => hx.2 N)
    exact (integral_eq_zero_iff_of_nonneg_ae hnon hLint).mp
      (le_antisymm (ge_of_tendsto' hlim hele) (integral_nonneg_of_ae hnon))
  have hpair : ∀ᵐ x ∂μ, ∀ N i j, N ≤ i → N ≤ j →
      |μ[u i | G] x - μ[u j | G] x| ≤ e N x := by
    refine ae_all_iff.2 fun N => ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases h : N ≤ i ∧ N ≤ j
    · have hmono : μ[|u i - u j| | G] ≤ᵐ[μ] e N :=
        condExp_mono ((huint i).sub (huint j)).abs (hdint N)
          (hbound.mono fun x hx => hle x hx h.1 h.2)
      filter_upwards [condExp_sub (huint i) (huint j) G,
        abs_condExp_ae_le_condExp_abs (μ := μ) (m := G) (u i - u j), hmono] with x hs ha hb _ _
      exact (congrArg abs hs).ge.trans (ha.trans (hb : _ ≤ e N x))
    · exact Eventually.of_forall fun _ hi hj => (h ⟨hi, hj⟩).elim
  filter_upwards [hLzero, hpair] with x hz hp
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ : ∃ N, e N x < ε := by
    by_contra! h
    have h' : ε ≤ L x := le_ciInf h
    linarith
  exact ⟨N, fun i hi j hj => by simpa only [Real.dist_eq] using (hp N i j hi hj).trans_lt hN⟩

/-- Almost every forward orbit of an ergodic map visits a set of positive measure. -/
private theorem ae_visits [IsFiniteMeasure μ] {S : Ω → Ω} (hS : Ergodic S μ)
    {B : Set Ω} (hB : MeasurableSet[m] B) (hpos : 0 < μ B) :
    ∀ᵐ x ∂μ, ∃ k : ℕ, (S^[k]) x ∈ B := by
  let D := ⋃ k : ℕ, (S^[k]) ⁻¹' B
  have hD : MeasurableSet[m] D := MeasurableSet.iUnion fun k => (hS.measurable.iterate k) hB
  have hsub : S ⁻¹' D ⊆ D := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (show S x ∈ D from hx)
    exact Set.mem_iUnion.2 ⟨k + 1, by simpa [Set.mem_preimage, iterate_succ_apply] using hk⟩
  rcases hS.ae_empty_or_univ_of_preimage_ae_le hD.nullMeasurableSet hsub.eventuallyLE with h | h
  · have hBD : B ⊆ D := fun x hx => Set.mem_iUnion.2 ⟨0, hx⟩
    exact (hpos.not_ge ((measure_mono hBD).trans (ae_eq_empty.1 h).le)).elim
  · filter_upwards [show ∀ᵐ x ∂μ, x ∈ D from eventuallyEq_univ.1 h] with x hx
    exact Set.mem_iUnion.1 hx

/-- The levels record the number of steps since the last visit, including the present. -/
private def pastLevel (S : Ω → Ω) (B : Set Ω) (k : ℕ) : Set Ω :=
  (S^[k]) ⁻¹' B \ ⋃ l : {l : ℕ // l < k}, (S^[l.1]) ⁻¹' B

omit m in
private theorem mem_pastLevel {S : Ω → Ω} {B : Set Ω} {k : ℕ} {x : Ω} :
    x ∈ pastLevel S B k ↔ (S^[k]) x ∈ B ∧ ∀ l < k, (S^[l]) x ∉ B := by
  simp [pastLevel]

omit m in
private theorem measurableSet_pastLevel {S : Ω → Ω} {B : Set Ω}
    (hS : Measurable[G,G] S) (hB : MeasurableSet[G] B) (k : ℕ) :
    MeasurableSet[G] (pastLevel S B k) :=
  ((hS.iterate k) hB).diff (MeasurableSet.iUnion fun l => (hS.iterate l.1) hB)

omit m in
private theorem pastLevel_disjoint (S : Ω → Ω) (B : Set Ω) :
    Pairwise (Disjoint on pastLevel S B) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hxi hxj => ?_
  rw [mem_pastLevel] at hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hxj.2 i h hxi.1
  · exact hxi.2 j h hxj.1

private theorem advance_pastLevel {T : @MeasurableEquiv Ω Ω m m} {B : Set Ω} {k : ℕ} {x : Ω}
    (hx : x ∈ pastLevel T.symm B k) (hTx : T x ∉ B) :
    T x ∈ pastLevel T.symm B (k + 1) := by
  rw [mem_pastLevel] at hx ⊢
  refine ⟨?_, fun l hl => ?_⟩
  · simpa [iterate_succ_apply] using hx.1
  · cases l with
    | zero => exact hTx
    | succ l => simpa [iterate_succ_apply] using hx.2 l (by omega)

private noncomputable def partialSum (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, f ((T^[j]) x)

omit m in
private theorem partialSum_succ (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    partialSum T f (n + 1) x = f x + partialSum T f n (T x) := by
  simp [partialSum, Finset.sum_range_succ', iterate_succ_apply, add_comm]

open scoped Classical in
private noncomputable def stopped (B : Set Ω) (T : Ω → Ω) (f : Ω → ℝ) (U : ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ
  | 0 => 0
  | n + 1 => fun x => if x ∈ B then U (n + 1) x else f x + stopped B T f U n (T x)

private theorem stopped_measurable {B : Set Ω} {T : Ω → Ω} {f : Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hB : MeasurableSet[m] B) (hT : Measurable[m,m] T) (hf : Measurable[m] f)
    (hU : ∀ n, Measurable[m] (U n)) (n : ℕ) : Measurable[m] (stopped B T f U n) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (hU _).ite hB (hf.add (ih.comp hT))

private theorem stopped_integrable {B : Set Ω} {T : Ω → Ω} {f : Ω → ℝ} {U : ℕ → Ω → ℝ}
    (hB : MeasurableSet[m] B) (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    (hU : ∀ n, Integrable (U n) μ) (n : ℕ) : Integrable (stopped B T f U n) μ := by
  classical
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    exact Integrable.piecewise hB (hU (n + 1)).integrableOn
      (hf.add (hT.integrable_comp_of_integrable ih)).integrableOn

private theorem integral_shift {T : @MeasurableEquiv Ω Ω m m} (hT : MeasurePreserving T μ μ)
    {s : Set Ω} (hs : MeasurableSet[m] s) (g : Ω → ℝ) :
    ∫ x in s, g (T x) ∂μ = ∫ y in T.symm ⁻¹' s, g y ∂μ := by
  simpa [Set.preimage_preimage] using (hT.restrict_preimage (T.symm.measurable hs)).integral_comp' g

/-- Stopping on a forecast replaces the remaining raw sum by its conditional forecast
at the time of the visit, leaving all integrals over time-zero events unchanged. -/
private theorem stopped_condExp [IsFiniteMeasure μ] (hm : G ≤ m)
    {T : @MeasurableEquiv Ω Ω m m} (hT : MeasurePreserving T μ μ)
    (hTG : Measurable[G,G] T.symm) {f : Ω → ℝ} (hf : Integrable f μ)
    {B : Set Ω} (hB : MeasurableSet[G] B) (n : ℕ) :
    let U : ℕ → Ω → ℝ := fun k => μ[partialSum T f k | G]
    μ[stopped B T f U n | G] =ᵐ[μ] U n := by
  classical
  let U : ℕ → Ω → ℝ := fun k => μ[partialSum T f k | G]
  let W := stopped B T f U
  change μ[W n | G] =ᵐ[μ] U n
  have hP (k : ℕ) : Integrable (partialSum T f k) μ :=
    integrable_finsetSum _ fun j _ => (hT.iterate j).integrable_comp_of_integrable hf
  have hW (k : ℕ) : Integrable (W k) μ :=
    stopped_integrable (hm _ hB) hT hf (fun _ => integrable_condExp) k
  have heq (k : ℕ) (s : Set Ω) (hs : MeasurableSet[G] s) :
      ∫ x in s, W k x ∂μ = ∫ x in s, partialSum T f k x ∂μ := by
    induction k generalizing s with
    | zero => simp [W, stopped, partialSum]
    | succ k ih =>
      have hI := hs.inter hB
      have hD := hs.diff hB
      have hsplit (g : Ω → ℝ) (hg : Integrable g μ) :
          ∫ x in s, g x ∂μ = (∫ x in s ∩ B, g x ∂μ) + ∫ x in s \ B, g x ∂μ := by
        conv_lhs => rw [← Set.inter_union_sdiff s B]
        exact setIntegral_union (Set.disjoint_left.2 fun _ hx hy => hy.2 hx.2) (hm _ hD) hg.integrableOn hg.integrableOn
      rw [hsplit (W (k + 1)) (hW _), hsplit (partialSum T f (k + 1)) (hP _)]
      congr 1
      · calc
          ∫ x in s ∩ B, W (k + 1) x ∂μ = ∫ x in s ∩ B, U (k + 1) x ∂μ :=
            setIntegral_congr_fun (hm _ hI) fun x hx => by simp [W, stopped, hx.2]
          _ = ∫ x in s ∩ B, partialSum T f (k + 1) x ∂μ := setIntegral_condExp hm (hP _) hI
      · calc
          ∫ x in s \ B, W (k + 1) x ∂μ = ∫ x in s \ B, (f x + W k (T x)) ∂μ :=
            setIntegral_congr_fun (hm _ hD) fun x hx => by simp [W, stopped, hx.2]
          _ = (∫ x in s \ B, f x ∂μ) + ∫ x in T.symm ⁻¹' (s \ B), W k x ∂μ := by
            have hadd : (∫ x in s \ B, (f x + W k (T x)) ∂μ) =
                (∫ x in s \ B, f x ∂μ) + ∫ x in s \ B, W k (T x) ∂μ :=
              integral_add hf.integrableOn (hT.integrable_comp_of_integrable (hW k)).integrableOn
            rw [hadd, integral_shift hT (hm _ hD)]
          _ = (∫ x in s \ B, f x ∂μ) + ∫ x in s \ B, partialSum T f k (T x) ∂μ := by
            rw [ih _ (hTG hD), ← integral_shift hT (hm _ hD)]
          _ = ∫ x in s \ B, partialSum T f (k + 1) x ∂μ := by
            simp_rw [partialSum_succ]
            exact (integral_add hf.integrableOn
              (hT.integrable_comp_of_integrable (hP k)).integrableOn).symm
  exact ae_eq_condExp_of_forall_setIntegral_eq hm (hP n)
    (fun _ _ _ => integrable_condExp.integrableOn)
    (fun s hs _ => (setIntegral_condExp hm (hW n) hs).trans (heq n s hs))
    stronglyMeasurable_condExp.aestronglyMeasurable

omit m in
private theorem stopped_converges_of_hit {B : Set Ω} {T : Ω → Ω} {f : Ω → ℝ}
    {U : ℕ → Ω → ℝ} (hU : ∀ x ∈ B, converges (fun n => U n x))
    (k : ℕ) (x : Ω) (hx : (T^[k]) x ∈ B) : converges (fun n => stopped B T f U n x) := by
  classical
  have onB (y : Ω) (hy : y ∈ B) : converges (fun n => stopped B T f U n y) := by
    obtain ⟨a, ha⟩ := hU y hy
    refine ⟨a, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
    simpa [stopped, hy] using (tendsto_add_atTop_iff_nat 1).2 ha
  induction k generalizing x with
  | zero => exact onB x hx
  | succ k ih =>
    by_cases hxB : x ∈ B
    · exact onB x hxB
    · obtain ⟨a, ha⟩ := ih (T x) (by rwa [iterate_succ_apply] at hx)
      refine ⟨f x + a, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
      simpa [stopped, hxB] using tendsto_const_nhds.add ha

/-- On each past level, rewards before the next visit are dominated by a sum of
translates of disjoint levels. Its integral is bounded by the integral of `|f|`. -/
private theorem stopped_dominated_on_level [IsFiniteMeasure μ]
    {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) {B : Set Ω}
    (hA : ∀ k, MeasurableSet (pastLevel T.symm B k))
    {f : Ω → ℝ} (hf : Measurable f) (hfi : Integrable f μ) {U : ℕ → Ω → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hU : ∀ x ∈ B, ∀ n, |U n x| ≤ C) (k : ℕ) :
    ∃ b : Ω → ℝ, Integrable b μ ∧
      ∀ᵐ x ∂μ, x ∈ pastLevel T.symm B k → ∀ n, |stopped B T f U n x| ≤ b x := by
  classical
  let A := pastLevel T.symm B
  let q (l j : ℕ) (x : Ω) : ℝ≥0∞ := (A (l + j)).indicator (fun y => ‖f y‖ₑ) ((T^[j]) x)
  let Q (l : ℕ) (x : Ω) : ℝ≥0∞ := ∑' j, q l j x
  have hq (l j : ℕ) : Measurable (q l j) :=
    (hf.enorm.indicator (hA _)).comp (hT.measurable.iterate j)
  have hQ (l : ℕ) : Measurable (Q l) := Measurable.tsum fun j => hq l j
  have hshift (j : ℕ) :
      (∫⁻ x, q k j x ∂μ) = ∫⁻ x in A (k + j), ‖f x‖ₑ ∂μ := by
    change (∫⁻ x, (A (k + j)).indicator (fun y => ‖f y‖ₑ) ((T^[j]) x) ∂μ) = _
    rw [(hT.iterate j).lintegral_comp (hf.enorm.indicator (hA _)), lintegral_indicator (hA _)]
  have hQfinite : (∫⁻ x, Q k x ∂μ) ≠ ∞ := by
    change (∫⁻ x, ∑' j, q k j x ∂μ) ≠ ∞
    rw [lintegral_tsum (fun j => (hq k j).aemeasurable)]
    simp_rw [hshift]
    refine ne_top_of_le_ne_top hfi.hasFiniteIntegral.ne ?_
    calc
      (∑' j, ∫⁻ x in A (k + j), ‖f x‖ₑ ∂μ) ≤ ∑' l, ∫⁻ x in A l, ‖f x‖ₑ ∂μ :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun j : ℕ => k + j)
          (fun _ _ h => Nat.add_left_cancel h) _
      _ = ∫⁻ x in ⋃ l, A l, ‖f x‖ₑ ∂μ :=
        (lintegral_iUnion hA (pastLevel_disjoint T.symm B) _).symm
      _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := setLIntegral_le_lintegral _ _
  have hstop (n : ℕ) (x : Ω) (hx : x ∈ B) : |stopped B T f U n x| ≤ C := by
    cases n with
    | zero => simpa [stopped] using hC
    | succ n => simpa [stopped, hx] using hU x hx (n + 1)
  have hbound (n l : ℕ) (x : Ω) (hx : x ∈ A l) :
      |stopped B T f U n x| ≤ C + ∑ j ∈ Finset.range n, (q l j x).toReal := by
    induction n generalizing l x with
    | zero => simpa [stopped] using hC
    | succ n ih =>
      by_cases hxB : x ∈ B
      · exact (hstop _ x hxB).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
          ENNReal.toReal_nonneg))
      · simp only [stopped, if_neg hxB, Finset.sum_range_succ']
        have hq0 : (q l 0 x).toReal = |f x| := by
          simp [q, hx, Real.enorm_eq_ofReal_abs]
        rw [hq0]
        have htail : |stopped B T f U n (T x)| ≤ C +
            ∑ j ∈ Finset.range n, (q l (j + 1) x).toReal := by
          by_cases hTx : T x ∈ B
          · exact (hstop _ _ hTx).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
              ENNReal.toReal_nonneg))
          · have hqstep (j : ℕ) : q (l + 1) j (T x) = q l (j + 1) x := by
              simp [q, iterate_succ_apply, Nat.add_right_comm l 1 j, Nat.add_assoc]
            simpa only [hqstep] using ih (l + 1) (T x) (advance_pastLevel hx hTx)
        linarith [abs_add_le (f x) (stopped B T f U n (T x))]
  refine ⟨fun x => C + (Q k x).toReal,
    (integrable_const C).add (integrable_toReal_of_lintegral_ne_top (hQ k).aemeasurable hQfinite), ?_⟩
  filter_upwards [ae_lt_top (hQ k) hQfinite] with x hx hxA n
  have hsum : (∑ j ∈ Finset.range n, q k j x).toReal ≤ (Q k x).toReal :=
    ENNReal.toReal_mono hx.ne (ENNReal.sum_le_tsum _)
  rw [ENNReal.toReal_sum (fun j _ => ne_top_of_le_ne_top hx.ne (ENNReal.le_tsum j))] at hsum
  exact (hbound n k x hxA).trans (add_le_add_right hsum C)

private theorem convergence_propagates [IsFiniteMeasure μ] (hm : G ≤ m)
    {T : Ω ≃ᵐ Ω} (hTG : Measurable[G,G] T.symm) (hT : Ergodic T μ)
    {f : Ω → ℝ} (hf : Measurable[G] f) (hfi : Integrable f μ) :
    let U : ℕ → Ω → ℝ := fun n => μ[partialSum T f n | G]
    (∃ B : Set Ω, MeasurableSet[G] B ∧ 0 < μ B ∧ ∀ x ∈ B, converges (fun n => U n x)) →
      ∀ᵐ x ∂μ, converges (fun n => U n x) := by
  classical
  let U : ℕ → Ω → ℝ := fun n => μ[partialSum T f n | G]
  change (∃ B : Set Ω, MeasurableSet[G] B ∧ 0 < μ B ∧
    ∀ x ∈ B, converges (fun n => U n x)) → ∀ᵐ x ∂μ, converges (fun n => U n x)
  intro ⟨B, hB, hpos, hconv⟩
  have hUm (n : ℕ) : Measurable[G] (U n) := stronglyMeasurable_condExp.measurable
  let D (c : ℕ) := B ∩ ⋂ n : ℕ, {x | |U n x| ≤ (c : ℝ)}
  have hDm (c : ℕ) : MeasurableSet[G] (D c) :=
    hB.inter (MeasurableSet.iInter fun n =>
      (hUm n) (measurableSet_le measurable_abs measurable_const))
  have hcover : B ⊆ ⋃ c : ℕ, D c := by
    intro x hx
    obtain ⟨a, ha⟩ := hconv x hx
    obtain ⟨C, hC⟩ := ha.cauchySeq.isBounded_range.exists_norm_le
    obtain ⟨c, hc⟩ := exists_nat_ge C
    exact Set.mem_iUnion.2 ⟨c, hx, Set.mem_iInter.2 fun n =>
      (Real.norm_eq_abs _ ▸ hC _ (Set.mem_range_self n)).trans hc⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 0 < μ (D c) := by
    by_contra! h
    have hz : μ (⋃ c, D c) = 0 := measure_iUnion_null_iff.2 fun c => nonpos_iff_eq_zero.1 (h c)
    exact hpos.ne' (measure_mono_null hcover hz)
  let W := stopped (D c) T f U
  let A := pastLevel T.symm (D c)
  have hA (k : ℕ) : MeasurableSet[G] (A k) := measurableSet_pastLevel hTG (hDm c) k
  have hWm (n : ℕ) : Measurable (W n) :=
    stopped_measurable (hm _ (hDm c)) hT.measurable (hf.mono hm le_rfl)
      (fun l => (hUm l).mono hm le_rfl) n
  have hWi (n : ℕ) : Integrable (W n) μ :=
    stopped_integrable (hm _ (hDm c)) hT.toMeasurePreserving hfi (fun _ => integrable_condExp) n
  have hWc : ∀ᵐ x ∂μ, converges (fun n => W n x) := by
    filter_upwards [ae_visits hT (hm _ (hDm c)) hc] with x hx
    obtain ⟨k, hk⟩ := hx
    exact stopped_converges_of_hit (fun y hy => hconv y hy.1) k x hk
  have hlevel (k : ℕ) : ∀ᵐ x ∂μ, x ∈ A k → converges (fun n => U n x) := by
    obtain ⟨b, hb, hbound⟩ := stopped_dominated_on_level hT.toMeasurePreserving
      (fun k => hm _ (hA k)) (hf.mono hm le_rfl) hfi (Nat.cast_nonneg c)
      (fun x hx n => Set.mem_iInter.1 hx.2 n) k
    let z (n : ℕ) := (A k).indicator (W n)
    have hzm (n : ℕ) : Measurable (z n) := (hWm n).indicator (hm _ (hA k))
    have hzb : ∀ᵐ x ∂μ, ∀ n, |z n x| ≤ |b x| := by
      filter_upwards [hbound] with x hx n
      by_cases h : x ∈ A k
      · simpa [z, h] using (hx h n).trans (le_abs_self (b x))
      · simp [z, h]
    have hzc : ∀ᵐ x ∂μ, converges (fun n => z n x) := by
      filter_upwards [hWc] with x hx
      by_cases h : x ∈ A k
      · simpa [z, h] using hx
      · exact ⟨0, by simp [z, h]⟩
    have hEq (n : ℕ) : μ[z n | G] =ᵐ[μ] (A k).indicator (U n) := by
      filter_upwards [condExp_indicator (hWi n) (hA k),
        stopped_condExp hm hT.toMeasurePreserving hTG hfi (hDm c) n] with x hi he
      change μ[z n | G] x = (A k).indicator μ[W n | G] x at hi
      change μ[W n | G] x = U n x at he
      rw [hi]
      by_cases h : x ∈ A k <;> simp [h, he]
    filter_upwards [condExp_converges hm hzm hb.abs hzb hzc, ae_all_iff.2 hEq] with x hx he hxA
    have hall : (fun n => μ[z n | G] x) = fun n => U n x :=
      funext fun n => by simpa [hxA] using he n
    exact hall ▸ hx
  filter_upwards [ae_visits hT.symm (hm _ (hDm c)) hc, ae_all_iff.2 hlevel] with x hx hlevels
  exact hlevels (Nat.find hx)
    (mem_pastLevel.2 ⟨Nat.find_spec hx, fun l hl => Nat.find_min hx hl⟩)

end OMA.MO195896

open MeasureTheory Filter Set OMA.S_mo_195896 OMA.MO195896 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_195896.main := by
  classical
  intro Ω G m μ hμ T f hm hTG hT hf hfi
  let V := forecast μ G T f
  let U : ℕ → Ω → ℝ := fun n => μ[partialSum T f n | G]
  have hshift (x : Ω) : converges (fun n => U n x) ↔ converges (fun n => V n x) :=
    exists_congr fun a => (tendsto_add_atTop_iff_nat 1).symm
  have hfirst : (∃ B : Set Ω, MeasurableSet[G] B ∧ 0 < μ B ∧
      ∀ x ∈ B, converges (fun n => V n x)) → ∀ᵐ x ∂μ, converges (fun n => V n x) := by
    rintro ⟨B, hB, hpos, hc⟩
    have h := convergence_propagates hm hTG hT hf hfi
      ⟨B, hB, hpos, fun x hx => (hshift x).2 (hc x hx)⟩
    exact h.mono fun x hx => (hshift x).1 hx
  refine ⟨hfirst, ?_⟩
  change (∀ᵐ x ∂μ, converges (fun n => f x * V n x)) →
    ∀ᵐ x ∂μ, converges (fun n => V n x)
  intro hprod
  let F : Set Ω := {x | f x ≠ 0}
  by_cases hF : μ F = 0
  · have hfz : ∀ᵐ x ∂μ, f x = 0 := ae_iff.2 hF
    have hall : ∀ᵐ x ∂μ, ∀ j : ℕ, f ((T^[j]) x) = 0 :=
      ae_all_iff.2 fun j => ((hT.toMeasurePreserving.iterate j).quasiMeasurePreserving.tendsto_ae hfz)
    have hz (n : ℕ) : V n =ᵐ[μ] (0 : Ω → ℝ) := by
      have hp : partialSum T f (n + 1) =ᵐ[μ] (0 : Ω → ℝ) := by
        filter_upwards [hall] with x hx
        exact Finset.sum_eq_zero fun j _ => hx j
      change μ[partialSum T f (n + 1) | G] =ᵐ[μ] (0 : Ω → ℝ)
      simpa only [condExp_zero] using (condExp_congr_ae (m := G) hp)
    filter_upwards [ae_all_iff.2 hz] with x hx
    exact ⟨0, by simp [hx]⟩
  · let K : Set Ω := {x | converges (fun n => V n x)}
    have hKm : MeasurableSet[G] K :=
      @StronglyMeasurable.measurableSet_exists_tendsto ℕ Ω ℝ G _ _ atTop _ V _
        (fun _ => stronglyMeasurable_condExp)
    have hFm : MeasurableSet[G] F := (hf (measurableSet_singleton (0 : ℝ))).compl
    have hFK : (F ∩ K : Set Ω) =ᵐ[μ] F := by
      filter_upwards [hprod] with x hx
      apply propext
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      obtain ⟨a, ha⟩ := hx
      refine ⟨(f x)⁻¹ * a, ?_⟩
      have h₀ : f x ≠ 0 := h
      simpa [← mul_assoc, inv_mul_cancel₀ h₀] using
        (tendsto_const_nhds (x := (f x)⁻¹)).mul ha
    exact hfirst ⟨F ∩ K, hFm.inter hKm, by rw [measure_congr hFK]; exact pos_iff_ne_zero.2 hF, fun _ hx => hx.2⟩
