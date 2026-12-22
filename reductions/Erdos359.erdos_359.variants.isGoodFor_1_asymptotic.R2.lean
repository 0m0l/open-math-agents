import FormalConjectures.ErdosProblems.«359»
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! A proper block is an interval of at least two consecutive terms. At cutoff N,
count each such interval whose sum is at most N, including repeated sums.
Dividing by N gives the mean number of representations per integer. Both
hypotheses use this mean divided by log 2. -/

namespace OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2

open Filter Asymptotics

/-- If d log d is asymptotic to an unbounded L, then d is asymptotic to L / log L. -/
private theorem invert_mul_log (d L : ℕ → ℝ) (hd : ∀ k, 0 < d k)
    (hL : Tendsto L atTop atTop)
    (h : (fun k => d k * Real.log (d k)) ~[atTop] L) :
    d ~[atTop] (fun k => L k / Real.log (L k)) := by
  have hprod := h.symm.tendsto_atTop hL
  have hdTop : Tendsto d atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    let B := max b 1
    have hB : 0 ≤ Real.log B := Real.log_nonneg (le_max_right _ _)
    filter_upwards [hprod.eventually_gt_atTop (B * Real.log B)] with k hk
    by_contra! hsmall
    have hle : d k ≤ B := hsmall.le.trans (le_max_left _ _)
    have hlog := Real.log_le_log (hd k) hle
    exact (not_le_of_gt hk) ((mul_le_mul_of_nonneg_left hlog (hd k).le).trans
      (mul_le_mul_of_nonneg_right hle hB))
  let t (k : ℕ) := Real.log (d k)
  have ht : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp hdTop
  have hsmall : (fun k => Real.log (t k)) =o[atTop] t :=
    Real.isLittleO_log_id_atTop.comp_tendsto ht
  have hexpand : (fun k => Real.log (d k * t k)) ~[atTop] t := by
    apply (IsEquivalent.refl.add_isLittleO hsmall).congr_left
    filter_upwards [ht.eventually_ne_atTop 0] with k hk
    exact (Real.log_mul (hd k).ne' hk).symm
  have htL : t ~[atTop] (fun k => Real.log (L k)) := hexpand.symm.trans (h.log hL)
  apply (h.div htL).congr_left
  filter_upwards [ht.eventually_ne_atTop 0] with k hk
  exact mul_div_cancel_right₀ (d k) hk

/-- At the selected cutoffs, estimate the mean representation count in terms of
the observed term density and the logarithm of the index. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    let scaledMean (N : ℕ) : ℝ :=
      (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun ij =>
        ij.1 < ij.2 ∧ ∑ t ∈ Finset.Icc ij.1 ij.2, A t ≤ N).card : ℝ) / (N * Real.log 2)
    (fun k => scaledMean (A k)) ~[atTop]
      (fun k : ℕ => Real.log k / ((A k : ℝ) / (k + 1 : ℝ)))

/-- At all cutoffs, relate the same mean to the logarithm of the reciprocal
fraction of integers selected by the sequence. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    let scaledMean (N : ℕ) : ℝ :=
      (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun ij =>
        ij.1 < ij.2 ∧ ∑ t ∈ Finset.Icc ij.1 ij.2, A t ≤ N).card : ℝ) / (N * Real.log 2)
    let count (N : ℕ) := ((Finset.range (N + 1)).filter fun i => A i ≤ N).card
    scaledMean ~[atTop] (fun N => Real.log ((N : ℝ) / count N))

theorem main : H1 → H2 → type_of% @Erdos359.erdos_359.variants.isGoodFor_1_asymptotic := by
  intro h₁ h₂ A hA
  let d (k : ℕ) := (A k : ℝ) / (k + 1 : ℝ)
  let L (k : ℕ) := Real.log (k : ℝ)
  have hd (k : ℕ) : 0 < d k := by
    have hAk := hA.2.1.monotone (Nat.zero_le k)
    rw [hA.1] at hAk
    exact div_pos (by exact_mod_cast (show 0 < A k by omega)) (by positivity)
  have hcount (k : ℕ) :
      ((Finset.range (A k + 1)).filter fun i => A i ≤ A k) = Finset.range (k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hA.2.1.le_iff_le]
    have hk : k ≤ A k := hA.2.1.id_le k
    omega
  have hcompare : (fun k => Real.log (d k)) ~[atTop] (fun k => L k / d k) := by
    have hcut := (h₂ A hA).comp_tendsto hA.2.1.tendsto_atTop
    apply hcut.symm.trans (h₁ A hA) |>.congr_left
    filter_upwards with k
    simp [d, hcount k]
  have hprod : (fun k => d k * Real.log (d k)) ~[atTop] L := by
    apply ((IsEquivalent.refl (u := d)).mul hcompare).congr_right
    filter_upwards with k
    change d k * (L k / d k) = L k
    exact mul_div_cancel₀ _ (hd k).ne'
  have hv : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdscale := invert_mul_log d L hd (Real.tendsto_log_atTop.comp hv) hprod
  have hk : (fun k : ℕ => (k : ℝ) + 1) ~[atTop] (fun k : ℕ => (k : ℝ)) :=
    IsEquivalent.refl.add_const_of_norm_tendsto_atTop (tendsto_norm_atTop_atTop.comp hv)
  refine ((hk.mul hdscale).congr_left ?_).congr_right ?_
  · filter_upwards with k
    change (k + 1 : ℝ) * ((A k : ℝ) / (k + 1 : ℝ)) = A k
    field_simp
  · filter_upwards with k
    change (k : ℝ) * (L k / Real.log (L k)) = k * L k / Real.log (L k)
    exact (mul_div_assoc _ _ _).symm

end OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2
