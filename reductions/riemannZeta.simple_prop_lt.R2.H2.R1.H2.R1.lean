import OMAReductions.R_riemannZeta_simple_prop_lt_R2_H2_R1
import Mathlib

/-!
# Sliding counts and short positive gaps

Multiply each ordinate in (T,2T] by log T / (2π). The squared count in a
sliding unit interval integrates to a sum over pairs, with weight equal
to the overlap length. Each positive gap at most one half contributes
at least one after adding the two orientations. Removing this contribution
leaves an upper bound on the mass at spacing zero.

Reflection pairs every off-line zero with another zero at the same height.
Together with the diagonal this gives a lower bound of 2N - Ns on that
mass. The two estimates below are open. Neither requires a count of zeros
on the critical line.
-/

namespace OMA.R_riemannZeta_simple_prop_lt_R2_H2_R1_H2_R1

open Finset Filter ZetaZeros MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section

private def overlap (a b : ℝ) := max (min (a + 1) (b + 1) - max a b) 0

private def pulse (a u : ℝ) := (Set.Ioc a (a + 1)).indicator (fun _ => u)

private lemma pulses (a b u v : ℝ) :
    (fun t => pulse a u t * pulse b v t) =
    (Set.Ioc (max a b) (min (a + 1) (b + 1))).indicator (fun _ => u * v) := by
  rw [← Set.Ioc_inter_Ioc]
  funext t
  simp only [pulse, Set.indicator, Set.mem_inter_iff]
  split_ifs <;> simp_all

private lemma second_moment (Z : Finset ℂ) (x m : ℂ → ℝ) :
    (∫ t : ℝ, (∑ z ∈ Z, pulse (x z) (m z) t)^2) =
      ∑ z ∈ Z, ∑ w ∈ Z, overlap (x z) (x w) * (m z * m w) := by
  have hi (z w : ℂ) : Integrable
      (fun t => pulse (x z) (m z) t * pulse (x w) (m w) t) volume := by
    rw [pulses, integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  simp_rw [sq, sum_mul_sum]
  rw [integral_finsetSum Z (fun z _ => integrable_finsetSum Z (fun w _ => hi z w))]
  refine sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum Z (fun w _ => hi z w)]
  refine sum_congr rfl fun w _ => ?_
  rw [pulses, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
  rfl

private def short (a b u v : ℝ) :=
  if b - a ∈ Set.Ioc (0 : ℝ) (1/2) then u * v else 0

private def equalMass (a b u v : ℝ) := if a = b then u * v else 0

private lemma overlap_lower (a b u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    equalMass a b u v + (short a b u v + short b a v u) / 2 ≤
      overlap a b * (u * v) := by
  have huv := mul_nonneg hu hv
  unfold equalMass short overlap
  rw [mul_comm v u]
  simp only [Set.mem_Ioc]
  rcases lt_trichotomy a b with h | h | h
  · rw [if_neg h.ne, if_neg (show ¬ (0 < a-b ∧ a-b ≤ 1/2) by intro he; linarith [he.1]),
      min_eq_left (by linarith), max_eq_right h.le]
    split_ifs with hs
    · have hl : 1 / 2 ≤ max (a + 1 - b) 0 := le_max_of_le_left (by linarith [hs.2])
      linarith [mul_le_mul_of_nonneg_right hl huv]
    · simpa using mul_nonneg (le_max_right (a + 1 - b) 0) huv
  · subst b
    simp
  · rw [if_neg h.ne', if_neg (by intro he; linarith [he.1]),
      min_eq_right (by linarith), max_eq_left h.le]
    split_ifs with hs
    · have hl : 1 / 2 ≤ max (b + 1 - a) 0 := le_max_of_le_left (by linarith [hs.2])
      linarith [mul_le_mul_of_nonneg_right hl huv]
    · simpa using mul_nonneg (le_max_right (b + 1 - a) 0) huv

private def weight (z : ℂ) : ℝ := analyticOrderNatAt riemannZeta z

private def height (T : ℝ) (z : ℂ) : ℝ := z.im * (Real.log T / (2 * Real.pi))

private def good (z : ℂ) : Prop := z.re = 1/2 ∧ analyticOrderAt riemannZeta z = 1

private lemma reflect_zero {T : ℝ} {z : ℂ}
    (hz : z ∈ nontrivialZeros riemannZeta T (2*T)) :
    1 - conj z ∈ nontrivialZeros riemannZeta T (2*T) := by
  obtain ⟨hz, h0, h1, ha, hb⟩ := hz
  have hneg (n : ℕ) : conj z ≠ -(n : ℂ) := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.conj_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne : conj z ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.conj_re, Complex.one_re] at hr
    exact h1.ne hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [riemannZeta_one_sub hneg hne, riemannZeta_conj, hz, map_zero, mul_zero]
  · simp [h1]
  · simp [h0]
  · simpa using ha
  · simpa using hb

private lemma weight_pos {T : ℝ} {z : ℂ}
    (hz : z ∈ nontrivialZeros riemannZeta T (2*T)) : 1 ≤ weight z := by
  have hz1 : z ≠ 1 := by
    intro h
    have := hz.2.2.1
    simp [h] at this
  let U : Set ℂ := {(1 : ℂ)}ᶜ
  have ha : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt)
      isOpen_compl_singleton
  have hc : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex] : 1 < Module.rank ℝ ℂ) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  have hf : analyticOrderAt riemannZeta z ≠ ⊤ := by
    apply ha.analyticOrderAt_ne_top_of_isPreconnected hc h2 (show z ∈ U from hz1)
    rw [(ha 2 h2).analyticOrderAt_eq_zero.mpr (riemannZeta_ne_zero_of_one_le_re (by norm_num))]
    exact ENat.zero_ne_top
  have hp := (ha z hz1).analyticOrderAt_ne_zero.mpr hz.1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hf
  unfold weight analyticOrderNatAt
  rw [← hn] at hp ⊢
  simp only [ne_eq, Nat.cast_eq_zero, ENat.toNat_natCast] at hp ⊢
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp

private lemma row_bound (T : ℝ) (Z : Finset ℂ)
    (hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T)) (z : ℂ) (hz : z ∈ Z) :
    2 * weight z - (if good z then 1 else 0) ≤
      ∑ w ∈ Z, equalMass (height T z) (height T w) (weight z) (weight w) := by
  have hz' : z ∈ nontrivialZeros riemannZeta T (2*T) := by rwa [← hZ]
  let f := fun w => equalMass (height T z) (height T w) (weight z) (weight w)
  have hf (w : ℂ) : 0 ≤ f w := by
    unfold f equalMass weight
    split <;> positivity
  have hd : f z = weight z ^ 2 := by simp [f, equalMass, sq]
  change _ ≤ ∑ w ∈ Z, f w
  rw [← sum_erase_add _ _ hz, hd]
  have hrem : 0 ≤ ∑ w ∈ Z.erase z, f w := sum_nonneg fun w _ => hf w
  have hm := weight_pos hz'
  split_ifs with hg
  · nlinarith [sq_nonneg (weight z - 1)]
  by_cases hline : z.re = 1/2
  · have hne : analyticOrderNatAt riemannZeta z ≠ 1 := by
      intro he
      apply hg
      refine ⟨hline, ?_⟩
      unfold analyticOrderNatAt at he
      cases h : analyticOrderAt riemannZeta z with
      | top => simp [h] at he
      | coe n =>
        simp only [h, ENat.toNat_natCast] at he
        simp [he]
    have hm' : 1 ≤ analyticOrderNatAt riemannZeta z := by
      unfold weight at hm
      exact_mod_cast hm
    have htwo : 2 ≤ weight z := by
      unfold weight
      exact_mod_cast (show 2 ≤ analyticOrderNatAt riemannZeta z by omega)
    nlinarith
  · have hr := reflect_zero hz'
    have hne : 1 - conj z ≠ z := by
      intro he
      have h := congrArg Complex.re he
      simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at h
      exact hline (by linarith)
    have hw : 1 - conj z ∈ Z.erase z := mem_erase.mpr ⟨hne, by rwa [← hZ] at hr⟩
    have hlow := single_le_sum (f := f) (fun w _ => hf w) hw
    have hx : height T (1 - conj z) = height T z := by simp [height]
    dsimp only [f, equalMass] at hlow
    rw [hx, if_pos rfl] at hlow
    apply le_trans _ (add_le_add_left hlow _)
    nlinarith [weight_pos hr, mul_nonneg (show 0 ≤ weight z by linarith)
      (sub_nonneg.mpr (weight_pos hr))]

private lemma collisions (T : ℝ) (Z : Finset ℂ)
    (hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T)) :
    2 * (N riemannZeta T (2*T) : ℝ) - Ns riemannZeta T (2*T) ≤
      ∑ z ∈ Z, ∑ w ∈ Z, equalMass (height T z) (height T w) (weight z) (weight w) := by
  have hn : (N riemannZeta T (2*T) : ℝ) = ∑ z ∈ Z, weight z := by
    unfold N Complex.zeroCountOn weight
    rw [← hZ, finsum_mem_coe_finset, Nat.cast_sum]
  have hs : Ns riemannZeta T (2*T) = (Z.filter good).card := by
    unfold Ns
    rw [← hZ, ← Set.ncard_coe_finset, coe_filter]
    rfl
  rw [hn, hs, ← sum_boole, mul_sum, ← sum_sub_distrib]
  exact sum_le_sum (row_bound T Z hZ)

private lemma count_bound (T : ℝ) (Z : Finset ℂ)
    (hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T)) :
    2 * (N riemannZeta T (2*T) : ℝ) - Ns riemannZeta T (2*T) +
      (∑ z ∈ Z, ∑ w ∈ Z, short (height T z) (height T w) (weight z) (weight w)) ≤
      ∫ t : ℝ, (∑ z ∈ Z, pulse (height T z) (weight z) t)^2 := by
  rw [second_moment]
  let gap := fun z w => short (height T z) (height T w) (weight z) (weight w)
  have hp (z : ℂ) : 0 ≤ weight z := Nat.cast_nonneg _
  have h := sum_le_sum (s := Z) fun z _ => sum_le_sum (s := Z) fun w _ =>
    overlap_lower (height T z) (height T w) (weight z) (weight w) (hp z) (hp w)
  simp only [sum_add_distrib, ← sum_div] at h
  have flip : (∑ z ∈ Z, ∑ w ∈ Z, gap w z) = ∑ z ∈ Z, ∑ w ∈ Z, gap z w := sum_comm
  unfold gap at flip
  rw [flip] at h
  linarith only [collisions T Z hZ, h]

/-- Second moment of the number of ordinates in a sliding unit interval. -/
def H1 : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ Z : Finset ℂ,
    (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T) →
    let x := fun z : ℂ => z.im * (Real.log T / (2 * Real.pi))
    let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
    50 * (∫ t : ℝ, (∑ z ∈ Z,
      (Set.Ioc (x z) (x z + 1)).indicator (fun _ => m z) t)^2) ≤
      69 * (N riemannZeta T (2*T) : ℝ)

/-- Lower bound for the number of strictly positive gaps up to half a
mean spacing, counting every pair with its multiplicity. -/
def H2 : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ Z : Finset ℂ,
    (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T) →
    let x := fun z : ℂ => z.im * (Real.log T / (2 * Real.pi))
    let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
    2 * (N riemannZeta T (2*T) : ℝ) ≤
      25 * ∑ z ∈ Z, ∑ w ∈ Z,
        if x w - x z ∈ Set.Ioc (0 : ℝ) (1/2) then m z * m w else 0

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_lt_R2_H2_R1.H2 := by
  intro moment gaps
  refine ⟨7, 10, by decide, by decide, eventually_atTop.mp ?_⟩
  unfold H1 at moment
  unfold H2 at gaps
  filter_upwards [moment, gaps, eventually_gt_atTop (0 : ℝ)] with T hmoment hgaps hT
  have hfin : (nontrivialZeros riemannZeta T (2*T)).Finite := by
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 2*T)).finite_riemannZeta_zeros.subset
    rintro z ⟨hz, h0, h1, hlo, hhi⟩
    refine ⟨?_, hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hn := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos h0, abs_of_pos (hT.trans hlo)] at hn
    linarith
  let Z := hfin.toFinset
  have hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2*T) := hfin.coe_toFinset
  have hcount := count_bound T Z hZ
  unfold short pulse height weight at hcount
  have h : 7 * (N riemannZeta T (2*T) : ℝ) ≤ 10 * (Ns riemannZeta T (2*T) : ℝ) := by
    linarith only [hcount, hmoment Z hZ, hgaps Z hZ]
  exact_mod_cast h

end
end OMA.R_riemannZeta_simple_prop_lt_R2_H2_R1_H2_R1
