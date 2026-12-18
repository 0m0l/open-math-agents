import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib


noncomputable section
open Complex Metric Set
open scoped ComplexConjugate

namespace EHP

theorem compact_diameter_pair (S : Set ℂ) (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, ‖v₁ - v₂‖ = Metric.diam S := by
  obtain ⟨v, hv, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨v.1, hv.1, v.2, hv.2, ?_⟩
  apply le_antisymm
  · simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hv.1 hv.2
  · apply diam_le_of_forall_dist_le (norm_nonneg _)
    intro x hx y hy
    simpa only [Set.mem_setOf_eq, dist_eq_norm] using! hmax (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)


private theorem three_unit_chords (w a b : ℂ)
    (hw : ‖w‖=1) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    |‖w-a‖^2+‖w-b‖^2-‖a-b‖^2| = ‖w-a‖*‖w-b‖*‖a+b‖ := by
  let X : ℝ := ‖w-a‖^2+‖w-b‖^2-‖a-b‖^2
  have hX : (X:ℂ)=(w-a)*conj (w-b)+(w-b)*conj (w-a) := by
    dsimp only [X]
    push_cast
    simp only [←Complex.mul_conj',map_sub]
    ring
  have hs (z : ℂ) (hz : ‖z‖=1) : w*z*conj (w-z)=z-w := by
    calc
      _ = z*(w*conj w)-w*(z*conj z) := by rw [map_sub]; ring
      _ = z-w := by simp [Complex.mul_conj',hw,hz]
  have h : (w*a*b)*(X:ℂ)=-(w-a)*(w-b)*(a+b) := by
    rw [hX]
    linear_combination a*(w-a)*(hs b hb)+b*(w-b)*(hs a ha)
  have hn := congrArg norm h
  simpa only [norm_mul,norm_neg,hw,ha,hb,one_mul,Complex.norm_real,Real.norm_eq_abs] using hn

private theorem complex_parallelogram (u v : ℂ) :
    ‖u+v‖^2+‖u-v‖^2=2*‖u‖^2+2*‖v‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

/-- For a compact subset of the unit circle of diameter strictly smaller
than the side of the inscribed equilateral triangle, the closed disk
on a diameter chord contains the set. -/
theorem unit_circle_diameter_disk_of_sq_lt_three (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hu : ∀ w∈S, ‖w‖=1) (hsmall : (diam S)^2<3) :
    ∃ c : ℂ, ‖c‖^2+(diam S/2)^2=1 ∧ ∀ w∈S, ‖w-c‖≤diam S/2 := by
  obtain ⟨a,ha,b,hb,hab⟩ := compact_diameter_pair S hS hne
  have ha' := hu a ha
  have hb' := hu b hb
  have hP := complex_parallelogram a b
  rw [ha',hb',hab] at hP
  have hs : 1<‖a+b‖^2 := by linarith only [hP,hsmall]
  let c : ℂ := (a+b)/2
  have hc : ‖c‖=‖a+b‖/2 := by simp [c,norm_div]
  refine ⟨c,by rw [hc]; linarith only [hP],?_⟩
  intro w hw
  have hA := pow_le_pow_left₀ (norm_nonneg _) (show ‖w-a‖ ≤ diam S by
    simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hw ha) 2
  have hB := pow_le_pow_left₀ (norm_nonneg _) (show ‖w-b‖ ≤ diam S by
    simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hw hb) 2
  let x : ℝ := ‖w-a‖^2+‖w-b‖^2-(diam S)^2
  have hx : x≤0 := by
    by_contra! h
    have hxA : x≤‖w-a‖^2 := by dsimp only [x]; linarith only [hB]
    have hxB : x≤‖w-b‖^2 := by dsimp only [x]; linarith only [hA]
    have hxprod := mul_le_mul hxA hxB h.le (sq_nonneg _)
    have hp := mul_pos (h.trans_le hxA) (h.trans_le hxB)
    have he := three_unit_chords w a b (hu _ hw) ha' hb'
    rw [hab] at he
    change |x|=_ at he
    rw [abs_of_pos h] at he
    have hsq : x^2=(‖w-a‖^2*‖w-b‖^2)*‖a+b‖^2 := by rw [he]; ring
    nlinarith only [hxprod,hsq,mul_pos hp (sub_pos.mpr hs)]
  have hm : w-c=((w-a)+(w-b))/2 := by dsimp only [c]; ring
  have hdiff : (w-a)-(w-b)=b-a := by ring
  have hpara := complex_parallelogram (w-a) (w-b)
  rw [hdiff,norm_sub_rev b a,hab] at hpara
  rw [hm,norm_div]
  norm_num only [Complex.norm_ofNat]
  apply (sq_le_sq₀ (by positivity) (div_nonneg (diam_nonneg : 0≤diam S) (by norm_num : (0:ℝ)≤2))).mp
  dsimp only [x] at hx
  nlinarith only [hx,hpara]

/-- A rational range for the chord neighborhoods in the finite degree certificates. -/
theorem unit_circle_diameter_disk_of_le_eight_fifths (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hu : ∀ w∈S, ‖w‖=1) (hD : diam S≤8/5) :
    ∃ c : ℂ, ‖c‖^2+(diam S/2)^2=1 ∧ ∀ w∈S, ‖w-c‖≤diam S/2 := by
  apply unit_circle_diameter_disk_of_sq_lt_three S hS hne hu
  exact (pow_le_pow_left₀ diam_nonneg hD 2).trans_lt (by norm_num)

end EHP

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := EHP.unit_circle_diameter_disk_of_le_eight_fifths
