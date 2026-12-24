import OMAStatements.S_mo_294598
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Set intervalIntegral

namespace GrahamWeight

private lemma zero_energy_iff {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {F D : ℝ → ℝ} (hd : ∀ t ∈ Icc a b, HasDerivAt F (D t) t)
    (hc : ContinuousOn D (Icc a b)) :
    (∫ t in a..b, t * (D t) ^ 2) = 0 ↔ ∀ t ∈ Icc a b, F t = F b := by
  constructor
  · intro h
    have hz : ∀ t ∈ Icc a b, D t = 0 := by
      intro t ht
      by_contra hne
      have hp := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (f := fun _ => 0) (g := fun x => x * (D x) ^ 2) hab
        continuousOn_const (continuousOn_id.mul (hc.pow 2))
        (fun x hx => mul_nonneg (ha.trans hx.1).le (sq_nonneg _))
        ⟨t, ht, mul_pos (ha.trans_le ht.1) (sq_pos_of_ne_zero hne)⟩
      rw [integral_zero, h] at hp
      exact lt_irrefl _ hp
    intro t ht
    have hsub : uIcc t b ⊆ Icc a b := by
      rw [uIcc_of_le ht.2]
      exact Icc_subset_Icc ht.1 le_rfl
    have hi : (∫ x in t..b, D x) = F b - F t :=
      integral_eq_sub_of_hasDerivAt (fun x hx => hd x (hsub hx))
        (hc.mono hsub).intervalIntegrable
    have hzero : (∫ x in t..b, D x) = ∫ _ in t..b, (0 : ℝ) :=
      integral_congr (fun x hx => hz x (hsub hx))
    rw [hi, integral_zero] at hzero
    exact (sub_eq_zero.mp hzero).symm
  · intro h
    rw [← integral_zero (a := a) (b := b) (μ := MeasureTheory.volume) (E := ℝ)]
    apply integral_congr_Ioo_of_le hab.le
    intro t ht
    have hconst : HasDerivAt F 0 t := by
      apply (hasDerivAt_const t (F b)).congr_of_eventuallyEq
      exact Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
        (fun x hx => h x (Ioo_subset_Icc_self hx))
    have hz := (hd t (Ioo_subset_Icc_self ht)).unique hconst
    simp [hz]

end GrahamWeight

theorem OMA.solution : type_of% @OMA.S_mo_294598.main := by
  intro a b ρ v ha hab hρa hρb hd hc
  have hb := ha.trans hab
  have hpos : ∀ t ∈ Icc a b, 0 < t := fun _ ht => ha.trans_le ht.1
  have hlog : Real.log (b / a) ≠ 0 :=
    (Real.log_pos ((one_lt_div ha).mpr hab)).ne'
  let c := 1 / Real.log (b / a)
  have hcLog : c * (Real.log b - Real.log a) = 1 := by
    rw [← Real.log_div hb.ne' ha.ne']
    exact one_div_mul_cancel hlog
  let F := fun t => ρ t + c * Real.log t
  let D := fun t => v t + c * t⁻¹
  have hInv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ (fun t ht => (hpos t ht).ne')
  have hD : ContinuousOn D (Icc a b) :=
    hc.add (continuousOn_const.mul hInv)
  have hF : ∀ t ∈ Icc a b, HasDerivAt F (D t) t := fun t ht =>
    (hd t ht).add ((Real.hasDerivAt_log (hpos t ht).ne').const_mul c)
  let G := fun t => 2 * c * ρ t + c ^ 2 * Real.log t
  let W := fun t => 2 * c * v t + c ^ 2 * t⁻¹
  have hW : ContinuousOn W (Icc a b) :=
    (continuousOn_const.mul hc).add (continuousOn_const.mul hInv)
  have hG : ∀ t ∈ uIcc a b, HasDerivAt G (W t) t := by
    rw [uIcc_of_le hab.le]
    exact fun t ht => ((hd t ht).const_mul (2 * c)).add
      ((Real.hasDerivAt_log (hpos t ht).ne').const_mul (c ^ 2))
  have hE : ContinuousOn (fun t => t * (v t) ^ 2) (Icc a b) :=
    continuousOn_id.mul (hc.pow 2)
  have hdiff : (∫ t in a..b, t * (D t) ^ 2) = (∫ t in a..b, t * (v t) ^ 2) - c := by
    calc
      _ = ∫ t in a..b, t * (v t) ^ 2 + W t := by
        apply integral_congr
        rw [uIcc_of_le hab.le]
        intro t ht
        have ht0 := (hpos t ht).ne'
        dsimp [D, W]
        field_simp
        <;> ring
      _ = (∫ t in a..b, t * (v t) ^ 2) + (G b - G a) := by
        rw [integral_add (hE.intervalIntegrable_of_Icc hab.le)
          (hW.intervalIntegrable_of_Icc hab.le),
          integral_eq_sub_of_hasDerivAt hG (hW.intervalIntegrable_of_Icc hab.le)]
      _ = _ := by
        dsimp [G]
        rw [hρa, hρb]
        linarith only [congrArg (fun x : ℝ => c * x) hcLog]
  constructor
  · have hn : 0 ≤ ∫ t in a..b, t * (D t) ^ 2 :=
      integral_nonneg hab.le (fun t ht => mul_nonneg (hpos t ht).le (sq_nonneg _))
    rw [hdiff] at hn
    exact sub_nonneg.mp hn
  · change ((∫ t in a..b, t * (v t) ^ 2) = c) ↔ _
    rw [← sub_eq_zero, ← hdiff, GrahamWeight.zero_energy_iff ha hab hF hD]
    apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    dsimp [F]
    rw [hρb, zero_add, Real.log_div hb.ne' (hpos t ht).ne',
      div_eq_mul_one_div, ← eq_sub_iff_add_eq]
    change ρ t = c * Real.log b - c * Real.log t ↔
      ρ t = (Real.log b - Real.log t) * c
    rw [← mul_sub, mul_comm c]
