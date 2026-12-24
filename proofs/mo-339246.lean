import OMAStatements.S_mo_339246
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set

namespace Nehari

private lemma sq_rpow (y a : ℝ) : (y ^ 2) ^ a = |y| ^ (2 * a) := by
  rw [Real.rpow_mul (abs_nonneg y), Real.rpow_two, sq_abs]

private lemma power_deriv {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ} {v t : ℝ}
    (hd : HasDerivAt f v t) :
    HasDerivAt (fun s => |f s| ^ (p + 1)) ((p + 1) * (f t * |f t| ^ (p - 1) * v)) t := by
  have h := (hd.pow 2).rpow_const (p := (p + 1) / 2) (Or.inr (by linarith))
  simp only [Pi.pow_apply, sq_rpow, show 2 * ((p + 1) / 2) = p + 1 by ring,
    show 2 * ((p + 1) / 2 - 1) = p - 1 by ring] at h
  apply h.congr_deriv
  norm_num
  ring

variable {T L : ℝ} {f : ℝ → ℝ → ℝ}

private lemma slice (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc 0 L))
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContinuousOn (f t) (Icc 0 L) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht, hx⟩)

private lemma space_int (hL : 0 ≤ L)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc 0 L))
    {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable (f t) volume 0 L := by
  have h := slice hf ht
  rw [← uIcc_of_le hL] at h
  exact h.intervalIntegrable

private lemma cont_int (hL : 0 ≤ L)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc 0 L)) :
    ContinuousOn (fun t => ∫ x in (0 : ℝ)..L, f t x) (Icc 0 T) := by
  have hc : IsCompact (Icc 0 T ×ˢ Icc 0 L) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.bddAbove_image hf.norm
  have hsub : uIoc 0 L ⊆ Icc 0 L := by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self
  intro t ht
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (F := f)
    (bound := fun _ => C) ?_ ?_ intervalIntegrable_const ?_
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun s hs =>
      ((slice hf hs).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun s hs =>
      Filter.Eventually.of_forall fun x hx => hC ⟨(s, x), ⟨hs, hsub hx⟩, rfl⟩
  · refine Filter.Eventually.of_forall fun x hx => ?_
    have h : ContinuousOn (fun s => f s x) (Icc 0 T) :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, hsub hx⟩)
    exact h t ht

private lemma integrate_time (hL : 0 ≤ L) {g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc 0 L))
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc 0 L))
    (hd : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivAt (fun r => f r x) (g s x) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in (0 : ℝ)..L, f t x) - (∫ x in (0 : ℝ)..L, f 0 x) =
      ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, g s x := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have htime : uIcc 0 t ⊆ Icc 0 T := uIcc_subset_Icc h0 ht
  have hspace : uIcc 0 L ⊆ Icc 0 L := (uIcc_of_le hL).subset
  have hint : IntegrableOn (Function.uncurry g) (uIoc 0 t ×ˢ uIoc 0 L) :=
    (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono (uIoc_subset_uIcc.trans htime) (uIoc_subset_uIcc.trans hspace))
  rw [← intervalIntegral.integral_sub (space_int hL hf ht) (space_int hL hf h0),
    MeasureTheory.intervalIntegral_intervalIntegral_swap hint]
  refine intervalIntegral.integral_congr fun x hx => ?_
  have hcont : ContinuousOn (fun s => g s x) (uIcc 0 t) :=
    hg.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨htime hs, hspace hx⟩)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f s x)
    (f' := fun s => g s x) (fun s hs => hd s (htime hs) x (hspace hx))
    hcont.intervalIntegrable).symm

end Nehari

open Nehari

theorem OMA.solution : type_of% @OMA.S_mo_339246.main := by
  intro T L p u v w z q _hT hL hp hu hv hw hz hq du _dx dwx dwt dvx bc pde
  dsimp only
  have hp0 : p + 1 ≠ 0 := by linarith
  have hw2 : ContinuousOn (Function.uncurry fun t x => w t x ^ 2)
      (Icc 0 T ×ˢ Icc 0 L) := hw.pow 2
  have hup : ContinuousOn (Function.uncurry fun t x => |u t x| ^ (p + 1))
      (Icc 0 T ×ˢ Icc 0 L) :=
    hu.abs.rpow_const (fun _ _ => Or.inr (by linarith))
  have cw := cont_int hL.le hw2
  have cu := cont_int hL.le hup
  refine ⟨?_, ?_, (cw.const_mul (1 / 2 : ℝ)).sub (cu.const_mul (1 / (p + 1))), cw.sub cu⟩
  · intro t _
    field_simp
    ring
  intro t ht
  let E := fun s x => (1 / 2 : ℝ) * w s x ^ 2 - (1 / (p + 1)) * |u s x| ^ (p + 1)
  let A := fun s x => z s x * v s x + w s x * q s x
  let D := fun s x => v s x ^ 2
  have hE : ContinuousOn (Function.uncurry E) (Icc 0 T ×ˢ Icc 0 L) :=
    (hw2.const_mul (1 / 2 : ℝ)).sub (hup.const_mul (1 / (p + 1)))
  have hA : ContinuousOn (Function.uncurry A) (Icc 0 T ×ˢ Icc 0 L) :=
    (hz.mul hv).add (hw.mul hq)
  have hD : ContinuousOn (Function.uncurry D) (Icc 0 T ×ˢ Icc 0 L) := hv.pow 2
  have hG : ContinuousOn (Function.uncurry fun s x => A s x - D s x)
      (Icc 0 T ×ˢ Icc 0 L) := hA.sub hD
  have hdt : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      HasDerivAt (fun r => E r x) (A s x - D s x) s := by
    intro s hs x hx
    have h := (((dwt s hs x hx).pow 2).const_mul (1 / 2 : ℝ)).sub
      ((power_deriv hp (du s hs x hx)).const_mul (1 / (p + 1)))
    apply h.congr_deriv
    dsimp only [A, D]
    rw [← pde s hs x hx]
    norm_num
    field_simp
    ring
  have hflux (s : ℝ) (hs : s ∈ Icc 0 T) : (∫ x in (0 : ℝ)..L, A s x) = 0 := by
    have hd : ∀ x ∈ uIcc 0 L, HasDerivAt (fun y => w s y * v s y) (A s x) x := by
      rw [uIcc_of_le hL.le]
      exact fun x hx => (dwx s hs x hx).mul (dvx s hs x hx)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (space_int hL.le hA hs)]
    simp [(bc s hs).1, (bc s hs).2]
  have hbalance : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, (A s x - D s x)) =
      -(∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, D s x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s ∈ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht hs
    change (∫ x in (0 : ℝ)..L, (A s x - D s x)) = -(∫ x in (0 : ℝ)..L, D s x)
    rw [intervalIntegral.integral_sub (space_int hL.le hA hs') (space_int hL.le hD hs'),
      hflux s hs', zero_sub]
  have hJ (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ x in (0 : ℝ)..L, E s x) =
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, w s x ^ 2) -
        (1 / (p + 1)) * (∫ x in (0 : ℝ)..L, |u s x| ^ (p + 1)) := by
    dsimp only [E]
    rw [intervalIntegral.integral_sub ((space_int hL.le hw2 hs).const_mul (1 / 2 : ℝ))
      ((space_int hL.le hup hs).const_mul (1 / (p + 1))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h := integrate_time hL.le hE hG hdt ht
  rw [hbalance, hJ t ht, hJ 0 ⟨le_rfl, ht.1.trans ht.2⟩] at h
  dsimp only [D] at h
  linarith
