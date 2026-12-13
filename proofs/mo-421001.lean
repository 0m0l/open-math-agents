import OMAStatements.S_mo_421001
import Mathlib

open MeasureTheory Filter Topology OMA.S_mo_421001

private lemma ader {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) : HasDerivAt (A a) (a t) t := by
  exact intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _) (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt

private lemma eder {a : ℝ → ℝ} (ha : Continuous a) (C t : ℝ) :
    HasDerivAt (fun s => Real.exp (C * A a s)) (Real.exp (C * A a t) * (C * a t)) t :=
  ((ader ha t).const_mul C).exp

private lemma econt {a : ℝ → ℝ} (ha : Continuous a) (C : ℝ) : Continuous (fun s => Real.exp (C * A a s)) :=
  continuous_iff_continuousAt.mpr fun t => (eder ha C t).continuousAt

private lemma fder {a : ℝ → ℝ} (ha : Continuous a) (C T t : ℝ) :
    HasDerivAt (F C T a) (-Real.exp (C * A a t)) t := by
  exact intervalIntegral.integral_hasDerivAt_left ((econt ha C).intervalIntegrable _ _) ((econt ha C).stronglyMeasurableAtFilter _ _) (econt ha C).continuousAt

private lemma fpos {a : ℝ → ℝ} (ha : Continuous a) (C : ℝ) {t T : ℝ} (h : t < T) : 0 < F C T a t := by
  exact intervalIntegral.integral_pos h (econt ha C).continuousOn (fun x _ => (Real.exp_pos _).le) ⟨t, ⟨le_rfl, h.le⟩, Real.exp_pos _⟩

theorem OMA.solution : type_of% @OMA.S_mo_421001.main := by
  intro C T a hC ha
  constructor
  · intro t ht
    have hn := (mul_pos hC (fpos ha C ht)).ne'
    unfold X
    convert (eder ha C t).div ((fder ha C T t).const_mul C) hn using 1
    all_goals first | rfl | (field_simp [hC.ne', (fpos ha C ht).ne']; ring)
  · have hd := ((fder ha C T T).const_mul C).continuousAt
    have hz : Tendsto (fun t => C * F C T a t) (𝓝[<] T) (𝓝 0) := by
      simpa [F] using hd.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio T))
    have hp : Tendsto (fun t => C * F C T a t) (𝓝[<] T) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hz, Filter.mem_of_superset self_mem_nhdsWithin fun t ht => mul_pos hC (fpos ha C ht)⟩
    unfold X
    exact ((eder ha C T).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop (Real.exp_pos _) (tendsto_inv_nhdsGT_zero.comp hp) |> fun h => by simpa [X, div_eq_mul_inv, Function.comp_def] using h
