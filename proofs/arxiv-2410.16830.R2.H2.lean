import OMAReductions.R_arxiv_2410_16830_R2
import Mathlib

open Filter MeasureTheory Finset
open scoped Topology

open scoped Classical

theorem OMA.solution : OMA.R_arxiv_2410_16830_R2.H2 := by
  intro n b P Q h
  let Ω := Sym2 (Fin n) → ℝ
  let box : Set Ω := Set.Icc (fun _ => 0) (fun _ => 1)
  have he : {ω : Ω | ∀ e, ω e ∈ Set.Icc (0:ℝ) 1} = box := by
    ext ω
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩
  let tr := (univ : Finset (SimpleGraph (Fin n))).filter SimpleGraph.IsTree
  let w := fun (ω : Ω) (T : SimpleGraph (Fin n)) =>
    Real.exp (-b * ∑ e ∈ (univ : Finset (Sym2 (Fin n))).filter (· ∈ T.edgeSet), ω e)
  let F := fun (R : SimpleGraph (Fin n) → Prop) (ω : Ω) =>
    (∑ T ∈ tr.filter R, w ω T) / (∑ T ∈ tr, w ω T)
  change (∫ ω in {ω : Ω | ∀ e, ω e ∈ Set.Icc (0:ℝ) 1}, F P ω) ≤
    (∫ ω in {ω : Ω | ∀ e, ω e ∈ Set.Icc (0:ℝ) 1}, F Q ω) ∧
    (∫ ω in {ω : Ω | ∀ e, ω e ∈ Set.Icc (0:ℝ) 1}, F Q ω) ≤ 1
  rw [he]
  by_cases ht : tr.Nonempty
  · have hw (ω : Ω) (T : SimpleGraph (Fin n)) : 0 < w ω T := Real.exp_pos _
    have hd (ω : Ω) : 0 < ∑ T ∈ tr, w ω T :=
      sum_pos (fun T _ => hw ω T) ht
    have hc (s : Finset (SimpleGraph (Fin n))) : Continuous (fun ω : Ω => ∑ T ∈ s, w ω T) := by
      unfold w
      fun_prop
    have hi (R : SimpleGraph (Fin n) → Prop) : IntegrableOn (F R) box :=
      ((hc (tr.filter R)).div (hc tr) (fun ω => (hd ω).ne')).continuousOn.integrableOn_compact
        isCompact_Icc
    have one : (∫ _ω in box, (1:ℝ)) = 1 := by
      rw [setIntegral_const]
      have hv : volume box = 1 := by
        simpa using (Real.volume_Icc_pi (a := fun _ : Sym2 (Fin n) => 0)
          (b := fun _ => 1))
      simp [Measure.real, hv]
    constructor
    · refine integral_mono (hi P) (hi Q) fun ω => div_le_div_of_nonneg_right ?_ (hd ω).le
      exact sum_le_sum_of_subset_of_nonneg (fun T hT => mem_filter.mpr ⟨(mem_filter.mp hT).1,h T (mem_filter.mp hT).2⟩)
        (fun T _ _ => (hw ω T).le)
    · rw [← one]
      refine integral_mono (hi Q) (integrableOn_const (s := box) (μ := volume) (C := (1:ℝ)) isCompact_Icc.measure_lt_top.ne) fun ω =>
        (div_le_one (hd ω)).mpr ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset Q tr) (fun T _ _ => (hw ω T).le)
  · have hz : tr = ∅ := not_nonempty_iff_eq_empty.mp ht
    simp [F,hz]
