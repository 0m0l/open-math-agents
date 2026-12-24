import OMAStatements.S_mo_86789
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

-- Credit: @menelikbaye-digitalmethod

open MeasureTheory Set OMA.S_mo_86789

private instance : IsProbabilityMeasure unitLaw :=
  ⟨by simp [unitLaw, Real.volume_Ico]⟩

private lemma speed_norm (s : ℕ → ℕ → Bool) (n : ℕ) (t : ℝ) :
    ‖velocity s n t‖ = Real.sqrt (n + 1) := by
  simp only [velocity]
  split <;> simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma speed_mem (s : ℕ → ℕ → Bool) (n : ℕ) : MemLp (velocity s n) 2 unitLaw := by
  have hm : Measurable (velocity s n) := by
    let amp (k : ℕ) : ℝ := if s n k then Real.sqrt (n+1) else -Real.sqrt (n+1)
    change Measurable fun t : ℝ => amp ⌊((n : ℝ) + 1) * t⌋₊
    exact (measurable_of_countable amp).comp (by fun_prop)
  exact MemLp.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun t => (speed_norm s n t).le)

theorem OMA.solution : type_of% @OMA.S_mo_86789.main := by
  intro s
  let v (n : ℕ) := (speed_mem s n).toLp (velocity s n)
  let L (n : ℕ) := InnerProductSpace.toDual ℝ (Lp ℝ 2 unitLaw) (v n)
  have apply_eq (n : ℕ) (f : Lp ℝ 2 unitLaw) :
      L n f = ∫ t, f t * velocity s n t ∂unitLaw := by
    change inner ℝ (v n) f = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(speed_mem s n).coeFn_toLp] with t ht
    change f t * v n t = _
    rw [show v n t = velocity s n t from ht]
  have size (n : ℕ) : ‖L n‖ = Real.sqrt (n+1) := by
    rw [show ‖L n‖ = ‖v n‖ from (InnerProductSpace.toDual ℝ _).norm_map _,
      Lp.norm_toLp]
    rw [eLpNorm_congr_norm_ae (g := fun _ : ℝ => Real.sqrt (n+1)) (by
      filter_upwards with t
      rw [speed_norm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)])]
    rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_contra! h
  obtain ⟨C, hC⟩ := banach_steinhaus (g := L) (fun f => by
    obtain ⟨b, hb⟩ := h f
    exact ⟨b, fun n => by rw [Real.norm_eq_abs, apply_eq]; exact hb (mem_range_self n)⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
  have hb := hC n
  rw [size] at hb
  nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity),
    Real.sqrt_nonneg ((n : ℝ) + 1), sq_nonneg (C - Real.sqrt ((n : ℝ) + 1))]
