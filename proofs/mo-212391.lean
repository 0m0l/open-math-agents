import OMAStatements.S_mo_212391
import Mathlib
open Set MeasureTheory Filter
open scoped Classical

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212391.main) := by
  intro h
  have e : ∀ᵐ x : ℝ, (1 : ℝ) = if Irrational x then 1 else 0 := ((countable_range ((↑) : ℚ → ℝ)).ae_notMem volume).mono fun x hx => (if_pos hx).symm
  obtain ⟨g, hg, hl, ht⟩ := h _ ((integrableOn_const (by simp)).congr_fun_ae (ae_restrict_of_ae e)) fun x _ => by split <;> norm_num
  refine absurd (ge_of_tendsto ht (.of_forall fun n => ?_)) (by norm_num : ¬ (1 : ℝ) ≤ 0)
  have z x (hx : x ∈ Ioo (0 : ℝ) 1) : g n x ≤ 0 := not_lt.1 fun hp => by
    obtain ⟨q, hq, hq'⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Ioo.inter (isOpen_lt continuous_const (hg n).1.continuous)) ⟨x, hx, hp⟩
    have := hl n q hq; simp [Irrational] at this; exact this.not_gt hq'
  rw [integral_congr_ae ((ae_restrict_of_ae e).mono fun x hx => by rw [← hx])]
  exact (le_of_eq (by simp)).trans <| setIntegral_ge_of_const_le_real (f := fun x => |g n x - 1|) (c := 1) (μ := volume) measurableSet_Ioo (by simp) (fun x hx => by rw [abs_of_nonpos (by linarith [z x hx])]; linarith [z x hx])
    (((hg n).1.continuous.sub continuous_const).abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
