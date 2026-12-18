import OMAStatements.S_mo_137608
import Mathlib
open OMA.S_mo_137608
theorem OMA.solution : type_of% @OMA.S_mo_137608.main := by
  rintro ⟨ι, W, a, u, v, ho, hc, -, -, hu, hv, -, -, hg⟩
  obtain ⟨i, hi⟩ := hc (0, 0)
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (ho i) _ hi
  have hd : 0 < r / 2 := by linarith
  have L : Set.MapsTo (fun t => (|t| - r / 2, t)) (Set.Icc (-(r / 2)) (r / 2)) (W i ∩ U) := fun t ht =>
    ⟨hs (by simp [Prod.dist_eq, abs_lt]; (repeat' constructor) <;> linarith [abs_le.2 ht, abs_nonneg t, ht.1, ht.2]), by
      by_cases h : t = 0 <;> simp [U, h, hd]⟩
  have R : Set.MapsTo (fun t => (r / 2 - |t|, t)) (Set.Icc (-(r / 2)) (r / 2)) (W i ∩ V) := fun t ht =>
    ⟨hs (by simp [Prod.dist_eq, abs_lt]; (repeat' constructor) <;> linarith [abs_le.2 ht, abs_nonneg t, ht.1, ht.2]), by
      by_cases h : t = 0 <;> simp [V, h, hd]⟩
  have W0 (s : ℝ) (h : |s| = r / 2) : ((0 : ℝ), s) ∈ W i := hs (by simp [Prod.dist_eq, h]; linarith)
  have a1 := W0 _ (by simp [abs_of_pos hd] : |-(r / 2)| = r / 2)
  have a2 := W0 _ (abs_of_pos hd)
  have n := neg_ne_zero.2 hd.ne'
  have A := hg i _ a1 (.inr n) (.inr n)
  have B := hg i _ a2 (.inr hd.ne') (.inr hd.ne')
  have v1 := (hv i).2 _ ⟨a1, .inr n⟩
  have v2 := (hv i).2 _ ⟨a2, .inr hd.ne'⟩
  simp [g, hd, show ¬0 < -(r / 2) by linarith] at A B
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc (by linarith) (((hu i).1.comp (by fun_prop) L).mul ((hv i).1.comp (by fun_prop) R))
    (⟨by simp [abs_of_pos hd, A]; nlinarith [sq_pos_of_ne_zero v1], by simp [abs_of_pos hd, B]; nlinarith [sq_pos_of_ne_zero v2]⟩ : (0:ℝ) ∈ Set.Icc _ _)
  exact mul_ne_zero ((hu i).2 _ (L ht)) ((hv i).2 _ (R ht)) hz
