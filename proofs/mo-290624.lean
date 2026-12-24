import OMAStatements.S_mo_290624
import Mathlib

namespace OMA.S_mo_290624
open MeasureTheory Set
open scoped ENNReal Classical

instance : IsFiniteMeasure uniform01 := by
  unfold uniform01; infer_instance

lemma u01_univ : uniform01 univ = 1 := by
  simp [uniform01]

lemma fac (upper : Bool) (P : Prop) [Decidable P] (t a b : ℝ) :
    uniform01 {s : ℝ | passes upper t (a + if P then 1 else s) ∧
      passes upper t (b + if P then 1 else s)} = factor upper (decide P) t a b := by
  by_cases hP : P
  · simp only [hP, if_true, decide_true, factor]
    by_cases h : passes upper t (a+1) ∧ passes upper t (b+1)
    · rw [if_pos h]
      have : {s : ℝ | passes upper t (a + 1) ∧ passes upper t (b + 1)} = univ := by
        ext s; simp [h]
      rw [this, u01_univ]
    · rw [if_neg h]
      have : {s : ℝ | passes upper t (a + 1) ∧ passes upper t (b + 1)} = ∅ := by
        ext s; simp [h]
      rw [this, measure_empty]
  · simp only [hP, if_false, decide_false, factor, Bool.false_eq_true]
    cases upper
    · simp only [passes, Bool.false_eq_true, if_false]
      have : {s : ℝ | t < a + s ∧ t < b + s} = Ioi (max (t-a) (t-b)) := by
        ext s; simp only [mem_setOf_eq, mem_Ioi, max_lt_iff]; constructor <;>
          rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [this, uniform01, Measure.restrict_apply' measurableSet_Ioc]
      have : Ioi (max (t-a) (t-b)) ∩ Ioc 0 1 = Ioc (max 0 (max (t-a) (t-b))) 1 := by
        ext s; simp only [mem_inter_iff, mem_Ioi, mem_Ioc, max_lt_iff]; constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h3, h1, h2⟩, h4⟩
        · rintro ⟨⟨h3, h1, h2⟩, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
      rw [this, Real.volume_Ioc]
    · simp only [passes, if_true]
      have : {s : ℝ | a + s ≤ t ∧ b + s ≤ t} = Iic (min (t-a) (t-b)) := by
        ext s; simp only [mem_setOf_eq, mem_Iic, le_min_iff]; constructor <;>
          rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [this, uniform01, Measure.restrict_apply' measurableSet_Ioc]
      have : Iic (min (t-a) (t-b)) ∩ Ioc 0 1 = Ioc 0 (min 1 (min (t-a) (t-b))) := by
        ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3, h4, h1, h2⟩
        · rintro ⟨h3, h4, h1, h2⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
      rw [this, Real.volume_Ioc, sub_zero]

lemma key {p q : ℕ} (H : Finset (Edge p q)) (y : Edge p q → ℝ) (upper : Bool) (t : ℝ) :
    Measure.pi (fun _ : Fin p => uniform01) {x | ∀ v, passes upper t (rowSum H y x v)} =
      if ∀ j : Fin q, passes upper t (otherSum H y (.inr (.inr j))) then
          ∏ j : Fin p, factor upper (decide (paired j ∈ H)) t
            (otherSum H y (.inl j)) (otherSum H y (.inr (.inl j)))
        else 0 := by
  by_cases hC : ∀ j : Fin q, passes upper t (otherSum H y (.inr (.inr j)))
  · rw [if_pos hC]
    have : {x : Fin p → ℝ | ∀ v, passes upper t (rowSum H y x v)} = Set.pi univ (fun j =>
        {s : ℝ | passes upper t (otherSum H y (.inl j) + if paired j ∈ H then 1 else s) ∧
          passes upper t (otherSum H y (.inr (.inl j)) + if paired j ∈ H then 1 else s)}) := by
      ext x
      simp only [mem_setOf_eq, mem_pi, mem_univ, true_implies]
      constructor
      · intro h j
        exact ⟨by simpa [rowSum] using h (.inl j), by simpa [rowSum] using h (.inr (.inl j))⟩
      · intro h v
        rcases v with j | j | j
        · simpa [rowSum] using (h j).1
        · simpa [rowSum] using (h j).2
        · simpa [rowSum] using hC j
    rw [this, Measure.pi_pi]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    exact fac upper _ t _ _
  · rw [if_neg hC]
    push_neg at hC
    obtain ⟨j, hj⟩ := hC
    have : {x : Fin p → ℝ | ∀ v, passes upper t (rowSum H y x v)} = ∅ := by
      ext x
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨.inr (.inr j), by simpa [rowSum] using hj⟩
    rw [this, measure_empty]

end OMA.S_mo_290624

theorem OMA.solution : type_of% @OMA.S_mo_290624.main := by
  intro p q k _ _ upper t
  simp only [OMA.S_mo_290624.key]
