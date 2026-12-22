import OMAStatements.S_mo_242227
import Mathlib
open MeasureTheory Set OMA.S_mo_242227
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_242227.main := by
  intro d k hd hk a ha ha' μ hprob hpos hop x
  let A := miss x a
  let B := opp ⁻¹' A
  have hc : Continuous (fun y : S d => inner ℝ (x : E d) (y : E d)) := continuous_const.inner continuous_subtype_val
  have hA : MeasurableSet A := (isOpen_lt hc continuous_const).measurableSet
  have hB : MeasurableSet B := hop.measurable hA
  have heq : μ B = μ A := hop.measure_preimage hA.nullMeasurableSet
  have hun : A ∪ B = univ := eq_univ_of_forall fun y => by
    simp only [A, B, miss, opp, mem_union, mem_preimage, mem_setOf_eq, inner_neg_right]
    by_contra! h; linarith
  have hsum := measure_union_add_inter (μ := μ) A hB
  rw [hun, measure_univ, heq] at hsum
  have hn : ‖(x : E d)‖ = 1 := by simpa using x.property
  have hs : μ A < 1 := by
    have : 0 < μ Aᶜ := ((isOpen_lt continuous_const hc).measure_pos μ ⟨x, by simpa [real_inner_self_eq_norm_sq, hn] using ha'⟩).trans_le
      (measure_mono (fun y (hy : a < inner ℝ (x : E d) (y : E d)) => not_lt.2 hy.le : _ ⊆ Aᶜ))
    rw [prob_compl_eq_one_sub hA] at this
    exact tsub_pos_iff_lt.1 this
  have hlt : μ (A ∩ B) < (μ A)^2 := by
    have h := congrArg ENNReal.toReal hsum
    simp [ENNReal.toReal_add, measure_ne_top] at h
    have hs' : (μ A).toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal (measure_ne_top μ A) ENNReal.one_ne_top).mpr hs
    apply (ENNReal.toReal_lt_toReal (measure_ne_top μ _) (ENNReal.pow_ne_top (measure_ne_top μ _))).mp
    rw [ENNReal.toReal_pow]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hs')]
  have box (n : ℕ) (V : Set (S d)) : (Measure.pi (fun _ : Fin n => μ)) {ys | ∀ i, ys i ∈ V} = (μ V)^n := by
    rw [show {ys : Fin n → S d | ∀ i, ys i ∈ V} = univ.pi (fun _ : Fin n => V) by ext; simp, Measure.pi_pi]; simp
  change (Measure.pi _) {ys | ∀ i : Fin k, ys i ∈ A ∩ B} < (Measure.pi _) {ys | ∀ i : Fin (2*k), ys i ∈ A}
  rw [box, box, pow_mul]
  exact ENNReal.pow_lt_pow_left (Nat.ne_of_gt hk) hlt
