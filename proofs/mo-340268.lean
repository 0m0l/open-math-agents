import OMAStatements.S_mo_340268
import Mathlib

namespace OMA.P340268

open OMA.S_mo_340268

theorem q_cont (m : ℕ) : Continuous (q m) := by
  unfold q
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2

theorem q_nonneg (m : ℕ) (x : Fin (m+1) → ℝ) : 0 ≤ q m x := by
  unfold q
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

noncomputable def up (m : ℕ) (x : B m) : C m :=
  ⟨(x.val, Real.sqrt (1 - q m x.val)), by
    have h : 0 ≤ 1 - q m x.val := by linarith [x.2]
    simp only
    rw [Real.sq_sqrt h]; ring⟩

noncomputable def down (m : ℕ) (x : B m) : C m :=
  ⟨(x.val, -Real.sqrt (1 - q m x.val)), by
    have h : 0 ≤ 1 - q m x.val := by linarith [x.2]
    simp only
    rw [neg_sq, Real.sq_sqrt h]; ring⟩

theorem up_cont (m : ℕ) : Continuous (up m) := by
  unfold up
  apply Continuous.subtype_mk
  exact continuous_subtype_val.prodMk
    (Real.continuous_sqrt.comp (continuous_const.sub ((q_cont m).comp continuous_subtype_val)))

theorem down_cont (m : ℕ) : Continuous (down m) := by
  unfold down
  apply Continuous.subtype_mk
  exact continuous_subtype_val.prodMk
    (Real.continuous_sqrt.comp
      (continuous_const.sub ((q_cont m).comp continuous_subtype_val))).neg

theorem up_inj (m : ℕ) : Function.Injective (up m) := by
  intro x y h
  have := congrArg (fun z : C m => z.val.1) h
  exact Subtype.ext this

theorem down_inj (m : ℕ) : Function.Injective (down m) := by
  intro x y h
  have := congrArg (fun z : C m => z.val.1) h
  exact Subtype.ext this

end OMA.P340268

open OMA.S_mo_340268 OMA.P340268 in
theorem OMA.solution : type_of% @OMA.S_mo_340268.main := by
  intro m
  refine ⟨up m, down m, up_cont m, up_inj m, down_cont m, down_inj m, fun x hx => ?_, ?_⟩
  · apply Subtype.ext
    simp only [up, down, hx, sub_self, Real.sqrt_zero, neg_zero]
  · rintro ⟨H, hHc, hinj, h0, h1, hbd⟩
    let c : B m := ⟨0, by simp [q]⟩
    let φ : ℝ → ℝ := fun t => (H t c).val.2
    have hφc : Continuous φ := by
      have : Continuous (fun t : ℝ => H t c) :=
        hHc.comp (continuous_id.prodMk continuous_const)
      exact continuous_snd.comp (continuous_subtype_val.comp this)
    have hφ0 : φ 0 = 1 := by
      simp only [φ, h0, up, c]
      simp [q]
    have hφ1 : φ 1 ≤ 0 := by
      have hm : H 1 c ∈ Set.range (H 1) := ⟨c, rfl⟩
      rw [h1] at hm
      obtain ⟨y, hy⟩ := hm
      simp only [φ, ← hy, down]
      exact neg_nonpos.mpr (Real.sqrt_nonneg _)
    obtain ⟨t, ht, hφt⟩ : ∃ t ∈ Set.Icc (0:ℝ) 1, φ t = 0 := by
      have := intermediate_value_Icc' (zero_le_one' ℝ) hφc.continuousOn
      exact this ⟨hφ1, by rw [hφ0]; norm_num⟩
    have hq1 : q m (H t c).val.1 = 1 := by
      have := (H t c).2
      simp only [φ] at hφt
      rw [hφt] at this
      linarith
    let b : B m := ⟨(H t c).val.1, le_of_eq hq1⟩
    have hb : H t b = H t c := by
      rw [hbd t ht b hq1]
      apply Subtype.ext
      simp only [up, b, hq1, sub_self, Real.sqrt_zero]
      ext
      · rfl
      · simp only [φ] at hφt; rw [hφt]
    have hbc := hinj t ht hb
    have : q m b.val = q m c.val := by rw [hbc]
    simp only [b, c, hq1] at this
    simp [q] at this
