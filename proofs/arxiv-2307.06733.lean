import OMAStatements.S_arxiv_2307_06733
import Mathlib

open OMA.S_arxiv_2307_06733

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06733.main := by
  intro m n A b c x hc hx hmin
  have h (a : ℝ) (ha : 0 ≤ a) := by
    let d := (1+a) • c
    have hd (i : Fin n) : d i = (1+a)*c i := rfl
    have hp (y : Fin n → ℝ) : dotProduct d y = (1+a)*dotProduct c y := by
      simp only [dotProduct, hd, Finset.mul_sum, mul_assoc]
    have hv : optimalValue A b d = (((1+a)*dotProduct c x : ℝ) : EReal) := by
      apply le_antisymm
      · rw [← hp]; exact sInf_le ⟨x,hx,rfl⟩
      · apply le_sInf
        rintro _ ⟨y,hy,rfl⟩
        dsimp only
        rw [hp]; exact_mod_cast mul_le_mul_of_nonneg_left (hmin y hy) (by linarith : 0 ≤ 1+a)
    have hw : worstValue A b c a = optimalValue A b d := by
      apply le_antisymm
      · apply sSup_le
        rintro _ ⟨e,he,rfl⟩
        rw [hv, ← hp]
        calc
          optimalValue A b e ≤ ((dotProduct e x : ℝ) : EReal) := sInf_le ⟨x,hx,rfl⟩
          _ ≤ _ := ?_
        apply EReal.coe_le_coe_iff.mpr
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (hx.2 i)
        rw [hd]; linarith [(he i).2]
      · apply le_sSup
        refine ⟨d, ?_, rfl⟩
        intro i; rw [hd]; constructor <;> nlinarith [mul_nonneg ha (hc i)]
    exact And.intro hw (hw.trans hv)
  refine ⟨h, ?_⟩
  have hh : HasDerivAt (fun a : ℝ => (1+a)*dotProduct c x) (dotProduct c x) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (dotProduct c x))
  apply hh.hasDerivWithinAt.congr
  · intro a ha; simp [(h a ha).2]
    rfl
  · simp [(h 0 le_rfl).2]
