import OMAReductions.R_oeis_a048820_R1

/-!
# Proof of Step H1 of `oeis-a048820.R1`

Evaluates any function `f` satisfying `IsMinkowskiQuestionMark f` at the
rational endpoints `5/12` and `3/7` via the Stern-Brocot functional equations
(`f (5/12) = 13/32 < 5/12` and `f (3/7) = 7/16 > 3/7`), then applies the
intermediate value theorem to `x ↦ f x - x` on `[5/12, 3/7]`.
-/

namespace OMA.ProofOeisA048820R1H1

open Set OMA.S_oeis_a048820

theorem prove_h1 : OMA.R_oeis_a048820_R1.H1 := by
  intro f ⟨hcont, _, h1, hsym, hleft⟩
  have h_1_2 : f (1 / 2) = 1 / 2 := by
    have h := hleft 1 ⟨by norm_num, by norm_num⟩
    norm_num [h1] at h
    exact h
  have h_1_3 : f (1 / 3) = 1 / 4 := by
    have h := hleft (1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num [h_1_2] at h
    exact h
  have h_1_4 : f (1 / 4) = 1 / 8 := by
    have h := hleft (1 / 3) ⟨by norm_num, by norm_num⟩
    norm_num [h_1_3] at h
    exact h
  have h_3_4 : f (3 / 4) = 7 / 8 := by
    have h := hsym (1 / 4) ⟨by norm_num, by norm_num⟩
    norm_num [h_1_4] at h
    exact h
  have h_3_7 : f (3 / 7) = 7 / 16 := by
    have h := hleft (3 / 4) ⟨by norm_num, by norm_num⟩
    norm_num [h_3_4] at h
    exact h
  have h_2_3 : f (2 / 3) = 3 / 4 := by
    have h := hsym (1 / 3) ⟨by norm_num, by norm_num⟩
    norm_num [h_1_3] at h
    exact h
  have h_2_5 : f (2 / 5) = 3 / 8 := by
    have h := hleft (2 / 3) ⟨by norm_num, by norm_num⟩
    norm_num [h_2_3] at h
    exact h
  have h_2_7 : f (2 / 7) = 3 / 16 := by
    have h := hleft (2 / 5) ⟨by norm_num, by norm_num⟩
    norm_num [h_2_5] at h
    exact h
  have h_5_7 : f (5 / 7) = 13 / 16 := by
    have h := hsym (2 / 7) ⟨by norm_num, by norm_num⟩
    norm_num [h_2_7] at h
    exact h
  have h_5_12 : f (5 / 12) = 13 / 32 := by
    have h := hleft (5 / 7) ⟨by norm_num, by norm_num⟩
    norm_num [h_5_7] at h
    exact h
  have hab : (5 / 12 : ℝ) ≤ 3 / 7 := by norm_num
  have hsub : Icc (5 / 12 : ℝ) (3 / 7) ⊆ Icc 0 1 := fun _ hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hgcont : ContinuousOn (fun x : ℝ => f x - x) (Icc (5 / 12) (3 / 7)) :=
    (hcont.mono hsub).sub continuousOn_id
  have h0mem : (0 : ℝ) ∈ Icc (f (5 / 12) - 5 / 12) (f (3 / 7) - 3 / 7) := by
    rw [h_5_12, h_3_7]
    constructor <;> norm_num
  obtain ⟨x, hxIcc, hgx⟩ := intermediate_value_Icc hab hgcont h0mem
  have hfx : f x = x := sub_eq_zero.mp hgx
  have hne1 : x ≠ 5 / 12 := by
    rintro rfl
    linarith [h_5_12, hfx]
  have hne2 : x ≠ 3 / 7 := by
    rintro rfl
    linarith [h_3_7, hfx]
  exact ⟨x, ⟨lt_of_le_of_ne hxIcc.1 hne1.symm, lt_of_le_of_ne hxIcc.2 hne2⟩, hfx⟩

end OMA.ProofOeisA048820R1H1

theorem OMA.solution : OMA.R_oeis_a048820_R1.H1 :=
  OMA.ProofOeisA048820R1H1.prove_h1
