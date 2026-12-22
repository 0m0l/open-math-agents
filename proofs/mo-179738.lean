import OMAStatements.S_mo_179738
import Mathlib

open OMA.S_mo_179738 in
theorem OMA.solution : type_of% @OMA.S_mo_179738.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro a b c ⟨h1, h2, h3, h4⟩
    refine ⟨fun x y hxy => ?_, ?_, ?_⟩
    · unfold plateau
      split_ifs <;> linarith
    · unfold plateau; norm_num
    · unfold plateau; norm_num
  · rintro a b c d e f ⟨h1, h2, h3, h4⟩ ⟨h5, h6, h7, h8⟩
    refine ⟨⟨by positivity, by nlinarith, by nlinarith, by nlinarith⟩, fun x => ?_⟩
    unfold plateau
    split_ifs <;> ring
  · rintro a b c ⟨h1, h2, h3, h4⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun x => ?_⟩
    unfold plateau
    split_ifs <;> first | ring1 | (exfalso; linarith)
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
    simp only at h
    have ha := congrFun h (3 / 10)
    have hb := congrFun h (1 / 2)
    have hc := congrFun h (7 / 10)
    unfold plateau at ha hb hc
    norm_num at ha hb hc
    rw [ha, hb, hc]
