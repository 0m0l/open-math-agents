import OMAStatements.S_mo_231408
import Mathlib
open OMA.S_mo_231408

theorem OMA.solution : type_of% @OMA.S_mo_231408.main := by
  rintro ⟨W, _, hs, hd, hall⟩
  let f : H → ℝ := fun p => Real.log p.val.2
  have hf : Smooth f := by
    intro p
    refine ⟨fun q => Real.log q.2, ?_, Filter.Eventually.of_forall (fun _ => rfl)⟩
    exact contDiffAt_snd.log (ne_of_gt p.property)
  obtain ⟨c,w,hw,he⟩ := hall f hf
  have hval (p : H) : Real.log p.val.2 = c + w p := congrFun he p
  have hh : w ∘ dil - w = fun _ => Real.log 2 := by
    funext p
    change w (dil p) - w p = _
    have hp := hval (dil p)
    change Real.log (2 * p.val.2) = c + w (dil p) at hp
    rw [Real.log_mul (by norm_num) (ne_of_gt p.property)] at hp
    linarith [hval p]
  have hm := W.sub_mem (hs w hw) hw
  rw [hh] at hm
  exact (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2))) (hd _ hm)
