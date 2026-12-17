import OMAStatements.S_mo_179339
import Mathlib

namespace OMA.H179339
open OMA.S_mo_179339 Real

lemma lip (a b : ℝ) : |arctan a - arctan b| ≤ |a - b| := by
  have h : LipschitzWith 1 arctan := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_arctan x).differentiableAt)
    intro x
    rw [Real.deriv_arctan, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs]
    have : 0 < 1 + x^2 := by positivity
    rw [abs_of_pos (by positivity)]
    rw [div_le_one this]; nlinarith [sq_nonneg x]
  have := h.dist_le_mul a b
  simpa [Real.dist_eq] using this

theorem X : type_of% @OMA.S_mo_179339.main → False := by
  intro H
  have hZ : ZygmundOne Set.univ arctan := by
    refine ⟨(contDiff_arctan (n := 0)).continuous.continuousOn, ⟨π / 2, fun x _ => ?_⟩, ⟨2, fun x h _ _ _ _ => ?_⟩⟩
    · have := arctan_mem_Ioo x
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    · have h1 := lip (x + h) x
      have h2 := lip (x - h) x
      rw [show x + h - x = h by ring] at h1
      rw [show x - h - x = -h by ring, abs_neg] at h2
      calc |arctan (x + h) - 2 * arctan x + arctan (x - h)|
          = |(arctan (x + h) - arctan x) + (arctan (x - h) - arctan x)| := by ring_nf
        _ ≤ |arctan (x + h) - arctan x| + |arctan (x - h) - arctan x| := abs_add_le _ _
        _ ≤ 2 * |h| := by linarith
  have := H Set.univ (Set.Ioo (-(π / 2)) (π / 2)) arctan tan isOpen_univ isOpen_Ioo
    (fun x _ => arctan_mem_Ioo x) (fun _ _ => Set.mem_univ _)
    (fun x _ => tan_arctan x) (fun x hx => arctan_tan hx.1 hx.2)
    contDiff_arctan.contDiffOn (fun x _ => by rw [Real.deriv_arctan]; positivity) hZ
  obtain ⟨_, ⟨M, hM⟩, _⟩ := this
  have h1 := hM (arctan (|M| + 1)) (arctan_mem_Ioo _)
  rw [tan_arctan] at h1
  have h2 : 0 ≤ |M| := abs_nonneg M
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ |M| + 1)] at h1
  linarith [le_abs_self M]
end OMA.H179339

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179339.main) := OMA.H179339.X
