import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1_H1_R2

-- Credit: @Cameron-Lyons
-- Local Taylor division in dimension one. A divided difference at the center
-- has value equal to the derivative, so it also records the second jet condition.

open OMA.S_wp_fujita_conjecture Filter
open scoped Topology

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R2.H2 := by
  intro f p d hf hd hv hj
  let line : ℂ → Coordinates 1 := fun t _ => t
  have recover (z : Coordinates 1) : line (z 0) = z := by
    funext i
    exact congrArg z (Subsingleton.elim 0 i)
  have hl : AnalyticAt ℂ line (p 0) :=
    AnalyticAt.pi (f := fun _ : Fin 1 => id) (fun _ => analyticAt_id)
  have hp : AnalyticAt ℂ (fun z : Coordinates 1 => z 0) p :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt p
  obtain ⟨s, hs⟩ := hf.comp_of_eq hl (recover p)
  let g := f ∘ line
  have vanish : ∀ k < d, (Function.swap dslope (p 0))^[k] g (p 0) = 0 := by
    intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · change f (line (p 0)) = 0
      rw [recover, hv (by omega)]
    · change dslope g (p 0) (p 0) = 0
      have hline : HasDerivAt line (fun _ => 1) (p 0) :=
        hasDerivAt_pi.mpr (fun _ => hasDerivAt_id _)
      rw [dslope_same]
      exact (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (p 0)
        hline (recover p).symm).deriv.trans (hj (by omega))
  let q := (Function.swap dslope (p 0))^[d] g
  have hq : AnalyticAt ℂ q (p 0) :=
    (hs.has_fpower_series_iterate_dslope_fslope d).analyticAt
  refine ⟨fun z => q (z 0), hq.comp_of_eq hp rfl, Eventually.of_forall ?_⟩
  intro z
  have he : (z 0 - p 0) ^ d * q (z 0) = f (line (z 0)) :=
    pow_sub_smul_iterate_dslope_of_zero d vanish (z 0)
  rw [recover] at he
  exact he.symm
