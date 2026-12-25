import Mathlib

/-!
Source: https://mathoverflow.net/questions/447122
Credit: @Kay0k1

Local scalar regularization of a logarithmic pole with smooth positive background: log(u+e) decreases to log u off the pole and the radial Levi coefficient stays above the background. No global gluing or singular-space current theorem.
-/

namespace OMA.S_mo_447122

theorem main :
  ∀ (u c : ℝ), 0 < u → 0 < c →
    Filter.Tendsto (fun e : ℝ => Real.log (u+e)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.log u)) ∧
    ∀ e : ℝ, 0 < e →
      (∀ d : ℝ, 0 < d → d < e → Real.log (u+d) < Real.log (u+e)) ∧
      HasDerivAt (fun t : ℝ => c*t + t/(t+e)) (c+e/(u+e)^2) u ∧
      c < c+e/(u+e)^2 := by
  sorry

end OMA.S_mo_447122
