import Mathlib

/-! # General solution to system of stochastic linear differential equations
https://mathoverflow.net/questions/224660

This formalizes the additive-noise (second) system pathwise: N is the continuous
accumulated noise, and the displayed formula is variation of constants. -/
namespace OMA.S_mo_224660
open scoped Interval
abbrev V (n : ℕ) := Fin n → ℝ
abbrev M (n : ℕ) := V n →L[ℝ] V n

theorem main : ∀ (n : ℕ) (A F G : ℝ → M n) (b N X : ℝ → V n) (v : V n),
    Continuous A → Continuous b → Continuous N → N 0 = 0 →
    (∀ t, HasDerivAt F ((A t).comp (F t)) t) →
    (∀ t, HasDerivAt G (-((G t).comp (A t))) t) →
    F 0 = ContinuousLinearMap.id ℝ _ → G 0 = ContinuousLinearMap.id ℝ _ →
    (∀ t w, F t (G t w) = w) →
    ((X 0 = v ∧ ∀ t, HasDerivAt (fun s => X s - N s) (A t (X t) + b t) t) ↔
      ∀ t, X t = N t + F t (v + ∫ s in (0 : ℝ)..t, G s (A s (N s) + b s))) := by sorry
end OMA.S_mo_224660
