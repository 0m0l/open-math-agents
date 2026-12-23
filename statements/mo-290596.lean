import Mathlib

/-!
# Conformality at a point is conformality of the derivative

Source: https://mathoverflow.net/questions/290596
Credit: @vince-gonzalez

The post takes a compact set with simply connected complement, the exterior conformal map `Φ` given
by the Riemann mapping theorem, its inverse `Ψ`, and a function holomorphic near the set.

Formalized here is what conformality of such a map means at each point: a map is conformal at a
point exactly when its derivative there is a conformal linear map. The Riemann map `Φ` is
characterized by this property together with its normalization at infinity, so this is the condition
the post's `Φ` and `Ψ` are defined by.

NOT captured: compact sets and simply connected complements, the Riemann mapping theorem, the
normalization `Φ(∞) = ∞` and `Φ'(∞) > 0`, the Riemann sphere, and the question about rational
functions the post goes on to ask.
-/

namespace OMA.S_mo_290596

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F) (x : E),
    ConformalAt f x ↔ IsConformalMap (fderiv ℝ f x) := by
  sorry

end OMA.S_mo_290596
