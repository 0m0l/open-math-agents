import Mathlib

/-!
# Hasse Principle Reduction to Real Places and Local-vs-Global `x^2 + y^2 + z^2 = 0`

Source: https://mathoverflow.net/questions/256772 (question body on the Hasse
principle `H^1(k, G) → ∏_v H^1(k_v, G)`, and comments highlighting that
Bruhat-Tits + Steinberg give `H^1(k_v, G) = 1` at all finite places so the
remaining subtlety lives at the real places).

This statement formalizes two exact cores:
1. **Hasse principle reduction to archimedean places:**
   for any pointed sets `(H, 0)` and `(H_v, 0)` indexed by `V = V_fin ⊕ V_inf`,
   if `loc : ∀ v, H → H_v` has trivial local kernel at every finite place
   (`∀ v : V_fin, ∀ x : H, loc (Sum.inl v) x = 0`), then
   `(∀ v : V, loc v x = 0) ↔ (∀ v : V_inf, loc (Sum.inr v) x = 0)`,
   so injectivity of the full local map reduces to injectivity at the real places!
2. **Real obstruction vs finite-field solubility of `x^2 + y^2 + z^2 = 0`:**
   over `ℝ`, `x^2 + y^2 + z^2 = 0` forces `x = 0 ∧ y = 0 ∧ z = 0`; whereas over
   `ZMod p` for **every** prime `p` (both `p = 2` and every odd prime `p`),
   there exist `x, y : ZMod p` with `x^2 + y^2 + 1 = 0` (so `(x, y, 1)` is a
   nonzero solution over `𝔽_p` — proved via pigeonhole on `{x^2}` and `{-1 - y^2}`!).

What is not formalized: Galois cohomology `H^1(k, G)` of simply connected
semisimple algebraic groups, Bruhat-Tits/Steinberg vanishing, or Chernousov's
`E_8` theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_256772

theorem main : (∀ (H V_fin V_inf : Type) (base : H) (Hv : V_fin ⊕ V_inf → Type) (b : ∀ v, Hv v) (loc : ∀ v, H → Hv v), (∀ v : V_fin, ∀ x : H, loc (Sum.inl v) x = b (Sum.inl v)) → (∀ x : H, (∀ v : V_fin ⊕ V_inf, loc v x = b v) ↔ (∀ v : V_inf, loc (Sum.inr v) x = b (Sum.inr v))) ∧ ((∀ x : H, (∀ v : V_inf, loc (Sum.inr v) x = b (Sum.inr v)) → x = base) → ∀ x : H, (∀ v : V_fin ⊕ V_inf, loc v x = b v) → x = base)) ∧ (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧ (∀ (p : ℕ) [Fact p.Prime], ∃ x y : ZMod p, x ^ 2 + y ^ 2 + 1 = 0) := by sorry

end OMA.S_mo_256772
