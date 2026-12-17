import Mathlib
/-! # Bijection between conjugacy classes and irreducible representations of Weyl groups
https://mathoverflow.net/questions/270916

Outer-equivariance obstruction for the Weyl group of type A₁ × A₁ × A₁. In this abelian group classes are singletons and complex irreducibles are the linear characters.
-/
namespace OMA.S_mo_270916
abbrev V := Fin 3 → ZMod 2
abbrev W := Multiplicative V
abbrev CharW := W →* ℂˣ
theorem main : ¬ ∃ e : W ≃ CharW, ∀ (a : W ≃* W) (x y : W), e (a x) (a y) = e x y := by sorry
end OMA.S_mo_270916
