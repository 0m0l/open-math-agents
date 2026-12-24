import Mathlib

/-!
The final sentence of MathOverflow 403723 explicitly asks whether the
algebraic de Rham cohomology is concentrated in the constants. For all
positive numbers of pairs of variables, the form dlog(q+1) gives a
nonzero class in degree one. The wedge product in the statement computes
the exterior differential of the displayed form by the rule
d(u⁻¹ du) = d(u⁻¹) ∧ du.

https://mathoverflow.net/questions/403723/de-rham-cohomology-of-a-specific-ring
-/
namespace OMA.S_mo_403723

abbrev Poly (n : ℕ) := MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ

noncomputable def quad (n : ℕ) : Poly n :=
  ∑ i : Fin (n + 1), MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)

noncomputable def denom (n k : ℕ) : Poly n := quad n + (k + 1 : ℕ)

noncomputable def denominators (n : ℕ) : Submonoid (Poly n) :=
  Submonoid.closure (Set.range (denom n))

abbrev A (n : ℕ) := Localization (denominators n)

noncomputable def u (n : ℕ) : A n := algebraMap (Poly n) (A n) (denom n 0)

abbrev Forms (n : ℕ) := KaehlerDifferential ℂ (A n)

noncomputable def d (n : ℕ) := KaehlerDifferential.D ℂ (A n)

theorem main : ∀ n : ℕ, ∃ v : A n, v * u n = 1 ∧
    ExteriorAlgebra.ι (A n) (d n v) * ExteriorAlgebra.ι (A n) (d n (u n)) = 0 ∧
    ∀ f : A n, d n f ≠ v • d n (u n) := by
  sorry

end OMA.S_mo_403723
