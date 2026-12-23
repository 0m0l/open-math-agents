import Mathlib

/-!
# Algebraization of holomorphic functions of two variables

Source: https://mathoverflow.net/questions/330321
Credit: @huddster2000

The question: let `f : ℂ² → ℂ` be (a germ at `0` of) a holomorphic function. Is there a small
neighbourhood `U₀` of `0` and a holomorphic change of coordinates `g : U₀ → U` onto a
neighbourhood of `0` such that `f ∘ g⁻¹` is a polynomial function? By a theorem of N. Levinson
the answer is yes when the Weierstrass polynomial of `f` has a discriminant that does not
vanish identically. The asker then asks for an example of a germ that is not equivalent to a
germ of a polynomial in this sense.

`main` states that such an example exists (the negative answer to the general question); a
disproof shows that every germ can be algebraized.

Conventions:
* `ℂ²` is `ℂ × ℂ`; a germ at `0` of a holomorphic function is a function `ℂ × ℂ → ℂ` that is
  analytic at `0`, and only its values near `0` matter.
* A holomorphic change of coordinates at `0` is a map `g : ℂ × ℂ → ℂ × ℂ`, analytic at `0`, with
  `g 0 = 0` and invertible derivative at `0`; by the holomorphic inverse function theorem these
  are exactly the germs of biholomorphisms between neighbourhoods of `0`.
* `f ∘ g⁻¹ = P` near `0` for a polynomial `P` in two variables is written as `f = P ∘ g` near `0`.
-/

open Filter Topology

namespace OMA.S_mo_330321

/-- The germ of `f` at `0` becomes a polynomial after a holomorphic change of coordinates. -/
def IsAlgebraizable (f : ℂ × ℂ → ℂ) : Prop :=
  ∃ (g : ℂ × ℂ → ℂ × ℂ) (P : MvPolynomial (Fin 2) ℂ),
    AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ Function.Bijective (fderiv ℂ g 0) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), f x = MvPolynomial.eval ![(g x).1, (g x).2] P

/-- Some germ at `0` of a holomorphic function on `ℂ²` cannot be made polynomial by a local
holomorphic change of coordinates. -/
theorem main : ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ¬ IsAlgebraizable f := by
  sorry

end OMA.S_mo_330321
