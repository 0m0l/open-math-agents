import Mathlib

namespace OMA.S_mo_397463

open Complex MeasureTheory Set

/--
https://mathoverflow.net/questions/397463

Derive the modified Bessel integral for the oscillatory integral of Kunz
and Shapiro. We use equation 3.19 of the paper, b = 2 s q, so the pole
separation is lambda squared times b divided by four. The contour offset
is positive and smaller than that separation. The function Ione is the
modified Bessel function of the first kind of order one, defined by its
usual entire power series. Integrals are Lebesgue integrals in the real
variables y and t, with complex values. The question has no posted answer
on MathOverflow.
Credit: @mjkang-estrella
-/
noncomputable def series (z : ℂ) : ℂ :=
  ∑' k : ℕ, z^k / ((k.factorial : ℂ)*(k+1).factorial)

noncomputable def Ione (z : ℂ) := (z/2)*series ((z/2)^2)

theorem main : ∀ a b p l δ : ℝ, 0 < a → 0 < b → 0 < p → 0 < δ → δ < l^2*b/4 →
    (1/(2*(Real.pi:ℂ))) * (∫ y : ℝ,
      exp (I*b*((y:ℂ)-I*δ)) * (exp (-I*a/((y:ℂ)-I*δ))-1) /
      (4*(Real.pi:ℂ)*p*((y:ℂ)+I*(l^2*b/4-δ))^2)) =
    -(b:ℂ)^2/(4*(Real.pi:ℂ)*p) * Real.sqrt (a/b) *
      ∫ t : ℝ in Ioi 0, (t:ℂ)/Real.sqrt (t+1) *
        Ione (2*Real.sqrt (a*b*(t+1))) * Real.exp (-t*(b^2*l^2/4)) := by
  sorry

end OMA.S_mo_397463

