import Mathlib

/-!
Source: https://mathoverflow.net/questions/371050

The question asks for the completion of real essentially bounded functions on the
unit interval in the dual norm induced by integration against functions of bounded
variation. Taking the primitive identifies it with the continuous functions vanishing
at the left endpoint, with the uniform norm.

We use the Stieltjes representation of BV up to almost everywhere equality. A test
function is the tail of a finite signed measure on the interval. The right endpoint
atom supplies its constant term. The BV norm is total variation of that measure,
minimized over representatives, an equivalent norm to the usual BV norm. Its unit
ball is given by differences of two positive tails whose combined mass is at most one.
This makes the functional in the question the ordinary Lebesgue pairing below.
The question has a comment suggesting integration by parts and no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_371050

open MeasureTheory Set
open scoped ENNReal

abbrev I := Set.Icc (0 : ℝ) 1
noncomputable abbrev m := volume.restrict (Set.Icc (0 : ℝ) 1)
noncomputable abbrev LInf := Lp ℝ ∞ m

noncomputable def tail (μ : Measure I) (x : ℝ) : ℝ :=
  μ.real {t | x ≤ (t : ℝ)}

noncomputable def dualNorm (f : LInf) : ℝ :=
  sSup {v : ℝ | ∃ (μ ν : Measure I), μ univ + ν univ ≤ 1 ∧
    v = |∫ x, f x * (tail μ x - tail ν x) ∂m|}

theorem main : ∃ J : LInf →ₗ[ℝ] C(I, ℝ),
    (∀ f t, J f t = ∫ x in 0..(t : ℝ), f x) ∧
    (∀ f, ‖J f‖ = dualNorm f) ∧
    closure (Set.range J) = {F | F (0 : I) = 0} := by
  sorry

end OMA.S_mo_371050
