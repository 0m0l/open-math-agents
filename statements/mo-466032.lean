import Mathlib

/-!
# An explicit Borel third cohomology generator for the cyclic group of order two

Source: https://mathoverflow.net/questions/466032

The question asks for an explicit measurable map from the cube of a compact
Lie group into ℝ/ℤ whose class generates the third Borel cohomology group.
It allows answers for individual groups. We take the cyclic group of order
two with its discrete topology, a zero-dimensional compact Lie group.

The generator is 1/2 modulo ℤ on the triple of nonidentity elements and zero
on all other triples. With trivial action on ℝ/ℤ, it is a measurable
3-cocycle, it is not a coboundary, and every measurable 3-cocycle differs
from an integer multiple of it by the coboundary of a measurable 2-cochain.
-/

namespace OMA.S_mo_466032

noncomputable section

abbrev G := ZMod 2
abbrev Coeff := AddCircle (1 : ℝ)

def BorelTwo (f : G → G → Coeff) : Prop :=
  Measurable (fun p : G × G => f p.1 p.2)

def BorelThree (f : G → G → G → Coeff) : Prop :=
  Measurable (fun p : G × G × G => f p.1 p.2.1 p.2.2)

def deltaTwo (f : G → G → Coeff) (a b c : G) : Coeff :=
  f b c - f (a + b) c + f a (b + c) - f a b

def IsThreeCocycle (f : G → G → G → Coeff) : Prop :=
  ∀ a b c d, f b c d - f (a + b) c d + f a (b + c) d -
    f a b (c + d) + f a b c = 0

def halfPeriod : Coeff := ((1 / 2 : ℝ) : Coeff)

def generator (a b c : G) : Coeff :=
  if a = 1 ∧ b = 1 ∧ c = 1 then halfPeriod else 0

theorem main :
    BorelThree generator ∧ IsThreeCocycle generator ∧
    (¬ ∃ f : G → G → Coeff, BorelTwo f ∧ ∀ a b c, generator a b c = deltaTwo f a b c) ∧
    ∀ w : G → G → G → Coeff, BorelThree w → IsThreeCocycle w →
      ∃ (n : ℤ) (f : G → G → Coeff), BorelTwo f ∧
        ∀ a b c, w a b c = n • generator a b c + deltaTwo f a b c := by
  sorry

end

end OMA.S_mo_466032
