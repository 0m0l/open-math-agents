import Mathlib
/-! # Lower bound for p-adic distance between roots
Source: https://mathoverflow.net/questions/73471

The question asks for an algorithm which, from an integral-coefficient power
series, returns a positive lower bound valid for every pair of distinct roots.
We formalize the stronger negative answer that such a bound cannot even be supplied by
an arbitrary function on the input power series. The case of the base field
ℚ₂ already suffices to disprove the general question. The question imposes no
nonvanishing hypothesis on its input. -/
namespace OMA.S_mo_73471

def IsRoot (f : PowerSeries (Padic 2)) (z : PadicComplex 2) : Prop :=
  HasSum (fun n : ℕ => ((PowerSeries.coeff n f : Padic 2) : PadicComplex 2) * z ^ n) 0

theorem main : ¬ ∃ B : PowerSeries (Padic 2) → ℝ,
    ∀ f, (∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) →
      0 < B f ∧
        ∀ x y : PadicComplex 2, IsRoot f x → IsRoot f y → x ≠ y →
          B f ≤ ‖x - y‖ := by sorry
end OMA.S_mo_73471
