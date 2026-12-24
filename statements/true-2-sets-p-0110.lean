import Mathlib

/-!
# True Λ(2) sets

Source: https://zbmath.org/?q=an:0708.43002
Credit: @SkylerIreland

For a real `p > 0`, call a set `S ⊆ ℤ` a `Λ(p)`-set if there is a real `q` with `0 < q < p` and a
constant `C > 0` such that `‖∑_{n∈T} a_n e^{2πinθ}‖_{L^p(𝕋)} ≤ C ‖∑_{n∈T} a_n e^{2πinθ}‖_{L^q(𝕋)}`
for every finite set `T ⊆ S` and every choice of complex coefficients `a_n`, where the `L^p` norm
is taken over one period with measure `1`. Call `S` a true `Λ(p)`-set if it is a `Λ(p)`-set and
it is not a `Λ(r)`-set for any real `r > p`. Does there exist a true `Λ(2)`-set?

`‖f‖_{L^p(𝕋)} = (∫_0^1 |f(θ)|^p dθ)^(1/p)`, also for exponents below `1`.
-/

namespace OMA.S_true_2_sets_p_0110

/-- `‖f‖_{L^p(𝕋)} = (∫_0^1 |f|^p)^(1/p)`. -/
noncomputable def Lp (p : ℝ) (f : ℝ → ℂ) : ℝ :=
  (∫ θ in (0 : ℝ)..1, ‖f θ‖ ^ p) ^ (1 / p)

/-- The trigonometric polynomial `∑_{n ∈ T} a_n e^{2πinθ}`. -/
noncomputable def trig (T : Finset ℤ) (a : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ T, a n * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (θ : ℂ)))

/-- `S` is a `Λ(p)`-set. -/
def IsLambda (p : ℝ) (S : Set ℤ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < p ∧ ∃ C : ℝ, 0 < C ∧ ∀ T : Finset ℤ, (T : Set ℤ) ⊆ S → ∀ a : ℤ → ℂ,
    Lp p (trig T a) ≤ C * Lp q (trig T a)

/-- `S` is a true `Λ(p)`-set: a `Λ(p)`-set that is no `Λ(r)`-set for any `r > p`. -/
def IsTrueLambda (p : ℝ) (S : Set ℤ) : Prop :=
  IsLambda p S ∧ ∀ r : ℝ, p < r → ¬ IsLambda r S

theorem main : ∃ S : Set ℤ, IsTrueLambda 2 S := by
  sorry

end OMA.S_true_2_sets_p_0110
