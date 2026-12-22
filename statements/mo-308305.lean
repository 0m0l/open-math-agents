import Mathlib

/-!
# Reciprocal of a nowhere-vanishing Sobolev function stays Sobolev
Source: https://mathoverflow.net/questions/308305

The asker wonders whether the inverse of a Riemannian metric of Sobolev class is again of the same
Sobolev class, and is unsure specifically about the reciprocal of a nowhere vanishing Sobolev
function (the determinant). We settle this doubt in the one-dimensional model, where a metric on
the compact interval `[0,1]` is a positive function `g` and its inverse is `1/g`.

`IsSobolev k f` says that `f` lies in the Sobolev space `H^k(0,1) = W^{k,2}(0,1)`: for `k = 0`,
`f` is square integrable on `[0,1]`; for `k+1`, `f` is the (continuous) primitive on `[0,1]` of a
function `f'` in `H^k`, i.e. `f'` is the weak derivative of `f`.

Claim: for every order `k+1 >= 1`, if `g` is in `H^{k+1}` and positive on `[0,1]`, then `1/g` is in
`H^{k+1}` again.
-/

namespace OMA.S_mo_308305

/-- Sobolev space `H^k(0,1)` via iterated weak derivatives (primitives). -/
def IsSobolev : ℕ → (ℝ → ℝ) → Prop
  | 0, f => MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1))
  | k + 1, f => ∃ f' : ℝ → ℝ, IsSobolev k f' ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t

theorem main : ∀ (k : ℕ) (g : ℝ → ℝ), IsSobolev (k + 1) g →
    (∀ x ∈ Set.Icc (0:ℝ) 1, 0 < g x) → IsSobolev (k + 1) (fun x => (g x)⁻¹) := by
  sorry

end OMA.S_mo_308305
