import Mathlib

/-!
# The ordinary cusp values of a stabilized weight-one Eisenstein series

Source: https://mathoverflow.net/questions/249392/eisenstein-series-of-weight-one

Let `ψ` be an odd primitive Dirichlet character of conductor `N`. Let `p` be a
prime not dividing `N` with `ψ(p) = 1`, the stated Frobenius condition. For the
weight-one Eisenstein series `E` attached to `(ψ, 1)`, the stabilization
`f(z) = E(z) - E(pz)` has value zero at every cusp represented by `γ∞` for
`γ ∈ Γ₀(p)`, on the curve for `Γ₁(N) ∩ Γ₀(p)`.

We use the complex classical cusp values, given by the limit of the weight-one
slash transform at infinity. Vanishing there is the ordinary cusp criterion in
the author's comment. The notation for the classical form is interpreted as
`M₁`, since the premise describes an Eisenstein series. We specify this series
by its normalized Fourier expansion: constant coefficient `L(ψ, 0) / 2`,
and coefficient `∑_{d ∣ n} ψ(d)` for each positive `n`. A change in the
nonzero scalar normalization does not affect vanishing.
-/

namespace OMA.S_mo_249392

open Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

noncomputable def coefficient {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  if n = 0 then ψ.LFunction 0 / 2 else ψ.zetaMul n

noncomputable def qParameter (z : ℍ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))

noncomputable def stabilization (p : ℕ) (E : ℍ → ℂ) : ℍ → ℂ :=
  fun z => E z - E (UpperHalfPlane.ofComplex ((p : ℂ) * (z : ℂ)))

theorem main :
    ∀ (N p : ℕ) [NeZero N], p.Prime → ¬ p ∣ N →
    ∀ (ψ : DirichletCharacter ℂ N), ψ.Odd → ψ.IsPrimitive → ψ (p : ZMod N) = 1 →
    ∀ (E : ModularForm (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 1),
    (∀ z : ℍ, HasSum (fun n : ℕ => coefficient ψ n * qParameter z ^ n) (E z)) →
    ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 p →
      IsZeroAtImInfty (stabilization p E ∣[(1 : ℤ)] γ) := by
  sorry

end OMA.S_mo_249392
