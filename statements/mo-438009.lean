import Mathlib

/-!
Source: https://mathoverflow.net/questions/438009

For a prime `p`, does a single function `(τ,z) ↦ Tₚ℘(τ,z)` recover
`(Tₚ f_{a/N,b/N})(τ)` at every torsion specialization
`z = (a/N)τ + b/N` of the Weierstrass function for `ℤτ + ℤ`?
Here a specialization at the zero class is excluded since it is a pole.
The question includes both `p ∤ N` and `p ∣ N`, as in the author's comment.

We use the weight-two double-coset operator for `Γ(N) diag(1,p) Γ(N)`,
also called `Uₚ` at levels divisible by `p`. The author's tentative
formula in the comments omits the weight-two factor on the finite terms
and the change of torsion coordinates on the additional term.

Here are the representatives and the resulting specialized formula.
For `0 ≤ j < p` use `[[1,Nj],[0,p]]`. Write `α = diag(1,p)`. The
subgroup `Γ(N) ∩ α⁻¹Γ(N)α` has the extra condition `pN ∣ b` on the
upper-right entry. If `p ∣ N`, the cosets are indexed by `b/N mod p`.
If `p ∤ N`, they are indexed by the line of the top row modulo `p`.
The first `p` representatives account for the lines with nonzero first
coordinate. For the other line take `σ diag(p,1)`, where
`σ = [[u,N],[Nv,p]]` and `pu - N²v = 1`. Indeed
`α⁻¹ σ diag(p,1) = [[pu,N],[Nv,1]] ∈ Γ(N)`.
The weight-two slash factors at the triangular representatives are
`1/p` and `p`. Under slash by `σ`, torsion row coordinates `(r,s)`
become `(ru+sNv,rN+sp)`: multiplication by `cx+d` carries the lattice
of `σ x` to the lattice of `x` and cancels the weight-two factor by
homogeneity of the Weierstrass series. The definition below directly
uses these specialized slash values.
-/

namespace OMA.S_mo_438009

open scoped UpperHalfPlane
open Complex

noncomputable def periods (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro x y h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_eq_mul, mul_zero, add_zero,
      Complex.zero_im] at hi
    have hx : x = 0 := (mul_eq_zero.mp hi).resolve_right τ.im_pos.ne'
    subst x
    simpa using h

noncomputable def wp (τ : ℍ) (z : ℂ) : ℂ :=
  (periods τ).weierstrassP z

noncomputable def torsionPoint (N : ℕ) (a b : ℤ) (τ : ℍ) : ℂ :=
  ((a : ℂ) / N) * (τ : ℂ) + (b : ℂ) / N

noncomputable def upper (p : ℕ) (hp : 0 < p) (t : ℤ) (τ : ℍ) : ℍ :=
  ⟨((τ : ℂ) + (t : ℂ)) / (p : ℂ), by
    rw [Complex.div_natCast_im]
    simpa using div_pos τ.im_pos (show (0 : ℝ) < p by exact_mod_cast hp)⟩

noncomputable def scale (p : ℕ) (hp : 0 < p) (τ : ℍ) : ℍ :=
  ⟨(p : ℂ) * (τ : ℂ), by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hp) τ.im_pos⟩

/-- The specialized weight-two Hecke value for the indicated principal level. -/
noncomputable def heckeValue (p : ℕ) (hp : 0 < p)
    (N : ℕ) (a b : ℤ) (τ : ℍ) : ℂ :=
  (∑ j ∈ Finset.range p,
    wp (upper p hp (N * (j : ℤ)) τ) (torsionPoint N a b (upper p hp (N * (j : ℤ)) τ))) / p +
  if p ∣ N then 0 else
    let x := scale p hp τ
    let u : ℤ := Nat.gcdA p (N ^ 2)
    let v : ℤ := -Nat.gcdB p (N ^ 2)
    (p : ℂ) * wp x (torsionPoint N (a * u + b * N * v) (a * N + b * p) x)

/-- Can a single function of `τ,z` for each prime recover the Hecke values
at all nonzero torsion specializations at each fixed positive level `N`? -/
theorem main :
    ∀ (p : ℕ) (hp : p.Prime) (N : ℕ), 0 < N → ∃ F : ℍ → ℂ → ℂ,
      ∀ (a b : ℤ) (τ : ℍ),
        torsionPoint N a b τ ∉ (periods τ).lattice →
        F τ (torsionPoint N a b τ) = heckeValue p hp.pos N a b τ := by
  sorry

end OMA.S_mo_438009
