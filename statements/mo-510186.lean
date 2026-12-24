import Mathlib

/-!
# Explicit root number for twisted L-functions `ε(f ⊗ χ, 1/2)`

Source: https://mathoverflow.net/q/510186
Claim location: Question body (explicit expression for the root number `ε(f ⊗ χ, 1/2)`
where `χ mod q` is a primitive Dirichlet character and `f ∈ S*(N)` is a `GL₂` cusp newform
of level `N` and trivial nebentypus, plus the general nebentypus `ψ` case).

Formalized claims (Atkin–Lehner / Iwaniec–Kowalski twisted root-number formula when
`gcd(N, q) = 1`, built on Mathlib's `gaussSum` and `DirichletCharacter.IsPrimitive`):
1. Exact normalized Gauss-sum factor `g(χ)² / q` for any primitive `χ : DirichletCharacter ℂ q`:
   - `g(χ) · g(χ⁻¹) = χ(-1) · q`,
   - `‖g(χ)‖² = q` and `‖g(χ)² / q‖ = 1`,
   - `g(χ)² / q = χ(-1) · (g(χ) / g(χ⁻¹))`,
   - for real primitive `χ` (`χ² = 1`), `g(χ)² / q = χ(-1)`.
2. Twisted root-number formula `twistedEps N χ ε₀ = χ(N) · (g(χ)² / q) · ε₀`
   (for `f ∈ S*(N)` with trivial nebentypus and `gcd(N, q) = 1`):
   - unimodularity `‖twistedEps N χ ε₀‖ = 1` whenever `‖ε₀‖ = 1`,
   - exact quadratic-twist sign formula `twistedEps N χ ε₀ = χ(-N) · ε₀` for `χ² = 1`,
   - exact double-twist inversion `twistedEps N χ⁻¹ (twistedEps N χ ε₀) = ε₀`,
   - trivial-character recovery `twistedEps N 1 ε₀ = ε₀` at `q = 1`,
   - general nebentypus `ψ` extension `χ(N) · ψ(q) · (g(χ)² / q) · ε₀`, reducing to
     `twistedEps` when `ψ = 1` and inverting under `(ψ⁻¹, χ⁻¹)` when `gcd(N, q) = 1`.
3. Concrete witness at `q = 3` for the primitive odd quadratic character `χ₃`
   (`χ₃(-1) = -1`, `g(χ₃)² = -3`, `twistedEps N χ₃ ε₀ = -χ₃(N) · ε₀`).

Not formalized: the ramified case `gcd(N, q) > 1` (Atkin–Lehner / Pacetti local calculations)
and the analytic functional equation of `L(f ⊗ χ, s)`.
Credit: @yhay81
-/

namespace OMA.S_mo_510186

/-- The normalized twisted root number `ε(f ⊗ χ, 1/2) = χ(N) · (g(χ)² / q) · ε₀`
for `gcd(N, q) = 1` and trivial nebentypus. -/
noncomputable def twistedEps (N : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (eps0 : ℂ) : ℂ :=
  χ (N : ZMod q) * (gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ)) * eps0

/-- General nebentypus extension `χ(N) · ψ(q) · (g(χ)² / q) · ε₀` for `gcd(N, q) = 1`. -/
noncomputable def twistedEpsNeb {N q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ N) (χ : DirichletCharacter ℂ q) (eps0 : ℂ) : ℂ :=
  χ (N : ZMod q) * ψ (q : ZMod N) * (gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ)) * eps0

/-- The primitive odd quadratic character modulo `3` valued in `ℂ`. -/
def chi3 : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

theorem main :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = χ (-1) * (q : ℂ) ∧
      gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ) =
        χ (-1) * (gaussSum χ ZMod.stdAddChar / gaussSum χ⁻¹ ZMod.stdAddChar) ∧
      ‖gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ)‖ = 1) ∧
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ^ 2 = 1 →
      gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ) = χ (-1)) ∧
    (∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (eps0 : ℂ),
      χ.IsPrimitive → N.Coprime q → ‖eps0‖ = 1 →
      ‖twistedEps N χ eps0‖ = 1) ∧
    (∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (eps0 : ℂ),
      χ.IsPrimitive → χ ^ 2 = 1 →
      twistedEps N χ eps0 = χ (-(N : ZMod q)) * eps0) ∧
    (∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (eps0 : ℂ),
      χ.IsPrimitive → N.Coprime q →
      twistedEps N χ⁻¹ (twistedEps N χ eps0) = eps0) ∧
    (∀ (N : ℕ) (eps0 : ℂ),
      twistedEps N (1 : DirichletCharacter ℂ 1) eps0 = eps0) ∧
    (∀ (N q : ℕ) [NeZero N] [NeZero q] (ψ : DirichletCharacter ℂ N)
      (χ : DirichletCharacter ℂ q) (eps0 : ℂ),
      χ.IsPrimitive → N.Coprime q →
      twistedEpsNeb (1 : DirichletCharacter ℂ N) χ eps0 = twistedEps N χ eps0 ∧
      twistedEpsNeb ψ⁻¹ χ⁻¹ (twistedEpsNeb ψ χ eps0) = eps0) ∧
    (∀ (N : ℕ) (eps0 : ℂ),
      chi3.IsPrimitive ∧
      gaussSum chi3 ZMod.stdAddChar ^ 2 = -3 ∧
      twistedEps N chi3 eps0 = -chi3 (N : ZMod 3) * eps0) := by
  sorry

end OMA.S_mo_510186
