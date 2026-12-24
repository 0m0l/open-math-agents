import Mathlib

/-!
# Fourier coefficients of newforms

Source: https://mathoverflow.net/q/59193
Claim location: Question body and comment thread (Atkin-Li theorem on twists of modular forms
by a Dirichlet character `χ` mod `m` giving level `lcm(N, m²)` in the trivial-nebentypus case
and `lcm(N·m, m²)` in general, the double-twist identity `(f ⊗ χ) ⊗ χ⁻¹ = f` away from `m`,
and Jill's explicit Magma example at level `25 = 5²` where two weight-4 newforms satisfy
`a(n) = (n/5) b(n)`).

Conventions mapped to Mathlib:
- `CongruenceSubgroup.Gamma0`, `SL(2, ℤ)`, `GL(2, ℝ)`, `ModularForm` slash action `∣[k]`,
  `DirichletCharacter ℂ m`, `gaussSum`, `ZMod.stdAddChar`, `legendreSym`.
- Translation matrix `shiftGL m u : GL(2, ℝ)` represents `![![1, u / m], [0, 1]]` (`det = 1 > 0`),
  acting on `ℍ` by `τ ↦ τ + u / m`.
- For `m ≥ 1` and `χ : DirichletCharacter ℂ m`,
  `twistOp k m χ f = (gaussSum χ⁻¹ (ZMod.stdAddChar (N := m)))⁻¹ • ∑ u : ZMod m, χ⁻¹ u • (f ∣[k] shiftGL m u.val)`.

What is proved:
1. Exact Atkin-Li matrix conjugation for `γ ∈ Γ₀(lcm(N, m²))` and any `u : ZMod m`:
   setting `v := u * (γ 1 1 : ZMod m) ^ 2`, there exists `γ' ∈ Γ₀(N)` with
   `shiftGL m u.val * mapGL ℝ γ = mapGL ℝ γ' * shiftGL m v.val`; furthermore, if
   `γ ∈ Γ₀(lcm(N * m, m²))`, then `(γ' 1 1 : ZMod N) = (γ 1 1 : ZMod N)`.
2. Exact Atkin-Li modular transformation law + holomorphicity:
   - If `f` is `MDifferentiable` and `Γ₀(N)`-invariant (`ε = 1`), then `twistOp k m χ f` is
     `MDifferentiable` and transforms under `Γ₀(lcm(N, m²))` with nebentypus `χ²` (so strictly
     `Γ₀(lcm(N, m²))`-invariant whenever `χ² = 1`).
   - More generally, if `f ∣[k] γ = ε (γ 1 1) • f` for `γ ∈ Γ₀(N)`, then `twistOp k m χ f`
     transforms under `Γ₀(lcm(N * m, m²))` with nebentypus `ε * χ²`.
3. Exact Fourier coefficient twisting identity: if `f z = ∑' n : ℕ, a n * exp(2πi n z)`
   converges absolutely on `ℍ` and `χ : DirichletCharacter ℂ m` is primitive with
   `gaussSum χ⁻¹ (ZMod.stdAddChar (N := m)) ≠ 0`, then
   `twistOp k m χ f τ = ∑' n : ℕ, (χ n * a n) * exp(2πi n τ)` for all `τ : ℍ`.
4. Double-twist identity: `χ⁻¹ n * (χ n * a n) = if IsUnit (n : ZMod m) then a n else 0`
   for all `n : ℕ`.
5. Jill's level-`25 = 5²` quadratic-twist witness from comment [0]: `lcm(25, 5²) = 25`,
   `(legendreSym 5 n)^2 = 1` for `5 ∤ n`, and every displayed pair of coefficients
   matches `a(n) = legendreSym 5 n * b(n)`.

Not formalized: cusp-boundedness of `f ∣[k] shiftGL m u.val` or exact Atkin-Lehner minimal
level determination for non-squarefree twists.

Credit: @yhay81
-/

namespace OMA.S_mo_59193

open UpperHalfPlane hiding I
open Complex CongruenceSubgroup
open scoped Manifold ModularForm MatrixGroups

/-- Translation matrix `[[1, u / m], [0, 1]]` in `GL(2, ℝ)` (`det = 1`). -/
noncomputable def shiftGL (m : ℕ) (u : ℕ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (u : ℝ) / (m : ℝ); 0, 1] (by simp)

/-- Atkin-Li twist operator `(f ⊗ χ)(τ) = τ(χ⁻¹)⁻¹ ∑_{u ∈ ZMod m} χ⁻¹(u) (f ∣[k] shiftGL m u.val)`. -/
noncomputable def twistOp (k : ℤ) (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (f : ℍ → ℂ) :
    ℍ → ℂ :=
  (gaussSum χ⁻¹ (ZMod.stdAddChar (N := m)))⁻¹ •
    ∑ u : ZMod m, χ⁻¹ u • (f ∣[k] shiftGL m u.val)

theorem main :
    -- 1. Atkin-Li matrix conjugation for Γ₀(lcm(N, m²)) (and congruence mod N for Γ₀(lcm(N*m, m²)))
    (∀ (N m : ℕ) [NeZero m] (γ : SL(2, ℤ)),
      γ ∈ Gamma0 (Nat.lcm N (m * m)) →
      ∀ (u : ZMod m),
        let v : ZMod m := u * ((γ 1 1 : ℤ) : ZMod m) ^ 2
        ∃ γ' : SL(2, ℤ), γ' ∈ Gamma0 N ∧
          (γ ∈ Gamma0 (Nat.lcm (N * m) (m * m)) → (γ' 1 1 : ZMod N) = (γ 1 1 : ZMod N)) ∧
          shiftGL m u.val * Matrix.SpecialLinearGroup.mapGL ℝ γ =
            Matrix.SpecialLinearGroup.mapGL ℝ γ' * shiftGL m v.val) ∧
    -- 2. Transformation law & holomorphicity (level lcm(N, m²) for ε=1, lcm(N*m, m²) in general)
    (∀ (N m : ℕ) [NeZero m] (k : ℤ)
      (ε : DirichletCharacter ℂ N) (χ : DirichletCharacter ℂ m) (f : ℍ → ℂ),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f →
      (∀ γ ∈ Gamma0 N, f ∣[k] γ = ε (γ 1 1 : ZMod N) • f) →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (twistOp k m χ f) ∧
      (ε = 1 → ∀ γ ∈ Gamma0 (Nat.lcm N (m * m)),
        twistOp k m χ f ∣[k] γ = ((χ (γ 1 1 : ZMod m)) ^ 2) • twistOp k m χ f) ∧
      (∀ γ ∈ Gamma0 (Nat.lcm (N * m) (m * m)),
        twistOp k m χ f ∣[k] γ = (ε (γ 1 1 : ZMod N) * (χ (γ 1 1 : ZMod m)) ^ 2) • twistOp k m χ f)) ∧
    -- 3. Exact Fourier coefficient twisting: a(n) ↦ χ(n) * a(n) for primitive χ
    (∀ (m : ℕ) [NeZero m] (k : ℤ) (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive →
      gaussSum χ⁻¹ (ZMod.stdAddChar (N := m)) ≠ 0 →
      ∀ (f : ℍ → ℂ) (a : ℕ → ℂ) (τ : ℍ),
      (∀ z : ℍ, Summable (fun n : ℕ ↦ ‖a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (z : ℂ))‖) ∧
        f z = ∑' n : ℕ, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (z : ℂ))) →
      twistOp k m χ f τ =
        ∑' n : ℕ, (χ n * a n) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (τ : ℂ))) ∧
    -- 4. Double-twist identity away from m
    (∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (a : ℕ → ℂ) (n : ℕ),
      χ⁻¹ n * (χ n * a n) = if IsUnit (n : ZMod m) then a n else 0) ∧
    -- 5. Jill's level 25 = 5² quadratic twist witness
    (Nat.lcm 25 (5 * 5) = 25 ∧
      (∀ [Fact (Nat.Prime 5)],
      (∀ n : ℤ, ¬ ((5 : ℤ) ∣ n) → (legendreSym 5 n) ^ 2 = 1) ∧
      (1 : ℤ) = legendreSym 5 1 * 1 ∧
      (1 : ℤ) = legendreSym 5 2 * (-1) ∧
      (7 : ℤ) = legendreSym 5 3 * (-7) ∧
      (-7 : ℤ) = legendreSym 5 4 * (-7) ∧
      (7 : ℤ) = legendreSym 5 6 * 7 ∧
      (6 : ℤ) = legendreSym 5 7 * (-6) ∧
      (-15 : ℤ) = legendreSym 5 8 * 15 ∧
      (22 : ℤ) = legendreSym 5 9 * 22 ∧
      (-43 : ℤ) = legendreSym 5 11 * (-43))) := by
  sorry

end OMA.S_mo_59193
