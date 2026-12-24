import Mathlib

/-!
# Modular S-matrix of Affine Lie Algebras and Orbit-Sum Quotienting

Source: https://mathoverflow.net/q/303557 (question body, eqs. (3.6)-(3.7) and
the SU(2) -> SO(3) = SU(2)/Z_2 example).

This statement formalizes the exact mathematical core of the Kac-Peterson
modular S-matrix formula and its Z_2 simple-current quotient (SO(3)_k):

1. General Kac-Peterson formula
   `S(lam, mu) = i^r * D^(-1/2) * sum_{w in W} eps(w) * exp(-2 pi i B(lam+rho, w(mu+rho))/h)`
   for a finite Weyl group `W` acting linearly preserving a symmetric bilinear
   form `B` and sign homomorphism `eps : W -> Z`: symmetry `S(lam, mu) = S(mu, lam)`,
   Weyl antisymmetry under shifted actions on both arguments, vanishing on walls
   fixed by an odd Weyl element, and complex-conjugation relation when `-1 in W`.
2. Exact specialization to `SU(2)_k` (`k >= 1`, `h = k + 2`, `W = Equiv.Perm (Fin 2)`):
   matches `su2S k lam mu = sqrt(2/(k+2)) * sin(pi*(lam+1)*(mu+1)/(k+2))`,
   which is symmetric, real, unitary/orthogonal on `0..k`, and satisfies the
   Z_2 simple-current rule `S_k(k - lam, mu) = (-1)^mu * S_k(lam, mu)`.
3. Exact Z_2 simple-current even-spin projection identity for all `lam, nu <= k`:
   `sum_{mu even <= k} S_k(lam, mu) * S_k(mu, nu) = (delta_{lam, nu} + delta_{k-lam, nu}) / 2`,
   showing norm-squared `1` for fixed points (`2*lam = k`) and `1/2` for size-2 orbits.
4. Exact fixed-point resolved unitary symmetric `3 x 3` modular S-matrix for
   `SO(3)_4 = SU(2)_4 / Z_2` (isomorphic to `SU(3)_1`), built from `su2S 4`,
   satisfying `S^T = S`, `S * S^H = 1`, and `S^2 = C` (charge conjugation swapping `1 <-> 2`).

What is not formalized: general simple-current extension theory for arbitrary
non-simply connected compact Lie groups `G/Gamma` beyond the Kac-Peterson
symmetries, the general `SU(2)_k -> SO(3)_k` even-spin orthogonality formula,
and the resolved `SO(3)_4` S-matrix; nor the modular T-matrix or Verlinde formula.

Credit: @yhay81
-/

namespace OMA.S_mo_303557

/-- General Kac-Peterson modular S-matrix entry for a finite group `W`,
sign map `eps`, action `act` preserving a symmetric bilinear form `B`,
positive-root count `r`, lattice index `D`, and shifted level `h`. -/
noncomputable def kacPetersonS {V : Type*} [AddCommGroup V] [Module ℝ V]
    {W : Type*} [Group W] [Fintype W]
    (eps : W → ℤ) (act : W → V → V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (r : ℕ) (D h : ℝ) (ρ lam mu : V) : ℂ :=
  Complex.I ^ r * ((D ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    ∑ w : W, (eps w : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((B (lam + ρ) (act w (mu + ρ)) / h : ℝ) : ℂ))

/-- Exact `SU(2)_k` Kac-Peterson modular S-matrix entry. -/
noncomputable def su2S (k lam mu : ℕ) : ℝ :=
  Real.sqrt (2 / ((k : ℝ) + 2)) *
    Real.sin (Real.pi * ((lam : ℝ) + 1) * ((mu : ℝ) + 1) / ((k : ℝ) + 2))

/-- Fixed-point resolved `3 x 3` modular S-matrix of `SO(3)_4 = SU(2)_4 / Z_2`,
with primaries `(0, 2+, 2-)`. -/
noncomputable def so3Level4S : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![(2 * su2S 4 0 0 : ℂ), (su2S 4 0 2 : ℂ), (su2S 4 0 2 : ℂ)],
    ![(su2S 4 0 2 : ℂ), ((su2S 4 2 2 : ℂ) + Complex.I) / 2, ((su2S 4 2 2 : ℂ) - Complex.I) / 2],
    ![(su2S 4 0 2 : ℂ), ((su2S 4 2 2 : ℂ) - Complex.I) / 2, ((su2S 4 2 2 : ℂ) + Complex.I) / 2]]

/-- Charge-conjugation matrix swapping the two fixed-point resolutions `2+` and `2-`. -/
def so3Level4C : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]

theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V]
        (W : Type) [Group W] [Fintype W]
        (eps : W →* ℤ) (act : W → V → V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
        (r : ℕ) (D h : ℝ) (ρ lam mu : V),
        (∀ x y, B x y = B y x) →
        (∀ w x y, B (act w x) (act w y) = B x y) →
        (∀ x, act 1 x = x) →
        (∀ u v x, act (u * v) x = act u (act v x)) →
        (∀ w, eps w = 1 ∨ eps w = -1) →
        kacPetersonS (fun w ↦ eps w) act B r D h ρ lam mu =
          kacPetersonS (fun w ↦ eps w) act B r D h ρ mu lam ∧
        (∀ w₀ : W,
          kacPetersonS (fun w ↦ eps w) act B r D h ρ (act w₀ (lam + ρ) - ρ) mu =
            (eps w₀ : ℂ) * kacPetersonS (fun w ↦ eps w) act B r D h ρ lam mu ∧
          kacPetersonS (fun w ↦ eps w) act B r D h ρ lam (act w₀ (mu + ρ) - ρ) =
            (eps w₀ : ℂ) * kacPetersonS (fun w ↦ eps w) act B r D h ρ lam mu) ∧
        (∀ w₀ : W, eps w₀ = -1 → act w₀ (lam + ρ) = lam + ρ →
          kacPetersonS (fun w ↦ eps w) act B r D h ρ lam mu = 0) ∧
        (∀ w₀ : W, (∀ x, act w₀ x = -x) →
          star (kacPetersonS (fun w ↦ eps w) act B r D h ρ lam mu) =
            (-1 : ℂ) ^ r * (eps w₀ : ℂ) *
              kacPetersonS (fun w ↦ eps w) act B r D h ρ lam mu)) ∧
    (∀ (k lam mu : ℕ), 1 ≤ k →
      let act2 : Equiv.Perm (Fin 2) → ℝ → ℝ := fun w x ↦ if w = 1 then x else -x
      let eps2 : Equiv.Perm (Fin 2) → ℤ := fun w ↦ Equiv.Perm.sign w
      let B2 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.mul ℝ ℝ
      kacPetersonS eps2 act2 B2 1 (2 * ((k : ℝ) + 2)) ((k : ℝ) + 2) 1 (lam : ℝ) (mu : ℝ) =
        (su2S k lam mu : ℂ) ∧
      su2S k lam mu = su2S k mu lam ∧
      (lam ≤ k → su2S k (k - lam) mu = (-1 : ℝ) ^ mu * su2S k lam mu)) ∧
    (∀ (k lam mu : ℕ), 1 ≤ k → lam ≤ k → mu ≤ k →
      (∑ nu ∈ Finset.range (k + 1), su2S k lam nu * su2S k nu mu =
        if lam = mu then 1 else 0) ∧
      (∑ nu ∈ (Finset.range (k + 1)).filter Even, su2S k lam nu * su2S k nu mu =
        ((if lam = mu then (1 : ℝ) else 0) + (if k - lam = mu then 1 else 0)) / 2)) ∧
    (so3Level4S.transpose = so3Level4S ∧
      so3Level4S * so3Level4S.conjTranspose = 1 ∧
      so3Level4S * so3Level4S = so3Level4C) := by
  sorry

end OMA.S_mo_303557
