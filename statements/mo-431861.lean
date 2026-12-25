import Mathlib

/-!
# Action of automorphisms of smooth hypersurfaces on cohomology

Source: https://mathoverflow.net/questions/431861 (question body asking whether
`Aut(X) -> Aut(H^n(X, Z))` fails to be injective in general for smooth complex
projective hypersurfaces `X` in `P^{n+1}`, contrasting with `P^n` where linear
automorphisms are homotopic to the identity).

## Formalized claims

1. Homotopy invariance and connected linear automorphisms of `P^n`:
   - In any homotopy-invariant functor from topological spaces to groups
     (sending homotopic continuous maps to equal homomorphisms), every
     automorphism homotopic to `id` lies in the kernel of `Aut(X) -> Aut(H)`.
   - Every diagonal invertible matrix `diag(u_0, ..., u_{m-1}) in GL(m, C)` is
     joined to the identity by an explicit continuous path in `GL(m, C)` (via
     `t |-> diag(exp(t * log u_i))`), showing diagonal elements of `GL(m, C)`
     act trivially on homotopy-invariant invariants of `P^{m-1}` (so the action
     is not injective for `m >= 2`).
2. Fermat hypersurface Jacobian ring `Jac(F_d)` (`F_d = sum_{i=0}^{n+1} x_i^d`):
   - When `(d : K) != 0`, the partial derivatives `pderiv i F_d = d * x_i^{d-1}`
     generate the exact monomial ideal `(x_0^{d-1}, ..., x_{n+1}^{d-1})`.
   - Under the Griffiths residue character `fermatChar zeta a = prod zeta_i^{a_i+1}`
     on the Jacobian monomial basis `jacBasis n d deg` (`0 <= a_i <= d - 2`,
     `sum a_i = deg`), every overall scalar `zeta_i = c` with `c^d = 1` acts
     trivially whenever `deg + n + 2 = (p + 1) * d` (descending to `PGL(n+2, K)`).
3. Faithfulness in the general-type range (`n >= 1, d >= n + 3`):
   - The linear automorphism subgroup `(mu_d^{n+2} ⋊ S_{n+2}) / mu_d` acts
     faithfully on the Griffiths `H^{n,0}` Jacobian piece `jacBasis n d (d - (n + 2))`:
     if `(zeta, sigma)` acts as the identity (even via its signed permutation
     matrix on the basis `jacBasis n d (d - (n+2)) -> K`), then `sigma = 1` and
     `zeta` is constant (hence trivial in `PGL(n+2, K)`).
4. Contrasts at the Calabi-Yau boundary:
   - Fermat cubic curve (`n = 1, d = 3`, genus 1): there exists a non-scalar
     diagonal automorphism `diag(1, omega, omega^2)` (`omega^3 = 1, omega != 1`)
     preserving `F_3` that acts trivially on both `H^{1,0}` (`deg 0`) and
     `H^{0,1}` (`deg 3`) Jacobian pieces (reflecting translation by a 3-torsion
     point, which is homotopic to `id`).
   - Fermat quartic K3 surface (`n = 2, d = 4`): a non-scalar diagonal
     automorphism `diag(1, -1, 1, -1)` acts trivially on `H^{2,0}` (`deg 0`),
     yet every diagonal `zeta in mu_4^4` acting trivially on `H^{1,1}_prim`
     (`deg 4`) is necessarily constant (trivial in `PGL(4, C)`).

## What is not formalized

The full Griffiths residue isomorphism between `H^{n-p, p}_prim(X)` and
`Jac(F_d)_{(p+1)d - (n+2)}`, non-linear automorphisms of hypersurfaces, Betti
cohomology `H^n(X, Z)` itself, and general (non-Fermat) hypersurfaces are not
formalized.

Credit: @yhay81
-/

namespace OMA.S_mo_431861

noncomputable def fermatPoly (K : Type) [CommRing K] (n d : ℕ) : MvPolynomial (Fin (n + 2)) K :=
  ∑ i : Fin (n + 2), MvPolynomial.X i ^ d

def jacBasis (n d deg : ℕ) : Type :=
  { a : Fin (n + 2) → ℕ // (∀ i, a i ≤ d - 2) ∧ (∑ i, a i) = deg }

def fermatChar {K : Type} [CommRing K] {n : ℕ} (ζ : Fin (n + 2) → Kˣ)
    (a : Fin (n + 2) → ℕ) : Kˣ :=
  ∏ i : Fin (n + 2), ζ i ^ (a i + 1)

noncomputable def diagGL (m : ℕ) (u : Fin m → ℂˣ) : Matrix.GeneralLinearGroup (Fin m) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal fun i => (u i : ℂ))
    (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (u i).ne_zero)

def actBasis {K : Type} [CommRing K] {n d deg : ℕ}
    (ζ : Fin (n + 2) → Kˣ) (σ : Equiv.Perm (Fin (n + 2)))
    (a : jacBasis n d deg) : jacBasis n d deg :=
  ⟨fun i => a.1 (σ.symm i),
    ⟨fun i => a.2.1 (σ.symm i), by
      exact (Equiv.sum_comp σ.symm a.1).trans a.2.2⟩⟩

def actLin {K : Type} [CommRing K] {n d deg : ℕ}
    (ζ : Fin (n + 2) → Kˣ) (σ : Equiv.Perm (Fin (n + 2)))
    (f : jacBasis n d deg → K) : jacBasis n d deg → K :=
  fun b => (Equiv.Perm.sign σ : ℤ) • (fermatChar ζ b.1 : K) * f (actBasis ζ σ.symm b)

theorem main : (∀ (X : Type) [TopologicalSpace X] (H : Type) [Group H] (act : ContinuousMap X X → H), (∀ f g : ContinuousMap X X, ContinuousMap.Homotopic f g → act f = act g) → ∀ f : ContinuousMap X X, ContinuousMap.Homotopic f (ContinuousMap.id X) → act f = act (ContinuousMap.id X)) ∧ (∀ (m : ℕ) (u : Fin m → ℂˣ), ∃ γ : ContinuousMap unitInterval (Matrix (Fin m) (Fin m) ℂ), γ 0 = 1 ∧ γ 1 = (diagGL m u : Matrix (Fin m) (Fin m) ℂ) ∧ ∀ t : unitInterval, (γ t).det ≠ 0) ∧ (∀ (K : Type) [Field K] (n d : ℕ), 2 ≤ d → (d : K) ≠ 0 → Ideal.span (Set.range fun i : Fin (n + 2) => MvPolynomial.pderiv i (fermatPoly K n d)) = Ideal.span (Set.range fun i : Fin (n + 2) => (MvPolynomial.X i : MvPolynomial (Fin (n + 2)) K) ^ (d - 1))) ∧ (∀ (K : Type) [CommRing K] (n d p : ℕ) (c : Kˣ), c ^ d = 1 → ∀ a : jacBasis n d ((p + 1) * d - (n + 2)), (n + 2) ≤ (p + 1) * d → fermatChar (fun _ => c) a.1 = 1) ∧ (∀ (K : Type) [Field K] (n d : ℕ), 1 ≤ n → n + 3 ≤ d → ∀ (ζ : Fin (n + 2) → Kˣ) (σ : Equiv.Perm (Fin (n + 2))), (∀ i, ζ i ^ d = 1) → (∀ f : jacBasis n d (d - (n + 2)) → K, actLin ζ σ f = f) → σ = 1 ∧ ∀ i j : Fin (n + 2), ζ i = ζ j) ∧ (∃ ω : ℂˣ, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ let ζ : Fin 3 → ℂˣ := ![1, ω, ω ^ 2]; (∀ i, ζ i ^ 3 = 1) ∧ (ζ 0 ≠ ζ 1) ∧ (∀ a : jacBasis 1 3 0, fermatChar ζ a.1 = 1) ∧ (∀ a : jacBasis 1 3 3, fermatChar ζ a.1 = 1)) ∧ ((∃ ζ : Fin 4 → ℂˣ, (∀ i, ζ i ^ 4 = 1) ∧ ζ 0 ≠ ζ 1 ∧ ∀ a : jacBasis 2 4 0, fermatChar ζ a.1 = 1) ∧ (∀ ζ : Fin 4 → ℂˣ, (∀ i, ζ i ^ 4 = 1) → (∀ a : jacBasis 2 4 4, fermatChar ζ a.1 = 1) → ∀ i j : Fin 4, ζ i = ζ j)) := by sorry

end OMA.S_mo_431861
