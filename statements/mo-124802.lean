import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Nat.Prime.Defs

/-!
# Decomposition Theorem for Principally Polarized Abelian Varieties in Positive Characteristic (MO 124802)

Given a principally polarized abelian variety `(X, L)` of dimension `g` over an algebraically closed
field of characteristic `p > 0`, with linear system decomposition `|L| = |M| + F_1 + ... + F_r`
and effective/nef summands `N_0 = M`, `N_l = O_X(F_l)` (`1 <= l <= r`), we model the polarization
homomorphisms `phi_L : X ≃+ XDual` and `phi_{N_i} : X →+ XDual`, the faithful l-adic Tate
representation `rho : EndSub →+* M_{2g}(ℤ)` (for an auxiliary prime `l ≠ p`), the positive-definite
Rosati metric `G`, and Mumford's Riemann-Roch identity `P(t)^2 = det(∑ t_i rho(e_i))` for the
homogeneous degree-`g` nef Euler characteristic polynomial `P ∈ ℚ[t_0, ..., t_r]` with `P(1,...,1) = 1`.

The main theorem proves that the Decomposition Theorem (Lange-Birkenhake Theorem 4.3.1 / Debarre
Theorem 3.3) holds in every prime characteristic `p > 0`:
1. The canonical product morphism `p = (p_0, ..., p_r) : X →+ ∀ i, X ⧸ (phiN i).ker` is an
   isomorphism (bijective group homomorphism).
2. Each `phiN i` descends to a principal polarization isomorphism
   `phiBar i : (X ⧸ (phiN i).ker) ≃+ (phiN i).range`, the dual product map
   `(∀ i, (phiN i).range) →+ XDual` is an isomorphism, and `phiL` equals the pullback of the
   product polarization along `p`.
3. The endomorphisms `e_i = phiL⁻¹ ∘ phiN i` are pairwise orthogonal idempotents summing to `id_X`,
   and there exist factor dimensions `d : Fin (r + 1) → ℕ` with `∑ i, d i = g` such that each
   `rho(e_i)` has characteristic polynomial `X^(2g - 2 d i) * (X - 1)^(2 d i)`.
-/

namespace OMA.S_mo_124802

open Matrix MvPolynomial

/-- A principally polarized abelian variety `(X, L)` of dimension `g` in prime characteristic `p > 0`
equipped with an effective/nef polarization decomposition `L = N_0 ⊗ N_1 ⊗ ... ⊗ N_r`,
its faithful l-adic representation on `T_l(X)` (`l ≠ p`), its positive-definite Rosati metric,
and Mumford's Riemann-Roch polynomial `P(t) = χ(∑ t_i N_i)`. -/
structure PPAVDecomposition (p g r : ℕ) (X XDual : Type)
    [AddCommGroup X] [AddCommGroup XDual] where
  /-- Characteristic `p` is prime (`char k = p > 0`). -/
  p_prime : Nat.Prime p
  /-- Principal polarization isomorphism `φ_L : X ≃+ X̂`. -/
  phiL : X ≃+ XDual
  /-- Polarization homomorphisms `φ_{N_i} : X →+ X̂` for `N_0 = M` and `N_1, ..., N_r`. -/
  phiN : Fin (r + 1) → (X →+ XDual)
  /-- Additivity of polarizations: `∑ i, φ_{N_i} = φ_L`. -/
  phi_sum : ∀ x : X, ∑ i : Fin (r + 1), phiN i x = phiL x
  /-- Algebraic endomorphism subring `End(X) ⊆ End_ℤ(X)`. -/
  EndSub : Subring (AddMonoid.End X)
  /-- Each `e_i = φ_L⁻¹ ∘ φ_{N_i}` lies in the algebraic endomorphism ring `End(X)`. -/
  e_mem : ∀ i : Fin (r + 1),
    (phiL.symm.toAddMonoidHom.comp (phiN i) : AddMonoid.End X) ∈ EndSub
  /-- Faithful l-adic Tate representation `ρ : End(X) →+* M_{2g}(ℤ)` for a prime `l ≠ p`. -/
  rho : EndSub →+* Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ
  /-- Faithfulness of the l-adic representation (`Mumford, Abelian Varieties, §19`). -/
  rho_injective : Function.Injective rho
  /-- Rosati inner product matrix `G ∈ M_{2g}(ℚ)`. -/
  G : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ
  /-- Positive definiteness of the Rosati form on `V_l(X)`. -/
  G_posdef : ∀ v : Fin (2 * g) → ℚ, v ≠ 0 →
    0 < ∑ a : Fin (2 * g), ∑ b : Fin (2 * g), v a * G a b * v b
  /-- Rosati symmetry of each `e_i = φ_L⁻¹ ∘ φ_{N_i}` (`G E_i = E_iᵀ G`). -/
  E_rosati_symm : ∀ i : Fin (r + 1),
    G * (rho ⟨phiL.symm.toAddMonoidHom.comp (phiN i), e_mem i⟩).map (Int.cast : ℤ → ℚ) =
    ((rho ⟨phiL.symm.toAddMonoidHom.comp (phiN i), e_mem i⟩).map (Int.cast : ℤ → ℚ))ᵀ * G
  /-- Snapper-Kleiman / Riemann-Roch Euler characteristic polynomial `P(t) = χ(∑ t_i N_i)`. -/
  P : MvPolynomial (Fin (r + 1)) ℚ
  /-- `P` is homogeneous of degree `g = dim X`. -/
  P_homog : ∀ d ∈ P.support, ∑ i : Fin (r + 1), d i = g
  /-- Nefness of `N_0, ..., N_r`: every coefficient of `P` is non-negative. -/
  P_nonneg : ∀ d : Fin (r + 1) →₀ ℕ, 0 ≤ P.coeff d
  /-- Principal polarization condition: `P(1, ..., 1) = χ(L) = 1`. -/
  P_eval_one : MvPolynomial.eval (fun _ => (1 : ℚ)) P = 1
  /-- Mumford's Riemann-Roch degree formula `P(t)^2 = det(∑ t_i ρ(e_i))`. -/
  riemann_roch : P ^ 2 =
    (∑ i : Fin (r + 1),
      (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℚ) •
        (rho ⟨phiL.symm.toAddMonoidHom.comp (phiN i), e_mem i⟩).map
          (Int.cast : ℤ → MvPolynomial (Fin (r + 1)) ℚ)).det

/-- The endomorphism `e_i = φ_L⁻¹ ∘ φ_{N_i} ∈ End(X)`. -/
def PPAVDecomposition.endElem {p g r : ℕ} {X XDual : Type}
    [AddCommGroup X] [AddCommGroup XDual]
    (D : PPAVDecomposition p g r X XDual) (i : Fin (r + 1)) : D.EndSub :=
  ⟨D.phiL.symm.toAddMonoidHom.comp (D.phiN i), D.e_mem i⟩

/-- The canonical projection `p_i : X →+ X / ker(φ_{N_i})`. -/
def PPAVDecomposition.proj {p g r : ℕ} {X XDual : Type}
    [AddCommGroup X] [AddCommGroup XDual]
    (D : PPAVDecomposition p g r X XDual) (i : Fin (r + 1)) :
    X →+ (X ⧸ (D.phiN i).ker) :=
  QuotientAddGroup.mk' (D.phiN i).ker

/-- The canonical product morphism `(p_0, ..., p_r) : X →+ ∏_i (X / ker(φ_{N_i}))`. -/
def PPAVDecomposition.prodMap {p g r : ℕ} {X XDual : Type}
    [AddCommGroup X] [AddCommGroup XDual]
    (D : PPAVDecomposition p g r X XDual) :
    X →+ (∀ i : Fin (r + 1), X ⧸ (D.phiN i).ker) :=
  AddMonoidHom.pi D.proj

/-- The dual product morphism `∏_i im(φ_{N_i}) →+ X̂` given by summation of inclusions. -/
def PPAVDecomposition.dualProdMap {p g r : ℕ} {X XDual : Type}
    [AddCommGroup X] [AddCommGroup XDual]
    (D : PPAVDecomposition p g r X XDual) :
    (∀ i : Fin (r + 1), (D.phiN i).range) →+ XDual where
  toFun y := ∑ i : Fin (r + 1), (y i : XDual)
  map_zero' := by simp
  map_add' y z := by
    change ∑ i : Fin (r + 1), ((y i : XDual) + (z i : XDual)) =
      (∑ i : Fin (r + 1), (y i : XDual)) + ∑ i : Fin (r + 1), (z i : XDual)
    exact Finset.sum_add_distrib

/-- Decomposition Theorem for principally polarized abelian varieties in positive characteristic
(MO 124802 / Debarre Theorem 3.3 / Lange-Birkenhake Theorem 4.3.1 in char `p > 0`). -/
theorem main :
    ∀ (p g r : ℕ) (X XDual : Type) [AddCommGroup X] [AddCommGroup XDual]
      (D : PPAVDecomposition p g r X XDual),
      Function.Bijective D.prodMap ∧
      Function.Bijective D.dualProdMap ∧
      (∃ (phiBar : ∀ i : Fin (r + 1), (X ⧸ (D.phiN i).ker) ≃+ (D.phiN i).range),
        (∀ i : Fin (r + 1), ∀ x : X,
          ((phiBar i (D.proj i x) : (D.phiN i).range) : XDual) = D.phiN i x) ∧
        (∀ x : X, D.dualProdMap (fun i => phiBar i (D.prodMap x i)) = D.phiL x)) ∧
      (∀ i : Fin (r + 1), D.endElem i * D.endElem i = D.endElem i) ∧
      (∀ i j : Fin (r + 1), i ≠ j → D.endElem j * D.endElem i = 0) ∧
      (∃ d : Fin (r + 1) → ℕ,
        (∑ i : Fin (r + 1), d i = g) ∧
        ∀ i : Fin (r + 1),
          ((D.rho (D.endElem i)).map (Int.cast : ℤ → ℚ)).charpoly =
            Polynomial.X ^ (2 * g - 2 * d i) * (Polynomial.X - 1 : Polynomial ℚ) ^ (2 * d i)) := by
  sorry

end OMA.S_mo_124802
