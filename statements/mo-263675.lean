/-
Variations of Hodge structures of Calabi-Yau threefolds: weight-3 polarization and Lagrangian F^2

Source: https://mathoverflow.net/questions/263675
Quoting Bryant-Griffiths ("Some observations on the Infinitesimal Period Relations
for Regular Threefolds with Trivial Canonical Bundle"), the question considers
a family of Calabi-Yau threefolds X_s (s in S, dim S = h^{2,1} = m) carrying a
polarized weight-3 Hodge structure (H_Z, H^{p,q}, Q) with a nondegenerate
skew-symmetric bilinear form Q : H_Z tensor H_Z -> Z.

We formalize the exact weight-3 Hodge-number, symplectic-polarization,
Lagrangian Hodge filtration F^2, and topological Euler characteristic structure:
1. Weight-3 Calabi-Yau Hodge diamond arithmetic:
   With h^{3,0} = h^{0,3} = 1 and h^{2,1} = h^{1,2} = m:
   - b_3 = h^{3,0} + h^{2,1} + h^{1,2} + h^{0,3} = 2 * m + 2 (always even!),
   - dim F^2 = h^{3,0} + h^{2,1} = m + 1 = (1/2) * b_3,
   - for a strict CY3 (h^{1,0} = h^{2,0} = 0), topological Euler characteristic
     chi(X) = 2 * (h^{1,1} - h^{2,1}) (always even, mirror symmetry flips sign!).
2. Nondegenerate skew-symmetric bilinear forms force even dimension:
   For ANY finite-dimensional vector space V over a field K of char != 2
   (in particular Q, R, C) equipped with a matrix A : Matrix (Fin n) (Fin n) K
   satisfying A.transpose = -A and A.det != 0, the dimension n MUST be even!
   (Proof: det A = det A^T = det(-A) = (-1)^n det A; since det A != 0, (-1)^n = 1!)
3. Standard symplectic polarization Q_std on Q^{2(m+1)} modeling H^3(X, Q):
   Define Q_std(u, v) = sum_{i=0}^m (u_i * v_{m+1+i} - u_{m+1+i} * v_i).
   Prove:
   - Q_std is alternating / skew-symmetric (Q_std(u, v) = -Q_std(v, u) and Q_std(u, u) = 0);
   - Q_std is nondegenerate (forall v, Q_std(u, v) = 0 => u = 0);
   - The Hodge filtration subspace F^2 = {u | forall i >= m + 1, u_i = 0} is
     MAXIMAL ISOTROPIC (Lagrangian): Q_std vanishes identically on F^2 x F^2,
     every vector orthogonal to F^2 lies in F^2, and finrank F^2 = m + 1 = (1/2) * (2m + 2)!
4. Projective special-Kahler dimension count (Bryant-Griffiths period cone):
   The homogeneous cone over the period domain parameterizes the line
   H^{3,0} in H^3 (dim = 2m + 2 = 2(h^{2,1} + 1)), and projectivizing drops
   dim by 1 while Griffiths transversality leaves the local holomorphic
   variation of dimension m = h^{2,1} = dim S (matching the unobstructed
   Bogomolov-Tian-Todorov moduli space!).

Not formalized: Griffiths period-map differential equations and Legendre
prepotential construction on the Teichmuller universal covering.

Conventions: fields live in Type; matrices and vector spaces use Fin n.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_263675

/-- Standard skew-symmetric polarization form on Q^{2*(m+1)}. -/
def sympForm (m : ℕ) (u v : Fin (2 * (m + 1)) → ℚ) : ℚ :=
  ∑ i : Fin (m + 1),
    (u ⟨i.val, by omega⟩ * v ⟨m + 1 + i.val, by omega⟩ -
     u ⟨m + 1 + i.val, by omega⟩ * v ⟨i.val, by omega⟩)

/-- Maximal isotropic subspace F^2 = {u | u_{m+1+i} = 0 for all i} in Q^{2*(m+1)}. -/
def lagSub (m : ℕ) : Submodule ℚ (Fin (2 * (m + 1)) → ℚ) where
  carrier := {u | ∀ i : Fin (m + 1), u ⟨m + 1 + i.val, by omega⟩ = 0}
  add_mem' := fun {a b} ha hb i => by change a _ + b _ = 0; rw [ha i, hb i, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c {a} ha i => by change c * a _ = 0; rw [ha i, mul_zero]

theorem main : (∀ h11 m : ℕ, (1 + m + m + 1 = 2 * m + 2) ∧ (2 * (1 + m) = 2 * m + 2) ∧ (1 - 0 + (0 + h11 + 0) - (2 * m + 2) + (0 + h11 + 0) - 0 + 1 = 2 * ((h11 : ℤ) - (m : ℤ)))) ∧ (∀ (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K), (2 : K) ≠ 0 → A.transpose = -A → A.det ≠ 0 → Even n) ∧ (∀ (m : ℕ), (∀ u v : Fin (2 * (m + 1)) → ℚ, sympForm m u v = -sympForm m v u ∧ sympForm m u u = 0) ∧ (∀ u : Fin (2 * (m + 1)) → ℚ, (∀ v, sympForm m u v = 0) → u = 0) ∧ (∀ u v : Fin (2 * (m + 1)) → ℚ, u ∈ lagSub m → v ∈ lagSub m → sympForm m u v = 0) ∧ (∀ u : Fin (2 * (m + 1)) → ℚ, (∀ v ∈ lagSub m, sympForm m u v = 0) → u ∈ lagSub m) ∧ Module.finrank ℚ (lagSub m) = m + 1) := by sorry

end OMA.S_mo_263675
