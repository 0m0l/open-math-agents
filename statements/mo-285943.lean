import Mathlib

/-!
# Prequantizable Symplectic Forms, Lagrangian Subspaces, Pullback Curvature, and Torsion

Source: https://mathoverflow.net/questions/285943
(Question body: a symplectic manifold `(M, omega)` whose symplectic form is the curvature of a
connection `theta` on a principal circle bundle `P -> M`, and a Lagrangian embedding `iota : L -> M`
so that `iota^* omega = 0`, killing the real Chern class while possibly retaining a torsion class.)

What is formalized here (exact linear, differential, and algebraic core):
1. Standard symplectic form `stdOmega n u v = sum_{i<n} (u_i * v_{n+i} - u_{n+i} * v_i)` on
   `R^{2n}`, Liouville 1-form `liouvilleTheta n x v = sum_{i<n} x_i * v_{n+i}`, and Liouville
   vector field `liouvilleZ n x = (x_0, ..., x_{n-1}, 0, ..., 0)`:
   - Skew-symmetry and nondegeneracy of `stdOmega n`.
   - Exact Cartan / exterior derivative identity `D_u theta(v) - D_v theta(u) = stdOmega n u v`
     and contraction `stdOmega n (liouvilleZ n x) v = liouvilleTheta n x v`.
2. Lagrangian subspaces of `(R^{2n}, stdOmega n)`:
   - Every isotropic subspace `L <= R^{2n}` (`stdOmega n` vanishes on `L x L`) satisfies
     `dim L <= n` (via the standard compatible complex structure `J(x, y) = (-y, x)`).
   - The zero section `L_0 = {(x, 0)}` is isotropic of maximal dimension `n` (Lagrangian), and
     the Liouville 1-form vanishes identically on `L_0`.
3. Pullback curvature of a prequantization connection along a `C^2` map `iota : R^k -> R^{2n}`:
   - Defining the pullback 1-form components `A_j(q) = liouvilleTheta n (iota q) (d_j iota q)`,
     its curvature satisfies the exact identity
     `d_i A_j(q) - d_j A_i(q) = stdOmega n (d_i iota q) (d_j iota q)`
     by Schwarz symmetry of second partial derivatives.
   - Hence whenever `iota` is Lagrangian (isotropic tangent vectors), the pullback connection is
     flat (`d_i A_j - d_j A_i = 0`).
4. Torsion invisible to real cohomology:
   - For every integer `m >= 2`, the group `Z x ZMod m` contains the nonzero `m`-torsion element
     `(0, 1)`, and every additive homomorphism `phi : Z x ZMod m ->+ R` annihilates `(0, 1)`
     (modeling why vanishing real Chern class `iota^* omega = 0` does not kill integral torsion).

What is NOT formalized:
- Terminology/references for Lagrangian embeddings with vanishing torsion Chern class (the
  reference question asked in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_285943

def stdOmega (n : ℕ) (u v : Fin (2 * n) → ℝ) : ℝ :=
  ∑ i : Fin n, (u ⟨i.val, by omega⟩ * v ⟨n + i.val, by omega⟩ -
    u ⟨n + i.val, by omega⟩ * v ⟨i.val, by omega⟩)

def liouvilleTheta (n : ℕ) (x v : Fin (2 * n) → ℝ) : ℝ :=
  ∑ i : Fin n, x ⟨i.val, by omega⟩ * v ⟨n + i.val, by omega⟩

def liouvilleZ (n : ℕ) (x : Fin (2 * n) → ℝ) (j : Fin (2 * n)) : ℝ :=
  if j.val < n then x j else 0

noncomputable def pDeriv (k : ℕ) (j : Fin k) (f : (Fin k → ℝ) → ℝ) (q : Fin k → ℝ) : ℝ :=
  deriv (fun s => f (Function.update q j s)) (q j)

def zeroSec (n : ℕ) : Submodule ℝ (Fin (2 * n) → ℝ) where
  carrier := {x | ∀ i : Fin n, x ⟨n + i.val, by omega⟩ = 0}
  add_mem' ha hb i := by simp [ha i, hb i]
  zero_mem' _ := rfl
  smul_mem' r _ hx i := by simp [hx i]

theorem main : (∀ (n : ℕ) (x u v : Fin (2 * n) → ℝ), stdOmega n u v = -stdOmega n v u ∧ ((∀ w : Fin (2 * n) → ℝ, stdOmega n u w = 0) → u = 0) ∧ stdOmega n (liouvilleZ n x) v = liouvilleTheta n x v ∧ (deriv (fun s : ℝ => liouvilleTheta n (x + s • u) v) 0 - deriv (fun s : ℝ => liouvilleTheta n (x + s • v) u) 0 = stdOmega n u v)) ∧ (∀ (n : ℕ) (L : Submodule ℝ (Fin (2 * n) → ℝ)), (∀ u ∈ L, ∀ v ∈ L, stdOmega n u v = 0) → Module.finrank ℝ L ≤ n) ∧ (∀ (n : ℕ), (∀ u ∈ zeroSec n, ∀ v ∈ zeroSec n, stdOmega n u v = 0) ∧ Module.finrank ℝ (zeroSec n) = n ∧ (∀ x ∈ zeroSec n, ∀ v ∈ zeroSec n, liouvilleTheta n x v = 0)) ∧ (∀ (k n : ℕ) (ι : (Fin k → ℝ) → (Fin (2 * n) → ℝ)) (q : Fin k → ℝ) (i j : Fin k), ContDiff ℝ 2 ι → let dι := fun (a : Fin k) (p : Fin k → ℝ) (r : Fin (2 * n)) => pDeriv k a (fun y => ι y r) p; let A := fun (a : Fin k) (p : Fin k → ℝ) => liouvilleTheta n (ι p) (dι a p); (pDeriv k i (A j) q - pDeriv k j (A i) q = stdOmega n (dι i q) (dι j q)) ∧ (stdOmega n (dι i q) (dι j q) = 0 → pDeriv k i (A j) q - pDeriv k j (A i) q = 0)) ∧ (∀ (m : ℕ), 2 ≤ m → ((0 : ℤ), (1 : ZMod m)) ≠ 0 ∧ m • ((0 : ℤ), (1 : ZMod m)) = 0 ∧ ∀ φ : (ℤ × ZMod m) →+ ℝ, φ ((0 : ℤ), (1 : ZMod m)) = 0) := by sorry

end OMA.S_mo_285943
