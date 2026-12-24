import Mathlib

/-!
# Standard Clifford Lagrangian Torus, Disk Areas, and FOOO Superpotential Critical Points

Source: https://mathoverflow.net/questions/157652
(Question body: a standard Lagrangian torus `L` in a Darboux chart `U` of a compact symplectic
manifold `X`, asking whether `H^1(L)` is weakly unobstructed in the sense of Fukaya-Oh-Ohta-Ono,
citing Lagrangian torus orbits in toric manifolds.)

What is formalized here (exact Clifford torus geometry and the toric `CP^n` superpotential):
1. Standard Clifford torus `clifford n r theta : Fin n -> C` (`theta |-> (r_j * e^{i theta_j})_j`)
   in `(C^n, omega_std)` where `omega_std u v = sum_j (u_j.re * v_j.im - u_j.im * v_j.re)`:
   - Exact Lagrangian condition: `omega_std (d_j clifford) (d_k clifford) = 0` for all `j, k`
     and all angles `theta`.
   - Containment in the Darboux ball of radius `sqrt (sum_j r_j^2)`:
     `sum_j Complex.normSq (clifford n r theta j) = sum_j (r_j)^2` identically for all `theta`.
   - Non-degeneracy of the immersion (`r_j > 0 -> d_j clifford != 0`) and exact `2*pi`-periodicity
     in every angle coordinate.
2. Exact symplectic area of every standard holomorphic coordinate disk `D_j = {|z_j| <= r_j}`:
   - `int_0^{r_j} int_0^{2*pi} rho dphi d rho = pi * r_j^2 > 0`.
   - Equal-area monotonicity for the Clifford torus (`r_j = r` for all `j`): all `n` coordinate
     disks have identical positive area `pi * r^2`.
3. Exact Fukaya-Oh-Ohta-Ono (FOOO) Landau-Ginzburg superpotential for the Clifford torus in `CP^n`
   (`n >= 1`, `foooW n y = (sum_j y_j) + (prod_j y_j)^{-1}` on `(C*)^n`):
   - Exact partial derivative: `d_k foooW n y = 1 - (y_k * prod_j y_j)^{-1}` for all `k` and
     nonzero `y`.
   - Complete classification of critical points: `(forall k, d_k foooW n y = 0)` iff
     `(forall k, y_k = y_0) and (y_0)^{n + 1} = 1` (exactly the `n + 1` roots of unity!).
   - At every critical point `y`, the superpotential critical value equals `(n + 1) * y_0`
     (matching the weak unobstructedness scalar multiple of the unit!).

What is NOT formalized:
- The global A-infinity algebra `m_k` and whether a Darboux Lagrangian torus in an arbitrary
  non-toric compact symplectic manifold is weakly unobstructed (the open question in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_157652

open MeasureTheory

def sympC (n : ℕ) (u v : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, ((u j).re * (v j).im - (u j).im * (v j).re)

noncomputable def clifford (n : ℕ) (r θ : Fin n → ℝ) (j : Fin n) : ℂ :=
  (r j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)

noncomputable def cliffordTan (n : ℕ) (r θ : Fin n → ℝ) (k j : Fin n) : ℂ :=
  if j = k then (r k : ℂ) * Complex.I * Complex.exp ((θ k : ℂ) * Complex.I) else 0

noncomputable def foooW (n : ℕ) (y : Fin n → ℂ) : ℂ :=
  (∑ j : Fin n, y j) + (∏ j : Fin n, y j)⁻¹

theorem main : (∀ (n : ℕ) (r θ : Fin n → ℝ) (j k : Fin n), (∀ i, deriv (fun s : ℝ => clifford n r (Function.update θ k s) i) (θ k) = cliffordTan n r θ k i) ∧ sympC n (cliffordTan n r θ j) (cliffordTan n r θ k) = 0 ∧ (∑ i : Fin n, Complex.normSq (clifford n r θ i) = ∑ i : Fin n, (r i) ^ 2) ∧ clifford n r (Function.update θ k (θ k + 2 * Real.pi)) = clifford n r θ ∧ (0 < r k → cliffordTan n r θ k k ≠ 0)) ∧ (∀ (r : ℝ), 0 < r → ∫ ρ in (0 : ℝ)..r, (∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ) = Real.pi * r ^ 2 ∧ 0 < Real.pi * r ^ 2) ∧ (∀ (n : ℕ) (y : Fin (n + 1) → ℂ) (k : Fin (n + 1)), (∀ j, y j ≠ 0) → deriv (fun s : ℂ => foooW (n + 1) (Function.update y k s)) (y k) = 1 - (y k * ∏ j : Fin (n + 1), y j)⁻¹ ∧ ((∀ i, deriv (fun s : ℂ => foooW (n + 1) (Function.update y i s)) (y i) = 0) ↔ (∀ i, y i = y 0) ∧ (y 0) ^ (n + 2) = 1) ∧ ((∀ i, y i = y 0) → (y 0) ^ (n + 2) = 1 → foooW (n + 1) y = ((n + 2 : ℕ) : ℂ) * y 0)) := by sorry

end OMA.S_mo_157652
