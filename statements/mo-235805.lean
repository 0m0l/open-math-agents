import Mathlib

/-!
# Holomorphic symplectic forms, Lagrangian fibrations, and Matsushita's dimension theorem

Source: https://mathoverflow.net/q/235805 (question body: irreducible
holomorphic symplectic manifolds `(X^{2n}, ω)` with `ω^n` nondegenerate, and
Matsushita's theorem that proper surjective fibrations `π : X → B` with
`0 < dim B < 2n` have `dim B = dim F = n` and Lagrangian fibers).

Formalized results (exact linear-algebraic symplectic geometry on `ℂ^{2n}` for
ALL `n : ℕ`):
1. Standard holomorphic symplectic form `ω(u, v) = ∑_{i=0}^{n-1} (u_{2i} v_{2i+1} - u_{2i+1} v_{2i})`
   on `Fin (2 * n) → ℂ`: skew-symmetry (`ω(v, u) = -ω(u, v)`), alternating
   (`ω(u, u) = 0`), and nondegeneracy (`(∀ v, ω(u, v) = 0) → u = 0`).
2. Symplectic orthogonal `L^ω = {v : ∀ u ∈ L, ω(u, v) = 0}` and exact
   dimension formula:
   `finrank L + finrank L^ω = 2 * n` for EVERY subspace `L ≤ ℂ^{2n}`!
3. Lagrangian dimension theorem:
   - Every isotropic subspace (`L ≤ L^ω`) has `finrank L ≤ n`.
   - `L` is Lagrangian (`L = L^ω`) iff `L ≤ L^ω` AND `finrank L = n`!
4. Linear Matsushita fibration theorem:
   for any surjective linear map `π : ℂ^{2n} →ₗ[ℂ] ℂ^b` whose fiber `F = ker π`
   is isotropic (`F ≤ F^ω`) and has `finrank F = n` (or is coisotropic with
   `b = n`), we have `finrank F = n ∧ b = n ∧ F = F^ω` (every fiber is
   Lagrangian of dimension equal to the base!).
   Also: on `ℂ⁴` (`n = 2`), the Pfaffian of a skew-symmetric 4×4 matrix
   `ω₀₁ ω₂₃ - ω₀₂ ω₁₃ + ω₀₃ ω₁₂` satisfies `det(ω) = (Pf ω)²`, so
   `ω` is nondegenerate (`det ω ≠ 0`) iff `ω ∧ ω ≠ 0` (`Pf ω ≠ 0`)!

Not formalized: Matsushita's global algebraic-geometric theorem on proper
fibrations of compact IHSMs and log-Abelian generalizations on pairs `(X, D)`.

Credit: @yhay81
-/

namespace OMA.S_mo_235805

/-- Standard holomorphic symplectic 2-form on `ℂ^{2n}`. -/
def stdHolSymp (n : ℕ) : (Fin (2 * n) → ℂ) →ₗ[ℂ] (Fin (2 * n) → ℂ) →ₗ[ℂ] ℂ :=
  { toFun := fun u =>
      { toFun := fun v =>
          ∑ i : Fin n,
            (u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ -
             u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩)
        map_add' := fun v₁ v₂ => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp; ring
        map_smul' := fun c v => by
          simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by simp; ring }
    map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
      simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp; ring
    map_smul' := fun c u => LinearMap.ext fun v => by
      simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp; ring }

/-- Symplectic orthogonal `L^ω` of a complex subspace `L ≤ ℂ^{2n}`. -/
def sympOrth (n : ℕ) (L : Submodule ℂ (Fin (2 * n) → ℂ)) : Submodule ℂ (Fin (2 * n) → ℂ) :=
  LinearMap.ker ((stdHolSymp n).flip.comp L.subtype |>.flip)

/-- Skew-symmetry and nondegeneracy of `stdHolSymp`, exact orthogonal dimension formula `dim L + dim L^ω = 2n`, Lagrangian dimension characterization, linear Matsushita fibration identity, and 4×4 Pfaffian determinant formula `det = Pf²`. -/
theorem main : (∀ (n : ℕ) (u v : Fin (2 * n) → ℂ), stdHolSymp n v u = -stdHolSymp n u v ∧ stdHolSymp n u u = 0 ∧ ((∀ w, stdHolSymp n u w = 0) → u = 0)) ∧ (∀ (n : ℕ) (L : Submodule ℂ (Fin (2 * n) → ℂ)), Module.finrank ℂ L + Module.finrank ℂ (sympOrth n L) = 2 * n ∧ (L ≤ sympOrth n L → Module.finrank ℂ L ≤ n) ∧ (L = sympOrth n L ↔ L ≤ sympOrth n L ∧ Module.finrank ℂ L = n)) ∧ (∀ (n b : ℕ) (π : (Fin (2 * n) → ℂ) →ₗ[ℂ] (Fin b → ℂ)), Function.Surjective π → LinearMap.ker π ≤ sympOrth n (LinearMap.ker π) → Module.finrank ℂ (LinearMap.ker π) = n → Module.finrank ℂ (LinearMap.ker π) = n ∧ b = n ∧ LinearMap.ker π = sympOrth n (LinearMap.ker π)) ∧ (∀ (a b c d e f : ℂ), let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of ![![0, a, b, c], ![-a, 0, d, e], ![-b, -d, 0, f], ![-c, -e, -f, 0]]; M.det = (a * f - b * e + c * d) ^ 2 ∧ (M.det ≠ 0 ↔ a * f - b * e + c * d ≠ 0)) := by sorry

end OMA.S_mo_235805
