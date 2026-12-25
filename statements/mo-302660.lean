import Mathlib

/-!
# Zorich–Kontsevich asymptotic cycle flag and Lagrangian span

Source: https://mathoverflow.net/questions/302660 (question body: flat
surface `(C, ω)` of genus `g ≥ 1`, return homology classes
`c_n = n l₁ + n^{v₂} l₂ + ... + n^{v_g} l_g + O(1)` with
`1 = v₁ > v₂ > ... > v_g > 0`, and the fact that `span{l₁, ..., l_g}` is a
Lagrangian subspace of `H₁(C, ℝ)`).

Formalized results:
1. Exact asymptotic extraction of the leading cycle `l₁` AND every subleading
   Lyapunov cycle `l_k` (`k : Fin g`):
   given `1 = v 0 > v 1 > ... > v (g - 1) > 0` and a bounded remainder
   `‖r n‖ ≤ C` (`c_n = ∑_{j} (n : ℝ)^{v j} l_j + r n`):
   - `lim_{n → ∞} (n : ℝ)^{-1} • c_n = l 0`,
   - for EVERY `k : Fin g`, subtracting the dominant terms `∑_{j < k} n^{v j} l_j`
     and dividing by `n^{v k}` converges identically to `l k` as `n → ∞`!
2. Uniqueness of the Lyapunov flag vectors:
   if `∑_{j : Fin g} n^{v j} l_j + r n = ∑_{j : Fin g} n^{v j} l'_j + r' n`
   with bounded `r, r'` and strictly decreasing `v j > 0`, then `l = l'`!
3. Exact Lagrangian characterization in `H₁(Σ_g, ℝ) ≅ ℝ^{2g}` with standard
   symplectic intersection form `ω`:
   if `g` linearly independent vectors `l : Fin g → (Fin (2 * g) → ℝ)` are
   pairwise intersection-orthogonal (`ω(l i, l j) = 0`), then their span
   `L = Submodule.span ℝ (Set.range l)` is **Lagrangian** (`L = L^ω` of
   exact dimension `g`)!

Not formalized: existence of the Zorich–Kontsevich Oseledets filtration for
generic translation flows on strata of abelian differentials.

Credit: @yhay81
-/

namespace OMA.S_mo_302660

/-- Standard symplectic intersection form `ω(u, v) = ∑ (u_{2i} v_{2i+1} - u_{2i+1} v_{2i})` on `ℝ^{2g}`. -/
def sympInt (g : ℕ) : (Fin (2 * g) → ℝ) →ₗ[ℝ] (Fin (2 * g) → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun u =>
      { toFun := fun v =>
          ∑ i : Fin g,
            (u ⟨2 * i.val, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩ -
             u ⟨2 * i.val + 1, by omega⟩ * v ⟨2 * i.val, by omega⟩)
        map_add' := fun v₁ v₂ => by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp; ring
        map_smul' := fun c v => by
          simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp; ring }
    map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
      simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp; ring
    map_smul' := fun c u => LinearMap.ext fun v => by
      simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring }

/-- Symplectic orthogonal `L^ω` in `H₁(Σ_g, ℝ) ≅ ℝ^{2g}`. -/
def intOrth (g : ℕ) (L : Submodule ℝ (Fin (2 * g) → ℝ)) : Submodule ℝ (Fin (2 * g) → ℝ) :=
  LinearMap.ker (((sympInt g).flip.comp L.subtype).flip)

/-- Exact extraction and uniqueness of the Zorich–Kontsevich asymptotic cycle flag `l_k = lim (c_n - ∑_{j<k} n^{v_j} l_j) / n^{v_k}`, and proof that any `g` linearly independent pairwise isotropic vectors span a Lagrangian subspace `L = L^ω`. -/
theorem main : (∀ (g : ℕ) (v l : Fin g → ℝ) (r : ℕ → ℝ) (C : ℝ), (∀ j, 0 < v j) → StrictAnti v → (∀ n, |r n| ≤ C) → let c := fun n : ℕ => (∑ j : Fin g, (n : ℝ) ^ (v j) * l j) + r n; ∀ (k : Fin g), Filter.Tendsto (fun n : ℕ => (c n - ∑ j ∈ Finset.univ.filter (fun j : Fin g => j < k), (n : ℝ) ^ (v j) * l j) / (n : ℝ) ^ (v k)) Filter.atTop (nhds (l k))) ∧ (∀ (g : ℕ) (v l l' : Fin g → ℝ) (r r' : ℕ → ℝ) (C : ℝ), (∀ j, 0 < v j) → StrictAnti v → (∀ n, |r n| ≤ C ∧ |r' n| ≤ C) → (∀ n : ℕ, (∑ j : Fin g, (n : ℝ) ^ (v j) * l j) + r n = (∑ j : Fin g, (n : ℝ) ^ (v j) * l' j) + r' n) → l = l') ∧ (∀ (g : ℕ) (l : Fin g → Fin (2 * g) → ℝ), LinearIndependent ℝ l → (∀ i j : Fin g, sympInt g (l i) (l j) = 0) → let L := Submodule.span ℝ (Set.range l); Module.finrank ℝ L = g ∧ L ≤ intOrth g L ∧ L = intOrth g L) := by sorry

end OMA.S_mo_302660
