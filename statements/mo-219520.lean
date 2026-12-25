import Mathlib

/-!
# Liouville domains, contact convexity, Weinstein index bound, and bundle obstruction

Source: https://mathoverflow.net/q/219520 (question body: Liouville domains
`(M, ω = dθ)` with convex contact boundary, Weinstein `k`-handle attachment
along isotropic `(k - 1)`-spheres, and the obstruction for the ball bundle of
a symplectic vector bundle `E → (B, ω_B)` whose boundary is not contact).

Formalized results:
1. Standard Liouville structure on `ℝ^{2n}` (`ω(u, v) = ∑ (u_{2i} v_{2i+1} - u_{2i+1} v_{2i})`,
   radial Liouville vector field `Z(z) = (1 / 2) • z`, primitive `λ_z(v) = ω(Z(z), v)`):
   - Exact dilation Lie derivative: for `Φ_t(z) = exp(t / 2) • z`,
     `ω(dΦ_t u, dΦ_t v) = exp(t) * ω(u, v)`, and
     `d/dt|_{t=0} ω(dΦ_t u, dΦ_t v) = ω(u, v)` (`L_Z ω = ω`!).
   - Strict outward transversality of `Z` along the unit sphere `S^{2n-1}`:
     `⟨Z(z), z⟩ = (1 / 2) * ‖z‖² > 0` for all `z ≠ 0`.
   - Strict positivity of the contact primitive on the Reeb direction `J z`:
     `λ_z(J z) = (1 / 2) * ‖z‖² > 0` for all `z ≠ 0`!
2. Weinstein handle index bound (isotropic dimension inside contact hyperplane
   `ξ = ker α ∩ T S^{2n-1}` of dimension `2n - 2`):
   for `n ≥ 1`, any isotropic subspace `I ≤ ℂ^{2(n-1)}` (real dim `2(n-1)`)
   satisfies `finrank I ≤ n - 1`, hence attaching a `k`-handle along an
   isotropic `(k - 1)`-sphere forces **`k ≤ n`**!
3. Exact product-bundle obstruction (e.g. `S² × D²`, `E → B`):
   on `ℝ²_base × ℝ²_fib` with product symplectic form
   `ω((u_b, u_f), (v_b, v_f)) = ω₂(u_b, v_b) + ω₂(u_f, v_f)`, the fiberwise radial
   field `Z_fib` with flow `Ψ_t(b, f) = (b, exp(t / 2) • f)` satisfies
   `ω(dΨ_t u, dΨ_t v) = ω₂(u_b, v_b) + exp(t) * ω₂(u_f, v_f)`, whose derivative
   at `t = 0` is `ω₂(u_f, v_f)` — **strictly failing** `L_{Z_fib} ω = ω` whenever
   `ω₂(u_b, v_b) ≠ 0`!

Not formalized: global Weinstein handle attachment gluing and symplectic
structures on general non-contact boundary manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_219520

/-- Standard real symplectic form on `ℝ^{2n}`. -/
def sympR (n : ℕ) : (Fin (2 * n) → ℝ) →ₗ[ℝ] (Fin (2 * n) → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun u =>
      { toFun := fun v =>
          ∑ i : Fin n,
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

/-- Standard compatible almost complex structure `J(x₀, y₀, ...) = (-y₀, x₀, ...)` on `ℝ^{2n}`. -/
def stdJ (n : ℕ) (z : Fin (2 * n) → ℝ) (k : Fin (2 * n)) : ℝ :=
  if h : k.val % 2 = 0 then -z ⟨k.val + 1, by omega⟩ else z ⟨k.val - 1, by omega⟩

/-- Euclidean dot product on `ℝ^{2n}`. -/
def dotR (n : ℕ) (u v : Fin (2 * n) → ℝ) : ℝ := ∑ k : Fin (2 * n), u k * v k

/-- Standard Liouville dilation `L_Z ω = ω`, sphere transversality and Reeb positivity `λ(Jz) = ‖z‖²/2 > 0`, Weinstein isotropic handle index bound `k ≤ n`, and fiberwise dilation obstruction on product symplectic bundles. -/
theorem main : (∀ (n : ℕ) (t : ℝ) (u v z : Fin (2 * n) → ℝ), sympR n (Real.exp (t / 2) • u) (Real.exp (t / 2) • v) = Real.exp t * sympR n u v ∧ HasDerivAt (fun s => sympR n (Real.exp (s / 2) • u) (Real.exp (s / 2) • v)) (sympR n u v) 0 ∧ dotR n ((1 / 2 : ℝ) • z) z = dotR n z z / 2 ∧ sympR n ((1 / 2 : ℝ) • z) (stdJ n z) = dotR n z z / 2 ∧ (z ≠ 0 → 0 < dotR n ((1 / 2 : ℝ) • z) z ∧ 0 < sympR n ((1 / 2 : ℝ) • z) (stdJ n z))) ∧ (∀ (n k : ℕ) (I : Submodule ℝ (Fin (2 * (n - 1)) → ℝ)), 1 ≤ n → 1 ≤ k → (∀ u ∈ I, ∀ v ∈ I, sympR (n - 1) u v = 0) → Module.finrank ℝ I = k - 1 → k ≤ n) ∧ (∀ (ub uf vb vf : Fin 2 → ℝ) (t : ℝ), let ωprod := fun (a b : (Fin 2 → ℝ) × (Fin 2 → ℝ)) => sympR 1 a.1 b.1 + sympR 1 a.2 b.2; ωprod (ub, Real.exp (t / 2) • uf) (vb, Real.exp (t / 2) • vf) = sympR 1 ub vb + Real.exp t * sympR 1 uf vf ∧ HasDerivAt (fun s => ωprod (ub, Real.exp (s / 2) • uf) (vb, Real.exp (s / 2) • vf)) (sympR 1 uf vf) 0 ∧ (sympR 1 ub vb ≠ 0 → sympR 1 uf vf ≠ ωprod (ub, uf) (vb, vf))) := by sorry

end OMA.S_mo_219520
