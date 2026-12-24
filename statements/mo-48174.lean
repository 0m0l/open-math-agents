import Mathlib

namespace OMA.S_mo_48174

/-!
# Geometry, Bi-invariance, and 3D Hedgehog Singularity for Harmonic Maps into SU(N)

Source: https://mathoverflow.net/questions/48174
(question body: locally minimizing harmonic maps from `D`-dimensional Euclidean space into
a compact Lie group `G`, focusing on `D = 3` and `G = SU(N)`, where `SU(2)` is `S^3`).

Conventions mapped to Mathlib:
- `Matrix.specialUnitaryGroup (Fin N) ℂ` and `Matrix.unitaryGroup (Fin N) ℂ` carry the
  standard conjugate transpose `star = Matrix.conjTranspose`.
- The squared Frobenius norm is `∑ i, ∑ j, ‖A i j‖ ^ 2`.
- Part 1 establishes the explicit bijection `S^3 ≃ SU(2)` via
  `Φ x = ![![x0 + i x1, -x2 + i x3], ![x2 + i x3, x0 - i x1]]`, its Frobenius metric
  scaling `‖Φ x‖_F^2 = 2 ∑ x_k^2`, and the totally geodesic equatorial embedding of `S^2`
  into traceless skew-Hermitian matrices in `SU(2)` plus block embeddings `SU(2) ↪ SU(N)`.
- Part 2 establishes `G × G` bi-invariance of the Maurer-Cartan energy density
  `‖g⁻¹ A‖_F^2 = ((gᴴ A)ᴴ (gᴴ A)).trace.re` on `U(N)` and the skew-Hermitian identity.
- Part 3 establishes the `D`-dimensional Dirichlet energy scaling `λ^{2-D}` on `Fin D → ℝ`
  (critical at `D = 2`, supercritical `λ⁻¹` at `D = 3`).
- Part 4 proves that the 3D hedgehog map `u(x) = x / ‖x‖ : ℝ^3 \ {0} → S^2` satisfies
  the exact harmonic map PDE `Δ u_k + |∇u|^2 u_k = 0` pointwise away from `0` (with
  `|∇u(x)|^2 = 2 / r(x)^2`) and has finite radial energy `∫_{(0, R)} (2/r^2) r^2 dr = 2R`
  in `D = 3` (whereas `∫_{(0, R)} (1/r^2) r dr` diverges in `D = 2`).

What is NOT stated:
- Schoen-Uhlenbeck partial regularity (at most isolated singularities for `D = 3`),
  everywhere regularity for `G = SU(2) ≅ S^3`, or the open question of everywhere
  regularity for locally minimizing harmonic maps `ℝ^3 → SU(N)` when `N ≥ 3`.

Credit: @yhay81
-/

theorem main :
    -- 1. Explicit S^3 ≃ SU(2) bijection, Frobenius scaling, equatorial S^2, and SU(2) ↪ SU(N)
    let Φ : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
      Matrix.of ![![⟨x 0, x 1⟩, ⟨-x 2, x 3⟩], ![⟨x 2, x 3⟩, ⟨x 0, -x 1⟩]]
    (∀ x : Fin 4 → ℝ,
      Φ x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ∑ k : Fin 4, (x k) ^ 2 = 1) ∧
    (∀ x : Fin 4 → ℝ,
      ∑ i : Fin 2, ∑ j : Fin 2, ‖Φ x i j‖ ^ 2 = 2 * ∑ k : Fin 4, (x k) ^ 2) ∧
    (∀ g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ x : Fin 4 → ℝ, ∑ k : Fin 4, (x k) ^ 2 = 1 ∧ Φ x = g) ∧
    (∀ y : Fin 3 → ℝ,
      let M := Φ ![0, y 0, y 1, y 2]
      M.trace = 0 ∧ star M = -M ∧
      (M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ∑ k : Fin 3, (y k) ^ 2 = 1)) ∧
    (∀ (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ),
      g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      Matrix.fromBlocks g 0 0 (1 : Matrix (Fin k) (Fin k) ℂ) ∈
        Matrix.specialUnitaryGroup (Fin 2 ⊕ Fin k) ℂ) ∧
    -- 2. G × G bi-invariance of Maurer-Cartan Frobenius energy density on U(N)
    (∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ),
      ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 = (star A * A).trace.re ∧
      (star A = -A → ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 = -(A * A).trace.re) ∧
      ∀ (g L R : Matrix (Fin N) (Fin N) ℂ),
        g ∈ Matrix.unitaryGroup (Fin N) ℂ →
        L ∈ Matrix.unitaryGroup (Fin N) ℂ →
        R ∈ Matrix.unitaryGroup (Fin N) ℂ →
        ∑ i : Fin N, ∑ j : Fin N, ‖((star (L * g * R)) * (L * A * R)) i j‖ ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, ‖((star g) * A) i j‖ ^ 2 ∧
        ∑ i : Fin N, ∑ j : Fin N, ‖((star g) * A) i j‖ ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2) ∧
    -- 3. D-dimensional Dirichlet energy scaling (D = 2 critical, D = 3 supercritical)
    (∀ (D : ℕ) (u : (Fin D → ℝ) → ℝ) (lam : ℝ), 0 < lam →
      ∫ x : Fin D → ℝ, ‖fderiv ℝ (fun y => u (lam • y)) x‖ ^ 2 =
        lam ^ (2 - (D : ℝ)) * ∫ x : Fin D → ℝ, ‖fderiv ℝ u x‖ ^ 2) ∧
    -- 4. Exact 3D hedgehog harmonic map u(x) = x / |x| : R^3 \ {0} -> S^2 and radial energy
    (let r : (Fin 3 → ℝ) → ℝ := fun x => Real.sqrt (∑ i : Fin 3, (x i) ^ 2)
     let u : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x k => x k / r x
     let pd (m : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
       deriv (fun t : ℝ => f (Function.update x m t)) (x m)
     (∀ x : Fin 3 → ℝ, x ≠ 0 →
       ∑ k : Fin 3, (u x k) ^ 2 = 1 ∧
       ∑ k : Fin 3, ∑ m : Fin 3, (pd m (fun y => u y k) x) ^ 2 = 2 / (r x) ^ 2 ∧
       ∀ k : Fin 3,
         (∑ m : Fin 3, pd m (fun y => pd m (fun z => u z k) y) x) +
           (∑ j : Fin 3, ∑ m : Fin 3, (pd m (fun y => u y j) x) ^ 2) * u x k = 0) ∧
     (∀ R : ℝ, 0 < R →
       MeasureTheory.IntegrableOn (fun s : ℝ => (2 / s ^ 2) * s ^ 2) (Set.Ioo 0 R) ∧
       ∫ s in Set.Ioo 0 R, (2 / s ^ 2) * s ^ 2 = 2 * R ∧
       ¬ MeasureTheory.IntegrableOn (fun s : ℝ => (1 / s ^ 2) * s) (Set.Ioo 0 R))) := by
  sorry

end OMA.S_mo_48174
