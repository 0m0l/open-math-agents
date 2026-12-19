import Mathlib

namespace OMA.S_mo_242791

open scoped ContDiff Matrix.Norms.Elementwise

abbrev Vectors (n : ℕ) := Fin (n + 1) → ℂ
abbrev ProjectiveSpace (n : ℕ) := Projectivization ℂ (Vectors n)
abbrev Torus (n : ℕ) := Fin n → Circle
abbrev LieAlgebra (n : ℕ) := Fin n → ℝ
abbrev ProjectorMatrix (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

noncomputable def lineOfVector {n : ℕ} (v : Vectors n) : ProjectiveSpace n :=
  if h : v = 0 then Projectivization.mk ℂ (fun _ => 1) (by
    intro heq
    exact one_ne_zero (congrFun heq (0 : Fin (n + 1))))
  else Projectivization.mk ℂ v h

noncomputable def projectorOfVector {n : ℕ} (v : Vectors n) : ProjectorMatrix n :=
  Matrix.of fun i j => v i * star (v j) / ∑ k, v k * star (v k)

/-- The Hermitian orthogonal projector onto a complex line. -/
noncomputable def projector {n : ℕ} : ProjectiveSpace n → ProjectorMatrix n :=
  Projectivization.lift (fun v => projectorOfVector (v : Vectors n)) (by
    intro a b c hab
    have hc : c ≠ 0 := by
      intro h
      exact a.property (by simpa [h] using hab)
    ext i j
    rw [hab]
    simp only [projectorOfVector, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, star_mul]
    simp_rw [show ∀ x y : ℂ, c * x * (star y * star c) =
        (c * star c) * (x * star y) by
      intro x y
      ring]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ (mul_ne_zero hc (star_ne_zero.mpr hc))])

noncomputable def torusExp {n : ℕ} (ξ : LieAlgebra n) : Torus n :=
  fun i => Circle.exp (ξ i)

/-- In the projector embedding, the Fubini–Study form on tangent matrices A and B
at P is the imaginary part of the trace of PAB. -/
noncomputable def fubiniStudy {n : ℕ} (P A B : ProjectorMatrix n) : ℝ :=
  (Matrix.trace (P * A * B)).im

noncomputable def projectorVelocity {n : ℕ} (c : ℝ → ProjectiveSpace n) :
    ProjectorMatrix n :=
  deriv (fun t => projector (c t)) 0

def IsHamiltonian {n : ℕ} [MulAction (Torus n) (ProjectiveSpace n)] : Prop :=
  ContDiffOn ℝ ∞
    (fun p : LieAlgebra n × Vectors n => projector (torusExp p.1 • lineOfVector p.2))
    {p | p.2 ≠ 0} ∧
  (∀ (g : Torus n) (v : Vectors n), v ≠ 0 → ∀ u w : Vectors n,
    fubiniStudy (projector (g • lineOfVector v))
      (projectorVelocity fun t => g • lineOfVector (v + t • u))
      (projectorVelocity fun t => g • lineOfVector (v + t • w)) =
    fubiniStudy (projector (lineOfVector v))
      (projectorVelocity fun t => lineOfVector (v + t • u))
      (projectorVelocity fun t => lineOfVector (v + t • w))) ∧
  ∃ μ : ProjectiveSpace n → LieAlgebra n,
    ContDiffOn ℝ ∞ (fun v => μ (lineOfVector v)) {v | v ≠ 0} ∧
    (∀ (g : Torus n) (p : ProjectiveSpace n), μ (g • p) = μ p) ∧
    ∀ (v : Vectors n), v ≠ 0 → ∀ (ξ : LieAlgebra n) (w : Vectors n),
      deriv (fun t : ℝ => ∑ i, μ (lineOfVector (v + t • w)) i * ξ i) 0 =
        fubiniStudy (projector (lineOfVector v))
          (projectorVelocity fun t => torusExp (t • ξ) • lineOfVector v)
          (projectorVelocity fun t => lineOfVector (v + t • w))

/--
Toric structures on projective space, asked by Anon.
https://mathoverflow.net/questions/242791

For every natural number n and every tuple of n+1 pairwise distinct points of
complex projective n-space, there is an effective Hamiltonian action of the
n-torus whose common fixed point set consists exactly of the tuple entries.

The question allows the notion of genericity to be part of the answer.
Pairwise distinctness is the condition given by Ben McKay’s construction.
https://mathoverflow.net/questions/242791#comment-598782

The first sentence specifies complex lines in C^(n+1) and the Fubini–Study
symplectic form. In positive dimension the chosen Fubini–Study normalization
has value dx ∧ dy on the first affine coordinate plane at the origin.
The quotient map from nonzero vectors to lines is a surjective submersion
and the projector map is a smooth embedding. These maps allow smoothness
and symplecticity to be tested on representatives and their derivatives.
The extension of the line map to the zero vector is arbitrary since the
tests use an open domain of nonzero representatives.

The second sentence specifies the group, the action and the fixed points.
The torus is the product of n unit circles, with Lie algebra coordinates
given by the exponential t ↦ exp(it) on each circle. The Hamiltonian
condition is smoothness, preservation of the form and an invariant moment
map with d⟨μ, ξ⟩ = ω(Xξ, ·). The coordinate pairing identifies the dual
of the Lie algebra with R^n. Effectiveness is faithfulness of the action.
The fixed points are those fixed by every group element.

Numerical controls used the trivial action for n = 0 and the standard
diagonal actions for n = 1 and n = 2. The coordinate lines were fixed
and the sampled lines with multiple nonzero coordinates moved. For each
dimension, scaling the representative by 2 − 3i preserved its projector.
Centered differences with step 10⁻⁵ agreed with the affine Fubini–Study
formula and the moment map equation to within 10⁻⁸ at the sampled points.
-/
theorem main :
    ∀ (n : ℕ) (z : Fin (n + 1) → ProjectiveSpace n), Function.Injective z →
      ∃ action : MulAction (Torus n) (ProjectiveSpace n),
        letI := action
        FaithfulSMul (Torus n) (ProjectiveSpace n) ∧ IsHamiltonian (n := n) ∧
          ∀ p : ProjectiveSpace n, (∀ g : Torus n, g • p = p) ↔ p ∈ Set.range z := by
  sorry

end OMA.S_mo_242791
