import Mathlib

/-!
# Extension of Paley-Wiener-Schwartz theorem to vector-valued distributions

Source: https://mathoverflow.net/questions/266458
Asked by Alex Pereira.
Credit: @evnsnclr

An entire function with values in the bounded operators from H₀ to H₁ is the
Fourier–Laplace transform of a distribution supported in the closed ball of radius R
about zero exactly when its operator norm satisfies the stated polynomial–exponential bound.

The opening Hilbert space setup uses complex Hilbert spaces, as required by the
operator-valued entire function in the proposed theorem. The sentence defining
the compactly supported distributions uses continuous complex-linear maps on
smooth H₀-valued functions with their usual topology of uniform convergence of
each derivative on compact sets. A bound by finitely many derivative seminorms
on one compact set expresses continuity for this topology. Support in a closed
set means annihilating smooth functions whose topological supports lie in its
complement, equivalently those vanishing on a neighborhood of the set.

In the proposed theorem, the notation B[0,R] means a closed Euclidean ball with
a nonnegative real radius. Both frequency norms are Euclidean and Im is
coordinatewise. The factor exp(R |Im ζ|) uses the Fourier–Laplace kernel
exp(−i ∑ xⱼζⱼ), with the complex bilinear coordinate pairing. Its operator
value at ζ acts on v by applying the distribution to this scalar kernel times v.
The two positive constants c and N in that sentence are real.

Not stated here: the introductory Schwartz and Lᵖ inclusions, the discussion of
convolution and density as a possible proof method, and the reference request.
The proposed Fourier–Laplace equivalence is the central claim.

Numerical controls used scalar point masses at x = 2 in dimension one and
x = (3,4) in dimension two. With imaginary frequencies of lengths 1, 4 and
12 pointing along x, the computed kernel modulus matched exp(R |Im ζ|)
for R = |x| and lay below the full bound with c = N = 1. For (3,4) and
R = 4, the ratio to the exponential factor grew as exp(|Im ζ|).
-/

namespace OMA.S_mo_266458

open scoped BigOperators ContDiff Topology

abbrev RealSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev ComplexSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)

def smoothTests (n : ℕ) (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    Submodule ℂ (RealSpace n → H) where
  carrier := {φ | ContDiff ℝ ∞ φ}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : RealSpace n => (0 : H))
    exact contDiff_const
  add_mem' {φ ψ} hφ hψ := by
    change ContDiff ℝ ∞ φ at hφ
    change ContDiff ℝ ∞ ψ at hψ
    exact hφ.add hψ
  smul_mem' c φ hφ := by
    change ContDiff ℝ ∞ φ at hφ
    exact hφ.const_smul c

noncomputable def derivativeSeminorm {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Set (RealSpace n)) (k : ℕ) (φ : smoothTests n H) : ℝ :=
  sSup (insert 0 ((fun x => ‖iteratedFDeriv ℝ k (φ : RealSpace n → H) x‖) '' K))

structure CompactDistribution (n : ℕ) (H₀ H₁ : Type*)
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] where
  toLinearMap : smoothTests n H₀ →ₗ[ℂ] H₁
  bounded : ∃ (K : Set (RealSpace n)) (m : ℕ) (C : ℝ), IsCompact K ∧ 0 < C ∧
    ∀ φ, ‖toLinearMap φ‖ ≤ C * ∑ k ∈ Finset.range (m + 1), derivativeSeminorm K k φ

def CompactDistribution.supportedIn {n : ℕ} {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    (u : CompactDistribution n H₀ H₁) (K : Set (RealSpace n)) : Prop :=
  ∀ φ : smoothTests n H₀, tsupport (φ : RealSpace n → H₀) ⊆ Kᶜ → u.toLinearMap φ = 0

noncomputable def fourierLaplaceTest {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ζ : ComplexSpace n) (v : H) : smoothTests n H :=
  ⟨fun x => Complex.exp (-Complex.I * ∑ j : Fin n, (x j : ℂ) * ζ j) • v, by
    change ContDiff ℝ ∞
      (fun x : RealSpace n => Complex.exp (-Complex.I * ∑ j : Fin n, (x j : ℂ) * ζ j) • v)
    apply ContDiff.smul_const
    apply Complex.contDiff_exp.comp
    apply ContDiff.mul contDiff_const
    apply ContDiff.sum
    intro j _
    have hcoord : ContDiff ℝ ∞ (fun x : RealSpace n => x j) := contDiff_piLp_apply 2
    exact (Complex.ofRealCLM.contDiff.comp hcoord).mul contDiff_const⟩

def imagPart {n : ℕ} (ζ : ComplexSpace n) : RealSpace n :=
  WithLp.toLp 2 (fun j => (ζ j).im)

theorem main : ∀ (n : ℕ) (H₀ H₁ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (R : ℝ) (hR : 0 ≤ R) (U : ComplexSpace n → (H₀ →L[ℂ] H₁))
    (_ : AnalyticOnNhd ℂ U Set.univ),
    (∃ u : CompactDistribution n H₀ H₁, u.supportedIn (Metric.closedBall 0 R) ∧
      ∀ (ζ : ComplexSpace n) (v : H₀), U ζ v = u.toLinearMap (fourierLaplaceTest ζ v)) ↔
    ∃ c N : ℝ, 0 < c ∧ 0 < N ∧
      ∀ ζ : ComplexSpace n, ‖U ζ‖ ≤ c * (1 + ‖ζ‖) ^ N * Real.exp (R * ‖imagPart ζ‖) := by
  sorry

end OMA.S_mo_266458
