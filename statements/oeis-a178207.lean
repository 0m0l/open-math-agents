import Mathlib

/-!
# OEIS A178207: a dimension bound for totally skew embeddings

Sources: https://oeis.org/A178207 and https://arxiv.org/abs/1005.3709
Credit: Đorđe Baralić, Branislav Prvulović, Gordana Stojanović, Siniša Vrećica and Rade Živaljević

Conjecture 20 of "Topological obstructions to totally skew embeddings" gives
an ambient dimension of `4n - 2α(n) + 1`, where `α(n)` counts the nonzero binary
digits of `n`. The manifold has no boundary, is compact, and has dimension
`n > 1`. For distinct `x` and `y`, the paper's map in Section 2 adds the two
tangent images and a scalar multiple of the chord. Injectivity of this map
expresses that the tangent directions have trivial intersection and the
corresponding affine tangent planes are disjoint.
-/

namespace OMA.S_oeis_a178207

open scoped Manifold ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The conjectured ambient dimension for an `n`-dimensional manifold. -/
def ambientDim (n : ℕ) : ℕ := 4 * n - 2 * (Nat.digits 2 n).sum + 1

/-- Tangents at distinct points and the chord between their images are independent. -/
def TotallySkew {n d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    (f : M → Space d) : Prop :=
  ∀ x y : M, x ≠ y →
    Function.Injective (fun w : (Space n × Space n) × ℝ =>
      let dx : Space d := mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) f x w.1.1
      let dy : Space d := mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space d) f y w.1.2
      dx + dy + w.2 • (f y - f x))

/-- Every compact smooth manifold of dimension greater than one admits the claimed embedding. -/
theorem main : ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Space n) M]
    [IsManifold 𝓘(ℝ, Space n) ∞ M], 1 < n →
    ∃ f : M → Space (ambientDim n),
      ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, Space (ambientDim n)) ∞ f ∧
      Topology.IsEmbedding f ∧
      (∀ p : M, Function.Injective (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space (ambientDim n)) f p)) ∧
      TotallySkew (n := n) f := by
  sorry

end OMA.S_oeis_a178207
