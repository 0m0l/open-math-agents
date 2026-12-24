import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Explicit description of rigid analytification of the algebraic torus

Formalizes the explicit admissible affinoid covering of the rigid analytification
`G_m^{n, an}` of the `n`-dimensional split algebraic torus
`G_m^n = Spec K[x_1^{±1}, ..., x_n^{±1}]` over a complete non-archimedean
nontrivially valued field `K` (MathOverflow 321330).

For a fixed real number `r > 1`, the `k`-th building block is the affinoid
polyannulus algebra
`K<r^{-k} x_1, r^{-k} x_1^{-1}, ..., r^{-k} x_n, r^{-k} x_n^{-1}>`,
realized concretely as the non-archimedean `K`-Banach algebra of strictly
convergent Laurent series `∑_{α ∈ ℤ^n} a_α x^α` with
`‖a_α‖ * r^{k * ∑_i |α_i|} → 0` along the cofinite filter, equipped with the
Gauss norm `⨆ α, ‖a_α‖ * r^{k * ∑_i |α_i|}` and Cauchy convolution product.

The main theorem establishes:
1. For each `k : ℕ`, the polyannulus algebra `PolyannulusSeries K n (r ^ k)`
   carries a complete ultrametric normed commutative `K`-algebra structure with
   Gauss norm and Cauchy convolution product, receiving the Laurent polynomial
   ring `K[x_1^{±1}, ..., x_n^{±1}]` and forming a continuous inverse system
   along `k ≤ m`.
2. (Universal property of rigid analytification) Every `K`-algebra homomorphism
   from `K[x_1^{±1}, ..., x_n^{±1}]` into any complete ultrametric normed
   commutative `K`-algebra `B` extends uniquely and compatibly to a continuous
   `K`-algebra homomorphism `PolyannulusSeries K n (r ^ k) → B` for all
   sufficiently large `k`.
3. (Exact polyannulus point characterization & exhaustion) A `K`-point
   `φ : K[x_1^{±1}, ..., x_n^{±1}] → K` extends continuously to
   `PolyannulusSeries K n (r ^ k)` if and only if `r^{-k} ≤ ‖φ(x_i)‖ ≤ r^k`
   for every `i`, and these polyannuli cover all of `(Kˣ)^n`.
4. (Failure of the sphere candidate) In contrast, for `n ≥ 1`, the domains
   `{x ∈ (Kˣ)^n | ∀ i, ‖x_i‖ ≤ r^k ∧ ‖x_i⁻¹‖ ≤ r^{-k}}` corresponding to
   `K<r^{-k} x_1, r^k x_1^{-1}, ...>` are pairwise disjoint for distinct `k`
   and their union over `k : ℕ` fails to cover `(Kˣ)^n`.
-/

namespace OMA.S_mo_321330

universe u

/-- The coordinate ring `K[x_1^{±1}, ..., x_n^{±1}]` of the `n`-dimensional split
algebraic torus `G_m^n` over `K`. -/
abbrev TorusCoordRing (K : Type*) [Semiring K] (n : ℕ) : Type _ :=
  AddMonoidAlgebra K (Fin n → ℤ)

/-- The `i`-th coordinate monomial `x_i` in `K[x_1^{±1}, ..., x_n^{±1}]`. -/
noncomputable def torusVar (K : Type*) [Semiring K] {n : ℕ} (i : Fin n) :
    TorusCoordRing K n :=
  AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : K)

/-- The polyannulus weight `s^(∑_i |α_i|)` of a Laurent multi-index `α : Fin n → ℤ`. -/
def laurentWeight {n : ℕ} (s : ℝ) (α : Fin n → ℤ) : ℝ :=
  s ^ (∑ i : Fin n, (α i).natAbs)

/-- Strictly convergent Laurent series on the closed polyannulus `[s⁻¹, s]^n`:
functions `coeff : (Fin n → ℤ) → K` satisfying `‖coeff α‖ * s^(∑_i |α_i|) → 0`
along the cofinite filter. -/
structure PolyannulusSeries (K : Type*) [NormedField K] (n : ℕ) (s : ℝ) where
  coeff : (Fin n → ℤ) → K
  tendsto_zero :
    Filter.Tendsto (fun α => ‖coeff α‖ * laurentWeight s α) Filter.cofinite (nhds 0)

/-- The Gauss norm `⨆ α, ‖f.coeff α‖ * s^(∑_i |α_i|)` on strictly convergent
Laurent series. -/
noncomputable def gaussNorm {K : Type*} [NormedField K] {n : ℕ} {s : ℝ}
    (f : PolyannulusSeries K n s) : ℝ :=
  ⨆ α : Fin n → ℤ, ‖f.coeff α‖ * laurentWeight s α

/-- The `k`-th closed polyannulus `{x ∈ (Kˣ)^n | ∀ i, r^{-k} ≤ ‖x i‖ ≤ r^k}`. -/
def polyannulusPoints (K : Type*) [NormedField K] (n : ℕ) (r : ℝ) (k : ℕ) :
    Set (Fin n → Kˣ) :=
  {x | ∀ i : Fin n, r ^ (-(k : ℤ)) ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r ^ k}

/-- The `k`-th sphere `{x ∈ (Kˣ)^n | ∀ i, ‖x i‖ ≤ r^k ∧ ‖(x i)⁻¹‖ ≤ r^{-k}}`
corresponding to the first candidate `K<r^{-k} x_1, r^k x_1^{-1}, ...>`. -/
def spherePoints (K : Type*) [NormedField K] (n : ℕ) (r : ℝ) (k : ℕ) :
    Set (Fin n → Kˣ) :=
  {x | ∀ i : Fin n, ‖(x i : K)‖ ≤ r ^ k ∧ ‖((x i)⁻¹ : K)‖ ≤ r ^ (-(k : ℤ))}

/-- Explicit rigid analytification of the `n`-dimensional split algebraic torus
`G_m^n` over a complete non-archimedean nontrivially valued field `K` by the
admissible affinoid polyannulus covering
`⋃_{k ≥ 0} Sp K<r^{-k} x_1, r^{-k} x_1^{-1}, ..., r^{-k} x_n, r^{-k} x_n^{-1}>`. -/
theorem main :
    ∀ (K : Type u) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
      (n : ℕ) (r : ℝ), 1 < r →
    ∃ (instRing : ∀ k : ℕ, NormedCommRing (PolyannulusSeries K n (r ^ k)))
      (instAlg : ∀ k : ℕ, @NormedAlgebra K (PolyannulusSeries K n (r ^ k)) _
        (instRing k).toSeminormedCommRing.toSeminormedRing)
      (_ : ∀ k : ℕ, @IsUltrametricDist (PolyannulusSeries K n (r ^ k)) (instRing k).toDist)
      (_ : ∀ k : ℕ, @CompleteSpace (PolyannulusSeries K n (r ^ k)) (instRing k).toUniformSpace)
      (ι : ∀ k : ℕ, @AlgHom K (TorusCoordRing K n) (PolyannulusSeries K n (r ^ k)) _ _
        (instRing k).toCommRing.toSemiring _ (instAlg k).toAlgebra)
      (res : ∀ {k m : ℕ}, k ≤ m →
        @AlgHom K (PolyannulusSeries K n (r ^ m)) (PolyannulusSeries K n (r ^ k)) _
          (instRing m).toCommRing.toSemiring (instRing k).toCommRing.toSemiring
          (instAlg m).toAlgebra (instAlg k).toAlgebra),
      -- (1) Canonical operations, Gauss norm, and nested inverse system
      (∀ (k : ℕ) (f : PolyannulusSeries K n (r ^ k)),
        @Norm.norm _ (instRing k).toNorm f = gaussNorm f) ∧
      (∀ (k : ℕ) (f g : PolyannulusSeries K n (r ^ k)) (γ : Fin n → ℤ),
        (@HMul.hMul _ _ _ (@instHMul _ (instRing k).toMul) f g).coeff γ =
          ∑' α : Fin n → ℤ, f.coeff α * g.coeff (γ - α)) ∧
      (∀ (k : ℕ) (α : Fin n → ℤ) (a : K) (β : Fin n → ℤ),
        (ι k (AddMonoidAlgebra.single α a)).coeff β = if β = α then a else 0) ∧
      (∀ {k m : ℕ} (h : k ≤ m),
        @Continuous _ _ (instRing m).toUniformSpace.toTopologicalSpace (instRing k).toUniformSpace.toTopologicalSpace (res h) ∧
        (∀ f α, (res h f).coeff α = f.coeff α) ∧
        (∀ p, res h (ι m p) = ι k p)) ∧
      -- (2) Universal property of the rigid analytification G_m^{n, an}
      (∀ (B : Type u) [NormedCommRing B] [NormedAlgebra K B]
          [IsUltrametricDist B] [CompleteSpace B]
          (φ : TorusCoordRing K n →ₐ[K] B),
        ∃ k₀ : ℕ,
          (∀ k ≥ k₀,
            ∃! Φ : @AlgHom K (PolyannulusSeries K n (r ^ k)) B _
                (instRing k).toCommRing.toSemiring _ (instAlg k).toAlgebra _,
              @Continuous _ _ (instRing k).toUniformSpace.toTopologicalSpace _ Φ ∧
              Φ.comp (ι k) = φ) ∧
          (∀ {k m : ℕ} (hkm : k ≤ m)
            (Φk : @AlgHom K (PolyannulusSeries K n (r ^ k)) B _
              (instRing k).toCommRing.toSemiring _ (instAlg k).toAlgebra _)
            (Φm : @AlgHom K (PolyannulusSeries K n (r ^ m)) B _
              (instRing m).toCommRing.toSemiring _ (instAlg m).toAlgebra _),
            @Continuous _ _ (instRing k).toUniformSpace.toTopologicalSpace _ Φk →
            Φk.comp (ι k) = φ →
            @Continuous _ _ (instRing m).toUniformSpace.toTopologicalSpace _ Φm →
            Φm.comp (ι m) = φ →
            Φk.comp (res hkm) = Φm)) ∧
      -- (3) Exact polyannulus point characterization and exhaustion of (Kˣ)^n
      (∀ (k : ℕ) (φ : TorusCoordRing K n →ₐ[K] K),
        (∃ Φ : @AlgHom K (PolyannulusSeries K n (r ^ k)) K _
            (instRing k).toCommRing.toSemiring _ (instAlg k).toAlgebra _,
          @Continuous _ _ (instRing k).toUniformSpace.toTopologicalSpace _ Φ ∧
          Φ.comp (ι k) = φ) ↔
        ∀ i : Fin n, r ^ (-(k : ℤ)) ≤ ‖φ (torusVar K i)‖ ∧ ‖φ (torusVar K i)‖ ≤ r ^ k) ∧
      (⋃ k : ℕ, polyannulusPoints K n r k) = Set.univ ∧
      -- (4) Failure of the first naive candidate K<r^{-k} x_1, r^k x_1^{-1}, ...>
      (1 ≤ n →
        (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
          Disjoint (spherePoints K n r k₁) (spherePoints K n r k₂)) ∧
        (⋃ k : ℕ, spherePoints K n r k) ≠ Set.univ) := by
  sorry

end OMA.S_mo_321330
