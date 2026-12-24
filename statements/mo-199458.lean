import Mathlib

/-!
# Approximation in the tensor square of a weakly exact von Neumann algebra

Source: https://mathoverflow.net/questions/199458
Credit: @chenyangsu

Let `M` be a von Neumann algebra on a complex Hilbert space `H` which is weakly exact in the
sense of Kirchberg (Brown-Ozawa Definition 14.1.1 / Ozawa 2007 Definition 1). Let `M_*` be
the predual of `M` (the norm-closed linear span of vector functionals `x ↦ ⟪ξ, x η⟫_ℂ` in the
Banach dual of `M`), equipped with its canonical dual operator space structure
`M_k(M_*) = CB(M, M_k(ℂ))`.

For a completely bounded linear map `f : M_* → M` satisfying both:
- (SCC): for every `ε > 0`, there is a finite-dimensional subspace `W ⊂ M` such that
  `‖q_W ∘ f‖_cb < ε`, where `q_W : M → M / W` is the quotient map of operator spaces; and
- (GCC): for every `ε > 0`, there is a finite-codimension subspace `V ⊂ M_*` such that
  `‖f|_V‖_cb < ε`,

MathOverflow 199458 (posed by Yemon Choi) asks whether there exist finite-rank completely
bounded linear maps `f_n : M_* → M` such that `‖f_n - f‖_cb → 0` as `n → ∞`.
-/

namespace OMA.S_mo_199458

open scoped InnerProductSpace

/-- Action of a `k × k` matrix of bounded operators on `H` as a bounded operator on the
Hilbert-space direct sum `PiLp 2 (fun _ : Fin k => H)`. Its operator norm is the canonical
C-star matrix norm on `M_k(B(H))`. -/
noncomputable def matrixOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ℕ} (X : Matrix (Fin k) (Fin k) (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin k => H) →L[ℂ] PiLp 2 (fun _ : Fin k => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j : Fin k, (X i j).comp (PiLp.proj 2 (fun _ : Fin k => H) j))

/-- Action of a finite complex matrix `A` on `EuclideanSpace ℂ ι`. Its operator norm is the
canonical C-star (spectral) norm on `M_ι(ℂ)`. -/
noncomputable def scalarMatrixOp {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j : ι, (A i j) • PiLp.proj 2 (fun _ : ι => ℂ) j)

/-- The canonical C-star matrix norm (in `ℝ≥0∞`) of a `k × k` matrix with entries in a
concrete von Neumann algebra `M`. -/
noncomputable def matrixEnorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {k : ℕ}
    (X : Matrix (Fin k) (Fin k) M.toStarSubalgebra) : ENNReal :=
  ‖matrixOp (X.map fun x => (x : H →L[ℂ] H))‖ₑ

/-- The vector functional `x ↦ ⟪ξ, x η⟫_ℂ` on a concrete von Neumann algebra `M`. -/
noncomputable def vectorFunctional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (ξ η : H) :
    M.toStarSubalgebra →L[ℂ] ℂ :=
  (innerSL ℂ ξ).comp
    ((ContinuousLinearMap.apply ℂ H η).comp M.toStarSubalgebra.toSubmodule.subtypeL)

/-- The Banach predual `M_*` of a concrete von Neumann algebra `M`: the norm-closed linear
span of all vector functionals in `M →L[ℂ] ℂ`, which coincides with the space of all normal
(ultraweakly continuous) linear functionals on `M`. -/
noncomputable def predual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) :
    Submodule ℂ (M.toStarSubalgebra →L[ℂ] ℂ) :=
  (Submodule.span ℂ { φ : M.toStarSubalgebra →L[ℂ] ℂ |
      ∃ ξ η : H, φ = vectorFunctional M ξ η }).topologicalClosure

/-- Pairing of a `k × k` matrix `Φ` of normal functionals in `M_*` with an `m × m` matrix `X`
of elements of `M`, yielding the `(k * m) × (k * m)` complex matrix `[Φ i j (X a b)]`. -/
noncomputable def evalMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {k m : ℕ}
    (Φ : Matrix (Fin k) (Fin k) (predual M))
    (X : Matrix (Fin m) (Fin m) M.toStarSubalgebra) :
    Matrix (Fin k × Fin m) (Fin k × Fin m) ℂ :=
  fun p q => (Φ p.1 q.1 : M.toStarSubalgebra →L[ℂ] ℂ) (X p.2 q.2)

/-- The canonical dual operator-space matrix norm on `M_k(M_*) = CB(M, M_k(ℂ))`. -/
noncomputable def predualMatrixEnorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {k : ℕ}
    (Φ : Matrix (Fin k) (Fin k) (predual M)) : ENNReal :=
  ⨆ (m : ℕ) (X : Matrix (Fin m) (Fin m) M.toStarSubalgebra) (_ : matrixEnorm X ≤ 1),
    ‖scalarMatrixOp (evalMatrix Φ X)‖ₑ

/-- The completely bounded norm `‖f‖_cb` of a linear map `f : M_* → M`. -/
noncomputable def cbNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H}
    (f : predual M →ₗ[ℂ] M.toStarSubalgebra) : ENNReal :=
  ⨆ (k : ℕ) (Φ : Matrix (Fin k) (Fin k) (predual M)) (_ : predualMatrixEnorm Φ ≤ 1),
    matrixEnorm (Φ.map f)

/-- The completely bounded norm `‖q_W ∘ f‖_cb` of `f : M_* → M` composed with the canonical
operator-space quotient map `q_W : M → M / W`. -/
noncomputable def quotientCbNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H}
    (W : Submodule ℂ M.toStarSubalgebra)
    (f : predual M →ₗ[ℂ] M.toStarSubalgebra) : ENNReal :=
  ⨆ (k : ℕ) (Φ : Matrix (Fin k) (Fin k) (predual M)) (_ : predualMatrixEnorm Φ ≤ 1),
    ⨅ (Z : Matrix (Fin k) (Fin k) W), matrixEnorm (Φ.map f - Z.map W.subtype)

/-- The completely bounded norm `‖f|_V‖_cb` of the restriction of `f : M_* → M` to a
subspace `V ⊂ M_*` equipped with the induced operator subspace structure. -/
noncomputable def restrictCbNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H}
    (V : Submodule ℂ (predual M))
    (f : predual M →ₗ[ℂ] M.toStarSubalgebra) : ENNReal :=
  ⨆ (k : ℕ) (Φ : Matrix (Fin k) (Fin k) V) (_ : predualMatrixEnorm (Φ.map V.subtype) ≤ 1),
    matrixEnorm (Φ.map (f.comp V.subtype))

/-- Squared Hilbert-space tensor-product norm of `∑ p, ξ p ⊗ η p` in `H ⊗_2 L`. -/
noncomputable def tensorVecNormSq {H L : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {n : ℕ} (ξ : Fin n → H) (η : Fin n → L) : ℝ :=
  (∑ p : Fin n, ∑ q : Fin n, ⟪ξ p, ξ q⟫_ℂ * ⟪η p, η q⟫_ℂ).re

/-- Squared Hilbert-space tensor-product norm of `(∑ i, m i ⊗ c i)(∑ p, ξ p ⊗ η p)` in
`H ⊗_2 L`. -/
noncomputable def tensorOpNormSq {H L : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {r n : ℕ} (m : Fin r → H →L[ℂ] H) (c : Fin r → L →L[ℂ] L)
    (ξ : Fin n → H) (η : Fin n → L) : ℝ :=
  (∑ i : Fin r, ∑ j : Fin r, ∑ p : Fin n, ∑ q : Fin n,
    ⟪m i (ξ p), m j (ξ q)⟫_ℂ * ⟪c i (η p), c j (η q)⟫_ℂ).re

/-- The spatial operator norm of `∑ i, m i ⊗ c i` on `H ⊗_2 L` is at most `C` (with `0 ≤ C`). -/
def SpatialNormLe {H L : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {r : ℕ} (m : Fin r → H →L[ℂ] H) (c : Fin r → L →L[ℂ] L) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ) (ξ : Fin n → H) (η : Fin n → L),
    tensorOpNormSq m c ξ η ≤ C ^ 2 * tensorVecNormSq ξ η

/-- A unital star-representation `π : M → B(K)` is normal (ultraweakly continuous) when every
pullback of a vector functional `m ↦ ⟪ξ, π m η⟫_ℂ` belongs to `predual M`. -/
def IsNormalRep {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : VonNeumannAlgebra H)
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) : Prop :=
  ∀ ξ η : K, ∃ φ ∈ predual M, ∀ m : M.toStarSubalgebra, φ m = ⟪ξ, π m η⟫_ℂ

/-- Kirchberg weak exactness for a von Neumann algebra `M` (Brown-Ozawa Definition 14.1.1 /
Ozawa 2007 Definition 1): for every unital C-star algebra `B`, closed two-sided ideal `J ◁ B`,
and left-normal unital star-representation `π : M ⊗_min B → B(K)` (given by commuting unital
star-homomorphisms `πM : M → B(K)` and `πB : B → B(K)` contractive for the minimal tensor norm)
with `M ⊙ J ⊆ ker π`, the induced representation of `M ⊙ (B / J)` is continuous (equivalently
contractive) with respect to the minimal tensor norm on `M ⊗_min (B / J)`. -/
def IsWeaklyExact {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Prop :=
  ∀ (B : Type) [CStarAlgebra B] (J : TwoSidedIdeal B),
    IsClosed (J : Set B) →
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (πM : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
      (πB : B →⋆ₐ[ℂ] (K →L[ℂ] K)),
      IsNormalRep M πM →
      (∀ m b, πM m * πB b = πB b * πM m) →
      (∀ b ∈ J, πB b = 0) →
      (∀ (r : ℕ) (m : Fin r → M.toStarSubalgebra) (b : Fin r → B) (C : ℝ),
        (∀ (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
          (ρ : B →⋆ₐ[ℂ] (L →L[ℂ] L)),
          SpatialNormLe (fun i => (m i : H →L[ℂ] H)) (fun i => ρ (b i)) C) →
        ‖∑ i : Fin r, πM (m i) * πB (b i)‖ ≤ C) →
      ∀ (r : ℕ) (m : Fin r → M.toStarSubalgebra) (b : Fin r → B) (C : ℝ),
        (∀ (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
          (ρ : B →⋆ₐ[ℂ] (L →L[ℂ] L)),
          (∀ x ∈ J, ρ x = 0) →
          SpatialNormLe (fun i => (m i : H →L[ℂ] H)) (fun i => ρ (b i)) C) →
        ‖∑ i : Fin r, πM (m i) * πB (b i)‖ ≤ C

/-- A subspace `V` of a complex vector space `E` has finite codimension when there is a
finite-dimensional subspace `F ⊂ E` with `V + F = E` (equivalently `dim_ℂ (E / V) < ∞`). -/
def HasFiniteCodim {E : Type*} [AddCommMonoid E] [Module ℂ E] (V : Submodule ℂ E) : Prop :=
  ∃ F : Submodule ℂ E, Module.Finite ℂ F ∧ V ⊔ F = ⊤

/-- MathOverflow 199458: if `M` is a weakly exact von Neumann algebra and `f : M_* → M` is a
completely bounded linear map satisfying both (SCC) and (GCC), then `f` is a cb-norm limit of
finite-rank completely bounded linear maps `f_n : M_* → M`. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H),
      IsWeaklyExact M →
      ∀ (f : predual M →ₗ[ℂ] M.toStarSubalgebra),
        cbNorm f < ⊤ →
        (∀ ε : ℝ, 0 < ε → ∃ W : Submodule ℂ M.toStarSubalgebra,
          FiniteDimensional ℂ W ∧ quotientCbNorm W f < ENNReal.ofReal ε) →
        (∀ ε : ℝ, 0 < ε → ∃ V : Submodule ℂ (predual M),
          HasFiniteCodim V ∧ restrictCbNorm V f < ENNReal.ofReal ε) →
        ∃ fn : ℕ → predual M →ₗ[ℂ] M.toStarSubalgebra,
          (∀ n, cbNorm (fn n) < ⊤ ∧ FiniteDimensional ℂ (LinearMap.range (fn n))) ∧
          Filter.Tendsto (fun n => cbNorm (fn n - f)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_199458
