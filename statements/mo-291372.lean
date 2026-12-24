import Mathlib

/-
# Converse of Hamilton's Maximum Principle?

Source: https://mathoverflow.net/questions/291372

Let C be a closed, convex, O(n)-invariant subset of the space of algebraic curvature operators.
Hamilton's maximum principle states that if C is invariant under the ODE dR/dt = R^2 + R^#, where
R^# is Hamilton's quadratic operator defined via the adjoint action on so(n), then C is invariant
under the Ricci flow. Does the converse hold: if such a subset C is invariant under the Ricci
flow on closed smooth n-manifolds, must C be invariant under the ODE dR/dt = R^2 + R^#?
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_291372

/-- Euclidean model space $\mathbb{R}^n$. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The vector space $\mathfrak{so}(n) \cong \Lambda^2 \mathbb{R}^n$ of real skew-symmetric
$n \times n$ matrices. -/
def skewSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | A.transpose = -A}
  add_mem' {A B} hA hB := (Matrix.transpose_add A B).trans ((congrArg₂ (· + ·) hA hB).trans
    (neg_add A B).symm)
  zero_mem' := Matrix.transpose_zero.trans neg_zero.symm
  smul_mem' c {A} hA := (Matrix.transpose_smul c A).trans ((congrArg (c • ·) hA).trans
    (smul_neg c A))

/-- The type $\mathfrak{so}(n) \cong \Lambda^2 \mathbb{R}^n$. -/
abbrev SkewMat (n : ℕ) : Type := ↥(skewSubmodule n)

/-- Standard $O(n)$-invariant inner product
$\langle A, B \rangle = -\tfrac{1}{2}\operatorname{tr}(AB)$
on $\mathfrak{so}(n)$, in which $\{E_{ij} - E_{ji} : i < j\}$ is an orthonormal basis. -/
noncomputable def skewInner {n : ℕ} (A B : SkewMat n) : ℝ :=
  -(1 / 2 : ℝ) * (A.1 * B.1).trace

/-- Basic bivector $e_i \wedge e_j = E_{ij} - E_{ji} \in \mathfrak{so}(n)$. -/
def wedgeBivec {n : ℕ} (i j : Fin n) : SkewMat n :=
  ⟨Matrix.single i j 1 - Matrix.single j i 1,
    (Matrix.transpose_sub _ _).trans
      ((congrArg₂ (· - ·) (Matrix.transpose_single i j (1 : ℝ))
        (Matrix.transpose_single j i (1 : ℝ))).trans (neg_sub _ _).symm)⟩

/-- Matrix commutator Lie bracket $[A, B] = AB - BA$ on $\mathfrak{so}(n)$. -/
def skewBracket {n : ℕ} (A B : SkewMat n) : SkewMat n :=
  ⟨A.1 * B.1 - B.1 * A.1,
    (Matrix.transpose_sub _ _).trans
      ((congrArg₂ (· - ·)
        ((Matrix.transpose_mul A.1 B.1).trans
          ((congrArg₂ (· * ·) B.2 A.2).trans (neg_mul_neg B.1 A.1)))
        ((Matrix.transpose_mul B.1 A.1).trans
          ((congrArg₂ (· * ·) A.2 B.2).trans (neg_mul_neg A.1 B.1)))).trans
        (neg_sub _ _).symm)⟩

/-- The adjoint action $\operatorname{ad}_A(B) = [A, B]$ on $\mathfrak{so}(n)$. -/
def skewAd {n : ℕ} (A : SkewMat n) : Module.End ℝ (SkewMat n) where
  toFun B := skewBracket A B
  map_add' B₁ B₂ := Subtype.ext
    (show A.1 * (B₁.1 + B₂.1) - (B₁.1 + B₂.1) * A.1 =
        (A.1 * B₁.1 - B₁.1 * A.1) + (A.1 * B₂.1 - B₂.1 * A.1) from
      (congrArg₂ (· - ·) (mul_add A.1 B₁.1 B₂.1) (add_mul B₁.1 B₂.1 A.1)).trans
        (add_sub_add_comm _ _ _ _))
  map_smul' c B := Subtype.ext
    (show A.1 * (c • B.1) - (c • B.1) * A.1 = c • (A.1 * B.1 - B.1 * A.1) from
      (congrArg₂ (· - ·) (Matrix.mul_smul A.1 c B.1) (Matrix.smul_mul c B.1 A.1)).trans
        (smul_sub c _ _).symm)

/-- A linear endomorphism $R$ of $\mathfrak{so}(n) \cong \Lambda^2 \mathbb{R}^n$ is an algebraic
curvature operator if it is self-adjoint and satisfies the first Bianchi identity. -/
def IsAlgCurvOp {n : ℕ} (R : Module.End ℝ (SkewMat n)) : Prop :=
  (∀ A B : SkewMat n, skewInner (R A) B = skewInner A (R B)) ∧
    ∀ i j k l : Fin n,
      skewInner (R (wedgeBivec i j)) (wedgeBivec k l) +
        skewInner (R (wedgeBivec i k)) (wedgeBivec l j) +
        skewInner (R (wedgeBivec i l)) (wedgeBivec j k) = 0

/-- The space $S^2_B(\Lambda^2 \mathbb{R}^n)$ of algebraic curvature operators in dimension $n$. -/
def AlgCurvOp (n : ℕ) : Type := {R : Module.End ℝ (SkewMat n) // IsAlgCurvOp R}

/-- Identification of linear endomorphisms of finite-dimensional $\mathfrak{so}(n)$ with
continuous linear endomorphisms, inducing the canonical topology and derivative. -/
noncomputable abbrev toCLM {n : ℕ} (R : Module.End ℝ (SkewMat n)) :
    SkewMat n →L[ℝ] SkewMat n :=
  LinearMap.toContinuousLinearMap R

noncomputable instance instTopAlgCurvOp (n : ℕ) : TopologicalSpace (AlgCurvOp n) :=
  TopologicalSpace.induced (fun R : AlgCurvOp n => toCLM R.1) inferInstance

/-- Convexity of a subset $C \subseteq S^2_B(\Lambda^2 \mathbb{R}^n)$. -/
def IsConvexCurvSet {n : ℕ} (C : Set (AlgCurvOp n)) : Prop :=
  Convex ℝ (Subtype.val '' C)

/-- Orthogonal action $A \mapsto U A U^{\mathsf{T}}$ of $U \in O(n)$ on $\mathfrak{so}(n)$. -/
def orthSkewAct {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (A : SkewMat n) : SkewMat n :=
  ⟨U * A.1 * U.transpose,
    (Matrix.transpose_mul (U * A.1) U.transpose).trans
      ((congrArg (U * ·) ((Matrix.transpose_mul U A.1).trans
        ((congrArg (· * U.transpose) A.2).trans (neg_mul A.1 U.transpose)))).trans
        ((mul_neg U (A.1 * U.transpose)).trans
          (congrArg Neg.neg (Matrix.mul_assoc _ _ _).symm)))⟩

/-- $O(n)$-invariance of a subset $C \subseteq S^2_B(\Lambda^2 \mathbb{R}^n)$. -/
def IsOInvariant {n : ℕ} (C : Set (AlgCurvOp n)) : Prop :=
  ∀ U : Matrix (Fin n) (Fin n) ℝ, U * U.transpose = 1 →
    ∀ R S : AlgCurvOp n, R ∈ C →
      (∀ A : SkewMat n, S.1 (orthSkewAct U A) = orthSkewAct U (R.1 A)) → S ∈ C

/-- Hamilton's quadratic operator $R^\# \in \operatorname{End}_{\mathbb{R}}(\mathfrak{so}(n))$,
characterized by $\langle R^\#(A), B \rangle = -\tfrac{1}{2}\operatorname{tr}(\operatorname{ad}_A
\circ R \circ \operatorname{ad}_B \circ R)$ (Hamilton 1986; Bohm-Wilking 2008). -/
noncomputable def curvSharp {n : ℕ} (R : Module.End ℝ (SkewMat n)) :
    Module.End ℝ (SkewMat n) :=
  ∑ p : {q : Fin n × Fin n // q.1 < q.2},
    LinearMap.smulRight
      { toFun := fun A => -(1 / 2 : ℝ) * LinearMap.trace ℝ (SkewMat n)
          (skewAd A ∘ₗ R ∘ₗ skewAd (wedgeBivec p.1.1 p.1.2) ∘ₗ R)
        map_add' := fun A₁ A₂ =>
          have hcomp : skewAd (A₁ + A₂) ∘ₗ R ∘ₗ skewAd (wedgeBivec p.1.1 p.1.2) ∘ₗ R =
              (skewAd A₁ ∘ₗ R ∘ₗ skewAd (wedgeBivec p.1.1 p.1.2) ∘ₗ R) +
                (skewAd A₂ ∘ₗ R ∘ₗ skewAd (wedgeBivec p.1.1 p.1.2) ∘ₗ R) :=
            LinearMap.ext fun B =>
              let C := (R (skewAd (wedgeBivec p.1.1 p.1.2) (R B))).1
              Subtype.ext ((congrArg₂ (· - ·) (add_mul A₁.1 A₂.1 C) (mul_add C A₁.1 A₂.1)).trans
                (add_sub_add_comm _ _ _ _))
          (congrArg (-(1 / 2 : ℝ) * ·) ((congrArg (LinearMap.trace ℝ (SkewMat n)) hcomp).trans
            (map_add (LinearMap.trace ℝ (SkewMat n)) _ _))).trans (mul_add _ _ _)
        map_smul' := fun c A =>
          have hcomp : skewAd (c • A) ∘ₗ R ∘ₗ skewAd (wedgeBivec p.1.1 p.1.2) ∘ₗ R =
              c • (skewAd A ∘ₗ R ∘ₗ skewAd (wedgeBivec p.1.1 p.1.2) ∘ₗ R) :=
            LinearMap.ext fun B =>
              let C := (R (skewAd (wedgeBivec p.1.1 p.1.2) (R B))).1
              Subtype.ext ((congrArg₂ (· - ·) (Matrix.smul_mul c A.1 C)
                (Matrix.mul_smul C c A.1)).trans (smul_sub c _ _).symm)
          (congrArg (-(1 / 2 : ℝ) * ·) ((congrArg (LinearMap.trace ℝ (SkewMat n)) hcomp).trans
            (map_smul (LinearMap.trace ℝ (SkewMat n)) c _))).trans (mul_left_comm _ c _) }
      (wedgeBivec p.1.1 p.1.2)

/-- Right-hand side $R^2 + R^\#$ of Hamilton's ODE $\dot{R} = R^2 + R^\#$. -/
noncomputable def hamiltonRHS {n : ℕ} (R : Module.End ℝ (SkewMat n)) :
    Module.End ℝ (SkewMat n) :=
  R ∘ₗ R + curvSharp R

/-- Invariance of $C \subseteq S^2_B(\Lambda^2 \mathbb{R}^n)$ under $\dot{R} = R^2 + R^\#$. -/
def IsODEInvariant {n : ℕ} (C : Set (AlgCurvOp n)) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ R : ℝ → AlgCurvOp n, R 0 ∈ C →
    (∀ t ∈ Set.Ico 0 T, ∀ A B : SkewMat n,
      HasDerivWithinAt (fun s => skewInner ((R s).1 A) B)
        (skewInner (hamiltonRHS (R t).1 A) B) (Set.Ico 0 T) t) →
    ∀ t ∈ Set.Ico 0 T, R t ∈ C

/-- Local coordinate matrix $g_{ij}(y)$ of a pointwise bilinear form on $TM$ in a chart $e$. -/
noncomputable def chartMetricMat {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (b : ∀ x : M, TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ)
    (e : OpenPartialHomeomorph M (Euc n)) (y : Euc n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    b (e.symm y)
      (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single i 1))
      (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single j 1))

/-- A smooth Riemannian metric on a smooth $n$-manifold $M$. -/
structure RiemMetric (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] where
  toBilin : ∀ x : M, TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ
  symm : ∀ x u v, toBilin x u v = toBilin x v u
  pos : ∀ x u, u ≠ 0 → 0 < toBilin x u u
  smooth_chart : ∀ e ∈ atlas (Euc n) M, ∀ i j : Fin n,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => chartMetricMat toBilin e y i j) e.target

/-- Coordinate partial derivative $\partial_k f(y)$ on $\mathbb{R}^n$. -/
noncomputable def pDeriv {n : ℕ} (f : Euc n → ℝ) (y : Euc n) (k : Fin n) : ℝ :=
  fderiv ℝ f y (EuclideanSpace.single k 1)

/-- Levi-Civita Christoffel symbols $\Gamma^k_{ij}$ of a local metric $g_{ij}$. -/
noncomputable def christoffel {n : ℕ} (gm : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (y : Euc n) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin n, (gm y)⁻¹ k m *
    (pDeriv (fun z => gm z j m) y i + pDeriv (fun z => gm z i m) y j -
      pDeriv (fun z => gm z i j) y m)

/-- Local $(1, 3)$-Riemann curvature components $R_{ijl}{}^m$, with the sign convention giving
$R_{ijkl} = g_{ik} g_{jl} - g_{il} g_{jk}$ and $\operatorname{Ric} = (n - 1) g$ on unit $S^n$. -/
noncomputable def riemann13 {n : ℕ} (gm : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (y : Euc n) (i j l m : Fin n) : ℝ :=
  pDeriv (fun z => christoffel gm z m j l) y i -
    pDeriv (fun z => christoffel gm z m i l) y j +
    ∑ p : Fin n, (christoffel gm y m i p * christoffel gm y p j l -
      christoffel gm y m j p * christoffel gm y p i l)

/-- Local $(0, 4)$-Riemann curvature components $R_{ijkl} = \sum_m g_{km} R_{ijl}{}^m$. -/
noncomputable def riemann04 {n : ℕ} (gm : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (y : Euc n) (i j k l : Fin n) : ℝ :=
  ∑ m : Fin n, gm y k m * riemann13 gm y i j l m

/-- Local Ricci curvature components $\operatorname{Ric}_{jl} = \sum_i R_{ijl}{}^i$. -/
noncomputable def ricciCoord {n : ℕ} (gm : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (y : Euc n) (j l : Fin n) : ℝ :=
  ∑ i : Fin n, riemann13 gm y i j l i

/-- The curvature operator of $g$ lies in $C$ everywhere on $M$ if at every point and in every
$g$-orthonormal frame, the induced algebraic curvature operator belongs to $C$. -/
def CurvInSet {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (g : RiemMetric n M) (C : Set (AlgCurvOp n)) : Prop :=
  ∀ e ∈ atlas (Euc n) M, ∀ y ∈ e.target, ∀ V : Matrix (Fin n) (Fin n) ℝ,
    V * chartMetricMat g.toBilin e y * V.transpose = 1 →
    ∃ R ∈ C, ∀ a b c d : Fin n,
      skewInner (R.1 (wedgeBivec a b)) (wedgeBivec c d) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          V a i * V b j * V c k * V d l * riemann04 (chartMetricMat g.toBilin e) y i j k l

/-- A family $(g(t))_{t \in [0, T)}$ of Riemannian metrics on $M$ is a smooth Ricci flow if it is
jointly smooth on $[0, T)$ and $M$ and satisfies $\partial_t g = -2 \operatorname{Ric}(g)$. -/
def IsRicciFlow {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (g : ℝ → RiemMetric n M) (T : ℝ) : Prop :=
  (∀ e ∈ atlas (Euc n) M, ∀ i j : Fin n,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc n => chartMetricMat (g p.1).toBilin e p.2 i j)
      (Set.Ico 0 T ×ˢ e.target)) ∧
  (∀ t ∈ Set.Ico 0 T, ∀ e ∈ atlas (Euc n) M, ∀ y ∈ e.target, ∀ i j : Fin n,
    HasDerivWithinAt (fun s => chartMetricMat (g s).toBilin e y i j)
      (-2 * ricciCoord (chartMetricMat (g t).toBilin e) y i j) (Set.Ico 0 T) t)

/-- Invariance of $C \subseteq S^2_B(\Lambda^2 \mathbb{R}^n)$ under the Ricci flow on closed
smooth $n$-manifolds. -/
def IsRicciFlowInvariant {n : ℕ} (C : Set (AlgCurvOp n)) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) (⊤ : ℕ∞) M]
    (T : ℝ), 0 < T → ∀ g : ℝ → RiemMetric n M,
      IsRicciFlow g T → CurvInSet (g 0) C → ∀ t ∈ Set.Ico 0 T, CurvInSet (g t) C

/-- Converse of Hamilton's maximum principle: must every closed, convex, $O(n)$-invariant subset
$C$ of algebraic curvature operators that is invariant under the Ricci flow also be invariant
under Hamilton's ODE $\dot{R} = R^2 + R^\#$? -/
theorem main :
    ∀ (n : ℕ) (C : Set (AlgCurvOp n)),
      IsClosed C →
      IsConvexCurvSet C →
      IsOInvariant C →
      IsRicciFlowInvariant C →
      IsODEInvariant C := by
  sorry

end OMA.S_mo_291372
