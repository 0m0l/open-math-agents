import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Riemannian submersions with negatively curved fibers

MathOverflow question 287828 (Fabrice Baudoin):
https://mathoverflow.net/questions/287828

Let `(M, g)` be a compact Riemannian manifold with positive Ricci curvature. Does there exist
a compact Riemannian manifold `N` and a Riemannian submersion `π : N → M` such that:
1. `π` is a Riemannian submersion with totally geodesic fibers;
2. the horizontal distribution `(ker dπ)ᗮ` is everywhere bracket generating;
3. the fibers of `π` have negative Ricci curvature in `N`?
-/

namespace OMA.S_mo_287828

open scoped Manifold ContDiff BigOperators

/-- Euclidean model space of dimension `n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Tangent vector field on an `n`-dimensional manifold `N`. -/
abbrev VF (n : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (Euc n) N] :=
  ∀ p : N, TangentSpace (𝓡 n) p

/-- Smoothness of a vector field as a `C^∞` section of the tangent bundle. -/
def IsSmoothVF {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (X : VF n N) : Prop :=
  ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun p => Bundle.TotalSpace.mk' (Euc n) p (X p))

/-- Directional derivative `X(f)` of a real-valued function along a vector field `X`. -/
noncomputable def dirDeriv {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N]
    (X : VF n N) (f : N → ℝ) (p : N) : ℝ :=
  mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p (X p)

/-- Lie bracket `[X, Y]` of vector fields on `N`. -/
noncomputable def lieBracket {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N]
    (X Y : VF n N) : VF n N :=
  VectorField.mlieBracket (𝓡 n) X Y

/-- A smooth Riemannian metric on a `C^∞` manifold `N` of dimension `n`. -/
structure RiemannianMetric (n : ℕ) (N : Type)
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N] where
  inner : ∀ p : N, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ
  symm : ∀ p v w, inner p v w = inner p w v
  pos : ∀ p v, v ≠ 0 → 0 < inner p v v
  smooth : ∀ X Y : VF n N, IsSmoothVF X → IsSmoothVF Y →
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p => inner p (X p) (Y p))

/-- Affine connection operator on vector fields of `N`. -/
abbrev Connection (n : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (Euc n) N] :=
  VF n N → VF n N → VF n N

/-- Properties characterizing the Levi-Civita connection of `(N, g)`. -/
def IsLeviCivita {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (g : RiemannianMetric n N) (nabla : Connection n N) : Prop :=
  (∀ X Y, IsSmoothVF X → IsSmoothVF Y → IsSmoothVF (nabla X Y)) ∧
  (∀ X Y Z, IsSmoothVF X → IsSmoothVF Y → IsSmoothVF Z →
    ∀ p, nabla (fun q => X q + Y q) Z p = nabla X Z p + nabla Y Z p) ∧
  (∀ (f : N → ℝ) X Y, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → IsSmoothVF X → IsSmoothVF Y →
    ∀ p, nabla (fun q => f q • X q) Y p = f p • nabla X Y p) ∧
  (∀ X Y Z, IsSmoothVF X → IsSmoothVF Y → IsSmoothVF Z →
    ∀ p, nabla X (fun q => Y q + Z q) p = nabla X Y p + nabla X Z p) ∧
  (∀ (f : N → ℝ) X Y, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → IsSmoothVF X → IsSmoothVF Y →
    ∀ p, nabla X (fun q => f q • Y q) p = dirDeriv X f p • Y p + f p • nabla X Y p) ∧
  (∀ X Y Z, IsSmoothVF X → IsSmoothVF Y → IsSmoothVF Z →
    ∀ p, dirDeriv X (fun q => g.inner q (Y q) (Z q)) p =
      g.inner p (nabla X Y p) (Z p) + g.inner p (Y p) (nabla X Z p)) ∧
  (∀ X Y, IsSmoothVF X → IsSmoothVF Y →
    ∀ p, nabla X Y p - nabla Y X p = lieBracket X Y p)

/-- Riemann curvature endomorphism `R(X, Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z`. -/
noncomputable def riemannCurv {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N]
    (nabla : Connection n N) (X Y Z : VF n N) (p : N) : TangentSpace (𝓡 n) p :=
  nabla X (nabla Y Z) p - nabla Y (nabla X Z) p - nabla (lieBracket X Y) Z p

/-- Orthonormality of a `k`-tuple of tangent vectors at `p` with respect to `g`. -/
def IsOrthonormalSystem {n k : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (g : RiemannianMetric n N) (p : N) (e : Fin k → TangentSpace (𝓡 n) p) : Prop :=
  ∀ i j : Fin k, g.inner p (e i) (e j) = if i = j then 1 else 0

/-- Strictly positive Ricci curvature `Ric(v, v) = ∑_i g(R(e_i, v)v, e_i) > 0` (`v ≠ 0`). -/
def HasPositiveRicci {n : ℕ} {N : Type}
    [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (g : RiemannianMetric n N) (nabla : Connection n N) : Prop :=
  ∀ (p : N) (v : TangentSpace (𝓡 n) p), v ≠ 0 →
    ∀ (E : Fin n → VF n N) (V : VF n N),
      (∀ i, IsSmoothVF (E i)) → IsSmoothVF V →
      IsOrthonormalSystem g p (fun i => E i p) → V p = v →
      0 < ∑ i : Fin n, g.inner p (riemannCurv nabla (E i) V V p) (E i p)

/-- Vertical tangent vectors `v ∈ ker(dπ_p)`. -/
def IsVertical {nN : ℕ} (nM : ℕ) {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (π : N → M) (p : N) (v : TangentSpace (𝓡 nN) p) : Prop :=
  mfderiv (𝓡 nN) (𝓡 nM) π p v = 0

/-- Horizontal tangent vectors `v ∈ (ker dπ_p)ᗮ`. -/
def IsHorizontal {nN : ℕ} (nM : ℕ) {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N] [IsManifold (𝓡 nN) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (gN : RiemannianMetric nN N) (π : N → M) (p : N) (v : TangentSpace (𝓡 nN) p) : Prop :=
  ∀ u, IsVertical nM π p u → gN.inner p v u = 0

/-- Smooth vertical vector fields on `N`. -/
def IsVerticalVF {nN : ℕ} (nM : ℕ) {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N] [IsManifold (𝓡 nN) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (π : N → M) (U : VF nN N) : Prop :=
  IsSmoothVF U ∧ ∀ p, IsVertical nM π p (U p)

/-- Smooth horizontal vector fields on `N`. -/
def IsHorizontalVF {nN : ℕ} (nM : ℕ) {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N] [IsManifold (𝓡 nN) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (gN : RiemannianMetric nN N) (π : N → M) (X : VF nN N) : Prop :=
  IsSmoothVF X ∧ ∀ p, IsHorizontal nM gN π p (X p)

/-- `π : (N, gN) → (M, gM)` is a smooth surjective Riemannian submersion. -/
def IsRiemannianSubmersion {nN nM : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N] [IsManifold (𝓡 nN) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M] [IsManifold (𝓡 nM) ∞ M]
    (gN : RiemannianMetric nN N) (gM : RiemannianMetric nM M) (π : N → M) : Prop :=
  ContMDiff (𝓡 nN) (𝓡 nM) ∞ π ∧
  Function.Surjective π ∧
  (∀ p, Function.Surjective (mfderiv (𝓡 nN) (𝓡 nM) π p)) ∧
  (∀ p v w, IsHorizontal nM gN π p v → IsHorizontal nM gN π p w →
    gM.inner (π p) (mfderiv (𝓡 nN) (𝓡 nM) π p v) (mfderiv (𝓡 nN) (𝓡 nM) π p w) =
      gN.inner p v w)

/-- The fibers of `π` are totally geodesic (`∇_U W` is vertical for vertical `U, W`). -/
def HasTotallyGeodesicFibers {nN : ℕ} (nM : ℕ) {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N] [IsManifold (𝓡 nN) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (nablaN : Connection nN N) (π : N → M) : Prop :=
  ∀ U W, IsVerticalVF nM π U → IsVerticalVF nM π W → ∀ p, IsVertical nM π p (nablaN U W p)

/-- The totally geodesic `k`-dimensional fibers of `π` have strictly negative Ricci curvature
(via the Gauss equation `R^{fiber}(u, v)w = R^N(u, v)w` on vertical fields). -/
def HasNegativeFiberRicci (nM k : ℕ) {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc (nM + k)) N] [IsManifold (𝓡 (nM + k)) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (gN : RiemannianMetric (nM + k) N)
    (nablaN : Connection (nM + k) N) (π : N → M) : Prop :=
  ∀ (p : N) (v : TangentSpace (𝓡 (nM + k)) p), IsVertical nM π p v → v ≠ 0 →
    ∀ (E : Fin k → VF (nM + k) N) (V : VF (nM + k) N),
      (∀ i, IsVerticalVF nM π (E i)) → IsVerticalVF nM π V →
      IsOrthonormalSystem gN p (fun i => E i p) → V p = v →
      ∑ i : Fin k, gN.inner p (riemannCurv nablaN (E i) V V p) (E i p) < 0

/-- Iterated Lie-bracket closure of the smooth horizontal vector fields of `π`. -/
inductive InBracketClosure {nN : ℕ} (nM : ℕ) {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N] [IsManifold (𝓡 nN) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (gN : RiemannianMetric nN N) (π : N → M) : VF nN N → Prop
  | horiz {X : VF nN N} : IsHorizontalVF nM gN π X → InBracketClosure nM gN π X
  | add {X Y : VF nN N} : InBracketClosure nM gN π X → InBracketClosure nM gN π Y →
      InBracketClosure nM gN π (fun p => X p + Y p)
  | smul (f : N → ℝ) {X : VF nN N} : ContMDiff (𝓡 nN) 𝓘(ℝ, ℝ) ∞ f →
      InBracketClosure nM gN π X → InBracketClosure nM gN π (fun p => f p • X p)
  | lie {X Y : VF nN N} : InBracketClosure nM gN π X → InBracketClosure nM gN π Y →
      InBracketClosure nM gN π (lieBracket X Y)

/-- The horizontal distribution of `π` is everywhere bracket generating on `N`. -/
def IsEverywhereBracketGenerating {nN : ℕ} (nM : ℕ) {N M : Type}
    [TopologicalSpace N] [ChartedSpace (Euc nN) N] [IsManifold (𝓡 nN) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Euc nM) M]
    (gN : RiemannianMetric nN N) (π : N → M) : Prop :=
  ∀ (p : N) (v : TangentSpace (𝓡 nN) p), ∃ X, InBracketClosure nM gN π X ∧ X p = v

theorem main :
    ∃ (nM k : ℕ) (_ : 0 < nM) (_ : 0 < k) (N M : Type)
      (_ : TopologicalSpace N) (_ : ChartedSpace (Euc (nM + k)) N)
      (_ : IsManifold (𝓡 (nM + k)) ∞ N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : CompactSpace N) (_ : ConnectedSpace N)
      (_ : TopologicalSpace M) (_ : ChartedSpace (Euc nM) M)
      (_ : IsManifold (𝓡 nM) ∞ M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M) (_ : ConnectedSpace M)
      (gN : RiemannianMetric (nM + k) N) (gM : RiemannianMetric nM M)
      (nablaN : Connection (nM + k) N) (nablaM : Connection nM M) (π : N → M),
      IsLeviCivita gN nablaN ∧
      IsLeviCivita gM nablaM ∧
      HasPositiveRicci gM nablaM ∧
      IsRiemannianSubmersion gN gM π ∧
      HasTotallyGeodesicFibers nM nablaN π ∧
      HasNegativeFiberRicci nM k gN nablaN π ∧
      IsEverywhereBracketGenerating nM gN π := by
  sorry

end OMA.S_mo_287828
