import Mathlib

/-!
# Does cohomology ring determine a compact symmetric space?

Source: https://mathoverflow.net/questions/363037
Credit: @nlhoahiep

Question, as the source states it: "Suppose that M₁, M₂ are compact connected symmetric spaces
with isomorphic integer cohomology rings. Does it follow that M₁ is diffeomorphic to M₂?"

Conventions:
* A compact connected symmetric space is a compact, connected, finite-dimensional, boundaryless
  `C^∞` Riemannian manifold (`EMetricSpace`, `IsManifold I ∞`, `RiemannianBundle`,
  `IsContMDiffRiemannianBundle I ∞`, `IsRiemannianManifold`) satisfying `IsSymmetricSpace`:
  for every point `p : M`, there exists an involutive smooth Riemannian isometry
  `s : M ≃ₘ⟮I, I⟯ M` fixing `p` whose differential at `p` is `-id` on `TangentSpace I p`.
  This is the standard notion of a globally Riemannian symmetric space and allows both
  irreducible and reducible spaces, matching the source.
* `H^n(X; ℤ)` is singular cohomology, computed from the singular simplicial set
  `TopCat.toSSet.obj (TopCat.of X)`: integer cochains are all functions on `n`-simplices,
  `δ` is the alternating sum of faces, and `H^n = Z^n / B^n` (with `B^0 = 0`).
* The cup product is the Alexander–Whitney product (front `p`-face times back `q`-face).
  "Isomorphic integer cohomology rings" (`HasIsomorphicCohomologyRing`) means there are
  additive isomorphisms `eₙ : H^n(M₁; ℤ) ≃+ H^n(M₂; ℤ)` for all `n` that send the unit
  class `[1] ∈ H^0` to `[1]` and are multiplicative: `e_{p+q}[a ∪ b] = e_p[a] ∪ e_q[b]`.
  This is exactly a degree-preserving isomorphism of the graded rings `⨁ₙ H^n(M; ℤ)`.
  Multiplicativity is phrased on cocycle representatives (`c = a ∪ b`, `c' = a' ∪ b'`), which
  avoids constructing the ring structure; since the cup product of cocycles is a cocycle
  and is well defined on classes, this is equivalent to the usual condition.
* "Diffeomorphic" means the existence of a `C^∞` diffeomorphism `Nonempty (M₁ ≃ₘ⟮I₁, I₂⟯ M₂)`.
* `M₁`, `M₂` and their model spaces are quantified over arbitrary universes.

`main` states the positive answer, as the source asks it. (Desk notes report that the answer
is no: `SU(3)` and `S³ × S⁵` have isomorphic integral cohomology rings but are not homotopy
equivalent, arXiv:1710.10440, arXiv:1810.10154; so the expected resolution is a disproof.)
-/

namespace OMA.S_mo_363037

noncomputable section

open CategoryTheory Opposite Simplicial Bundle
open scoped Manifold ContDiff Bundle

universe u v u₁ v₁ w₁ u₂ v₂ w₂

/-- A smooth Riemannian manifold `(M, g)` is a (globally) Riemannian symmetric space if for every
point `p : M`, there exists an involutive smooth Riemannian isometry `s : M ≃ₘ⟮I, I⟯ M` fixing `p`
whose differential at `p` is `-id`. -/
def IsSymmetricSpace
    {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v₁} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type w₁) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)] : Prop :=
  ∀ p : M, ∃ (s : M ≃ₘ⟮I, I⟯ M) (hp : s p = p),
    (∀ x : M, s (s x) = x) ∧
    (∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I s x v) (mfderiv I I s x w) = inner ℝ v w) ∧
    (∀ v : TangentSpace I p, hp ▸ mfderiv I I s p v = -v)

/-- Integer `n`-cochains on a simplicial set `S`: all functions on `n`-simplices. -/
abbrev Cochain (S : SSet.{u}) (n : ℕ) : Type u :=
  S _⦋n⦌ → ℤ

/-- The standard alternating coboundary homomorphism `δ^n : C^n(S; ℤ) →+ C^{n+1}(S; ℤ)`. -/
def coboundary (S : SSet.{u}) (n : ℕ) : Cochain S n →+ Cochain S (n + 1) where
  toFun φ σ := ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) * φ (S.δ i σ)
  map_zero' := by ext σ; simp
  map_add' φ ψ := by ext σ; simp [mul_add, Finset.sum_add_distrib]

/-- The `n`-cocycles `Z^n(S; ℤ) = ker δ^n`. -/
def cocycles (S : SSet.{u}) (n : ℕ) : AddSubgroup (Cochain S n) :=
  (coboundary S n).ker

/-- The `n`-coboundaries: `B^0 = 0`, `B^{n+1} = im δ^n`. -/
def coboundaries (S : SSet.{u}) (n : ℕ) : AddSubgroup (Cochain S n) :=
  match n with
  | 0 => ⊥
  | m + 1 => (coboundary S m).range

/-- The `n`-th cohomology group `H^n(S; ℤ) = Z^n / B^n`. -/
abbrev CohomologyGroup (S : SSet.{u}) (n : ℕ) : Type u :=
  cocycles S n ⧸ (coboundaries S n).addSubgroupOf (cocycles S n)

/-- The Alexander–Whitney cup product on integer cochains. -/
def cochainCup {S : SSet.{u}} {p q : ℕ} (φ : Cochain S p) (ψ : Cochain S q) :
    Cochain S (p + q) :=
  fun σ ↦
    φ (S.map (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op σ) *
    ψ (S.map (SimplexCategory.subinterval (n := p + q) p q le_rfl).op σ)

/-- A family of degreewise additive isomorphisms `eₙ : H^n(S) ≃+ H^n(T)` is a graded ring
isomorphism: it sends the unit `[1] ∈ H^0` to `[1]` and `e_{p+q}[a ∪ b] = e_p[a] ∪ e_q[b]`. -/
def IsCohomologyRingIso (S : SSet.{u}) (T : SSet.{v})
    (e : ∀ n : ℕ, CohomologyGroup S n ≃+ CohomologyGroup T n) : Prop :=
  (∀ (a : cocycles S 0) (a' : cocycles T 0), a.1 = (fun _ ↦ 1) → a'.1 = (fun _ ↦ 1) →
      e 0 (QuotientAddGroup.mk a) = QuotientAddGroup.mk a') ∧
  (∀ (p q : ℕ) (a : cocycles S p) (b : cocycles S q) (c : cocycles S (p + q))
      (a' : cocycles T p) (b' : cocycles T q) (c' : cocycles T (p + q)),
      c.1 = cochainCup a.1 b.1 → c'.1 = cochainCup a'.1 b'.1 →
      e p (QuotientAddGroup.mk a) = QuotientAddGroup.mk a' →
      e q (QuotientAddGroup.mk b) = QuotientAddGroup.mk b' →
      e (p + q) (QuotientAddGroup.mk c) = QuotientAddGroup.mk c')

/-- The singular simplicial set of a topological space. -/
abbrev SingularSSet (X : Type u) [TopologicalSpace X] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of X)

/-- Two topological spaces have isomorphic integer cohomology rings: there is a
degree-preserving isomorphism of their singular integer cohomology rings. -/
def HasIsomorphicCohomologyRing (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ e : ∀ n : ℕ, CohomologyGroup (SingularSSet X) n ≃+ CohomologyGroup (SingularSSet Y) n,
    IsCohomologyRingIso (SingularSSet X) (SingularSSet Y) e

theorem main :
    ∀ (E₁ : Type u₁) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
      (H₁ : Type v₁) [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
      (M₁ : Type w₁) [EMetricSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
      [CompactSpace M₁] [ConnectedSpace M₁]
      [RiemannianBundle (fun (x : M₁) ↦ TangentSpace I₁ x)]
      [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun (x : M₁) ↦ TangentSpace I₁ x)]
      [IsRiemannianManifold I₁ M₁]
      (E₂ : Type u₂) [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
      (H₂ : Type v₂) [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
      (M₂ : Type w₂) [EMetricSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
      [CompactSpace M₂] [ConnectedSpace M₂]
      [RiemannianBundle (fun (x : M₂) ↦ TangentSpace I₂ x)]
      [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun (x : M₂) ↦ TangentSpace I₂ x)]
      [IsRiemannianManifold I₂ M₂],
      IsSymmetricSpace I₁ M₁ →
      IsSymmetricSpace I₂ M₂ →
      HasIsomorphicCohomologyRing M₁ M₂ →
      Nonempty (M₁ ≃ₘ⟮I₁, I₂⟯ M₂) := by
  sorry

end

end OMA.S_mo_363037
