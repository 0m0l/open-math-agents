import Mathlib

/-!
# Are triangulations with common refinements PL-homeomorphic?

Source: https://mathoverflow.net/questions/330501
Credit: @nlhoahiep

Question, as the source states it: "Do there exist simplicial triangulations $K_1$ and $K_2$ of a
topological manifold $M$ such that $K_1$ and $K_2$ have a common subdivision but they are not
PL-homeomorphic? Ideally, I would like an example in dimension 4."

Conventions (standard readings, consistent with the source's discussion of linear embeddings and
non-linear subdivisions):
* A topological `n`-manifold (without boundary) is a Hausdorff, second-countable topological space
  `M` with a `ChartedSpace (EuclideanSpace ℝ (Fin n)) M` structure, quantified over all `n : ℕ`
  (the source's "Ideally, I would like an example in dimension 4" is a preference, not a
  restriction of the question). Every second-countable `T2Space` has cardinality at most `2^ℵ₀`,
  and every triangulation of a locally compact second-countable space is locally finite with at
  most countably many vertices, so quantifying `M`, `V₁`, `V₂`, `W` in `Type` loses no generality.
* A simplicial triangulation of `M` is an `AbstractSimplicialComplex V` together with a
  homeomorphism `Realization K ≃ₜ M`, where `Realization K` is the geometric realization of `K`
  (barycentric coordinates in `V →₀ ℝ` supported on faces of `K`) equipped with the weak (CW)
  topology coherent with its closed simplices `StdSimplex s`.
* A (topological, not necessarily linear) subdivision of `(K, hK)` in `M` is a triangulation
  `(L, hL)` of `M` such that every closed simplex of `L` in `M` is contained in some closed
  simplex of `K` in `M`, and every closed simplex of `K` in `M` is a finite union of closed
  simplices of `L` in `M`. (For a Hausdorff space `M`, this is equivalent to requiring every open
  simplex of `L` to lie in an open simplex of `K`, and allows curvilinear subdivisions such as
  the 3-edge trefoil triangulation of a 3-simplex mentioned in the source.)
* A linear subdivision of `K` is a homeomorphism `f : Realization L ≃ₜ Realization K` that is
  affine in barycentric coordinates on every simplex of `L` (which automatically maps every closed
  simplex of `L` affinely onto a linear simplex inside some closed simplex of `K` and covers
  every closed simplex of `K` by finitely many simplices of `L`). Two complexes `K₁` and `K₂` are
  PL-homeomorphic (`PLHomeomorphic K₁ K₂`) iff they admit a common linear subdivision `L`. Since
  every triangulation of a topological `n`-manifold is countable, locally finite, and
  `n`-dimensional, it embeds linearly in `ℝ^(2n+1)`, so this is equivalent to the source's
  Euclidean-embedding formulation ("there exists a common subdivision `L` and embeddings `φᵢ` from
  `Kᵢ` to some Euclidean space which takes simplexes of both `Kᵢ` and of `L` to linear
  simplexes").

`main` states the positive answer.
-/

namespace OMA.S_mo_330501

/-- The standard closed simplex on a finite vertex set `s`, with the subspace topology inherited
from `s → ℝ`. -/
abbrev StdSimplex {V : Type} (s : Finset V) : Type :=
  { w : s → ℝ // (∀ v, 0 ≤ w v) ∧ ∑ v : s, w v = 1 }

/-- A point of the geometric realization `|K|` of an abstract simplicial complex `K`:
a formal convex combination of vertices whose support is a face of `K`. -/
structure Realization {V : Type} (K : AbstractSimplicialComplex V) : Type where
  /-- The barycentric coordinate vector of the point. -/
  coords : V →₀ ℝ
  /-- All barycentric coordinates are non-negative. -/
  nonneg : ∀ v, 0 ≤ coords v
  /-- The barycentric coordinates sum to `1`. -/
  sum_eq_one : coords.sum (fun _ r => r) = 1
  /-- The support of the barycentric coordinates is a face of `K`. -/
  support_mem : coords.support ∈ K.faces

/-- Canonical inclusion of the standard simplex on a face `s ∈ K.faces` into `Realization K`. -/
noncomputable def simplexInclusion {V : Type} (K : AbstractSimplicialComplex V)
    (s : Finset V) (hs : s ∈ K.faces) (w : StdSimplex s) : Realization K := by
  classical
  let f : V → ℝ := fun v => if hv : v ∈ s then w.1 ⟨v, hv⟩ else 0
  have hf : ∀ v, f v ≠ 0 → v ∈ s := fun v hv => by
    by_contra hvs
    exact hv (dif_neg hvs)
  let x : V →₀ ℝ := Finsupp.onFinset s f hf
  have hsum : x.sum (fun _ r => r) = 1 := by
    change (Finsupp.onFinset s f hf).sum (fun _ r => r) = 1
    rw [Finsupp.sum_onFinset s f hf (fun _ r => r) (fun _ _ => rfl)]
    rw [← Finset.sum_attach s f]
    have hcongr : ∑ v ∈ s.attach, f v.1 = ∑ v : s, w.1 v := by
      refine Finset.sum_congr (Finset.ext fun _ => by simp) fun v _ => ?_
      exact dif_pos v.2
    rw [hcongr]
    exact w.2.2
  have hne : x.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have h0 : x.sum (fun _ r => r) = 0 := by
      simp [Finsupp.sum, hempty]
    linarith
  have hnonneg : ∀ v, 0 ≤ x v := fun v => by
    change 0 ≤ f v
    dsimp only [f]
    split_ifs with hv
    · exact w.2.1 ⟨v, hv⟩
    · exact le_rfl
  exact ⟨x, hnonneg, hsum, (K.isRelLowerSet_faces hs).2 Finsupp.support_onFinset_subset hne⟩

/-- The weak (CW) topology on `Realization K`, coherent with its closed simplices: a subset
is open iff its preimage in every standard simplex `StdSimplex s` (`s ∈ K.faces`) is open. -/
noncomputable instance instTopologicalSpaceRealization {V : Type}
    (K : AbstractSimplicialComplex V) : TopologicalSpace (Realization K) where
  IsOpen U := ∀ (s : Finset V) (hs : s ∈ K.faces), IsOpen (simplexInclusion K s hs ⁻¹' U)
  isOpen_univ := fun _ _ => isOpen_univ
  isOpen_inter _ _ h₁ h₂ := fun s hs => (h₁ s hs).inter (h₂ s hs)
  isOpen_sUnion S hS := fun s hs => by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun U hU => hS U hU s hs

/-- The point of `Realization K` corresponding to a vertex `v : V`. -/
noncomputable def vertex {V : Type} (K : AbstractSimplicialComplex V) (v : V) :
    Realization K := by
  classical
  refine ⟨Finsupp.single v (1 : ℝ), ?_, ?_, ?_⟩
  · intro u
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [Finsupp.sum_single_index rfl]
  · rw [Finsupp.support_single v one_ne_zero]
    exact K.singleton_mem v

/-- The closed simplex in `Realization K` spanned by a finite set of vertices `s`. -/
def closedSimplex {V : Type} (K : AbstractSimplicialComplex V) (s : Finset V) :
    Set (Realization K) :=
  { x | x.coords.support ⊆ s }

/-- Two simplicial triangulations `(K, hK)` and `(L, hL)` of a topological space `M` satisfy
`IsSubdivision K hK L hL` when `L` is a (topological, not necessarily linear) subdivision of `K`
in `M`: every closed simplex of `L` is contained in some closed simplex of `K`, and every closed
simplex of `K` is a finite union of closed simplices of `L`. -/
def IsSubdivision {M V W : Type} [TopologicalSpace M]
    (K : AbstractSimplicialComplex V) (hK : Realization K ≃ₜ M)
    (L : AbstractSimplicialComplex W) (hL : Realization L ≃ₜ M) : Prop :=
  (∀ τ ∈ L.faces, ∃ σ ∈ K.faces, hL '' closedSimplex L τ ⊆ hK '' closedSimplex K σ) ∧
  (∀ σ ∈ K.faces, ∃ S : Finset (Finset W), (∀ τ ∈ S, τ ∈ L.faces) ∧
    hK '' closedSimplex K σ = ⋃ τ ∈ S, hL '' closedSimplex L τ)

/-- A homeomorphism `f : Realization L ≃ₜ Realization K` makes `L` a linear subdivision of `K`
when `f` is affine in barycentric coordinates on every simplex of `L`. -/
def IsLinearSubdivision {V W : Type} (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) (f : Realization L ≃ₜ Realization K) : Prop :=
  ∀ x : Realization L, (f x).coords = x.coords.sum (fun w r => r • (f (vertex L w)).coords)

/-- Two abstract simplicial complexes `K₁` and `K₂` are PL-homeomorphic if they admit a common
linear subdivision `L`. -/
def PLHomeomorphic {V₁ V₂ : Type}
    (K₁ : AbstractSimplicialComplex V₁) (K₂ : AbstractSimplicialComplex V₂) : Prop :=
  ∃ (W : Type) (L : AbstractSimplicialComplex W)
    (f₁ : Realization L ≃ₜ Realization K₁) (f₂ : Realization L ≃ₜ Realization K₂),
    IsLinearSubdivision K₁ L f₁ ∧ IsLinearSubdivision K₂ L f₂

theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (V₁ V₂ : Type)
      (K₁ : AbstractSimplicialComplex V₁) (h₁ : Realization K₁ ≃ₜ M)
      (K₂ : AbstractSimplicialComplex V₂) (h₂ : Realization K₂ ≃ₜ M),
      (∃ (W : Type) (L : AbstractSimplicialComplex W) (hL : Realization L ≃ₜ M),
        IsSubdivision K₁ h₁ L hL ∧ IsSubdivision K₂ h₂ L hL) ∧
      ¬ PLHomeomorphic K₁ K₂ := by
  sorry

end OMA.S_mo_330501
