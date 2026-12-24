import Mathlib

/-!
# Are there non-cuspy triangulations of smooth manifolds?

Source: https://mathoverflow.net/questions/309734
Credit: @nlhoahiep

Question, as the source states it: "In (as it turned out my misunderstanding of) the literature,
a 'smooth triangulation' seems to mean: a homeomorphism from a simplicial complex, such that on
each simplex the map can be extended to a smooth map from a neighborhood of the standard simplex
in ℝ^n. Smooth manifolds always have them.

However, one doesn't really understand, in the image of such a simplex, the smooth geometry of
how the various faces meet each other. If you wanted this, you would ask for more: that the map
on each simplex can be extended to a diffeomorphism from a neighborhood of the standard simplex,
to a neighborhood of its image in the manifold.

Are there such triangulations of smooth manifolds?"

Conventions (standard readings, none stated otherwise in the source):
* A smooth `n`-manifold is a Hausdorff (`T2Space`), second-countable (`SecondCountableTopology`),
  `C^∞` real `n`-manifold without boundary, modelled on `EuclideanSpace ℝ (Fin n)` via Mathlib's
  `𝓡 n` (`IsManifold (𝓡 n) ∞ M`), living in an arbitrary universe `u`. Manifolds without boundary
  are the standard reading here, since an open neighborhood of a simplex in `ℝ^n` can be
  diffeomorphic to an open neighborhood in `M` only at interior points.
* A simplicial complex is a Mathlib `AbstractSimplicialComplex V` with vertex type `V : Type`.
  Since any simplicial complex whose geometric realization is homeomorphic to a second-countable
  manifold is locally finite with at most countably many vertices, quantifying over `V : Type`
  loses no generality.
* Its geometric realization `Realization K` consists of barycentric coordinate functions
  `f : V →₀ ℝ` with `f.support ∈ K.faces`, `∀ v, 0 ≤ f v`, and `∑ v, f v = 1`, equipped with
  the weak (CW / coherent) topology coinduced by the closed simplex inclusions
  `faceMap K σ hσ : stdSimplex ℝ σ → Realization K`.
* For `k ≤ n`, the standard `k`-simplex in `ℝ^n` is `stdSimplexInRn n k`, the convex hull of `0`
  and the first `k` standard basis vectors in `EuclideanSpace ℝ (Fin n)`. Every vertex enumeration
  `e : Fin (k + 1) ≃ σ` of a `k`-simplex `σ ∈ K.faces` induces the affine map
  `simplexMap K σ hσ hk e : stdSimplexInRn n k → Realization K` onto the closed simplex `|σ|`.
* A non-cuspy triangulation is a homeomorphism `h : Realization K ≃ₜ M` such that every simplex
  `σ ∈ K.faces` has dimension at most `n` (`σ.card ≤ n + 1`) and, for every affine identification
  `e : Fin (k + 1) ≃ σ` (`k ≤ n`), `h ∘ simplexMap K σ hσ hk e` extends to a `C^∞` diffeomorphism
  `Φ : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ V'` from an open neighborhood `U` of `stdSimplexInRn n k` in
  `EuclideanSpace ℝ (Fin n)` to an open neighborhood `V'` of `h(|σ|)` in `M`. (For a triangulation
  of an `n`-manifold without boundary, requiring this on all simplices is equivalent to requiring
  it on `n`-simplices.)

`main` states the positive answer.
-/

namespace OMA.S_mo_309734

open scoped Manifold ContDiff

universe u

/-- A point in the geometric realization of an abstract simplicial complex `K`,
represented by its barycentric coordinate function `V →₀ ℝ`. -/
structure Realization {V : Type*} (K : AbstractSimplicialComplex V) where
  coords : V →₀ ℝ
  support_mem : coords.support ∈ K.faces
  nonneg : ∀ v, 0 ≤ coords v
  sum_eq_one : coords.sum (fun _ x => x) = 1

/-- The canonical inclusion of the standard simplex `stdSimplex ℝ σ` into `Realization K`
as the closed simplex spanned by a face `σ ∈ K.faces`. -/
noncomputable def faceMap {V : Type*} (K : AbstractSimplicialComplex V)
    (σ : Finset V) (hσ : σ ∈ K.faces) (w : stdSimplex ℝ σ) : Realization K :=
  letI : DecidablePred (· ∈ σ) := Classical.decPred _
  let g : V → ℝ := fun v => if hv : v ∈ σ then w.1 ⟨v, hv⟩ else 0
  let f : V →₀ ℝ := Finsupp.onFinset σ g fun v hv => by
    by_contra h
    exact hv (dif_neg h)
  have hsum : f.sum (fun _ x => x) = 1 := by
    rw [Finsupp.sum_onFinset _ _ _ _ (fun _ _ => rfl)]
    calc ∑ v ∈ σ, g v
        = ∑ v ∈ σ.attach, w.1 v := by
          rw [← Finset.sum_attach σ g]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [g, v.2]
      _ = ∑ v : σ, w.1 v := rfl
      _ = 1 := w.2.2
  have hne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [Finsupp.sum, hemp, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  { coords := f
    support_mem := (K.isRelLowerSet_faces hσ).2 Finsupp.support_onFinset_subset hne
    nonneg := fun v => by
      show 0 ≤ g v
      by_cases hv : v ∈ σ
      · simp only [g, dif_pos hv]
        exact w.2.1 ⟨v, hv⟩
      · simp only [g, dif_neg hv]
        exact le_rfl
    sum_eq_one := hsum }

/-- The weak (CW / coherent) topology on the geometric realization `Realization K`: a set is open
iff its preimage in every closed simplex `stdSimplex ℝ σ` is open. -/
noncomputable instance instTopologicalSpaceRealization {V : Type*}
    (K : AbstractSimplicialComplex V) : TopologicalSpace (Realization K) :=
  ⨆ σ : K.faces, TopologicalSpace.coinduced (faceMap K σ.1 σ.2) inferInstance

/-- The standard `k`-simplex embedded in `ℝ^n` (`EuclideanSpace ℝ (Fin n)`) as the convex hull of
`0` and the first `k` standard basis vectors (for `k ≤ n`). -/
def stdSimplexInRn (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { x | (∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, k ≤ i.val → x i = 0) ∧ ∑ i : Fin n, x i ≤ 1 }

/-- Barycentric coordinates of a point in `stdSimplexInRn n k` (for `k ≤ n`), assigning weight
`1 - ∑ i, x i` to vertex `0` and `x j` to vertex `j + 1`. -/
def toStdSimplex {n k : ℕ} (hk : k ≤ n) (x : stdSimplexInRn n k) :
    stdSimplex ℝ (Fin (k + 1)) :=
  ⟨Fin.cons (1 - ∑ i : Fin n, x.1 i) (fun j : Fin k => x.1 (Fin.castLE hk j)),
    ⟨fun i => Fin.cases (by simp [sub_nonneg.mpr x.2.2.2])
        (fun j => by simp [x.2.1 (Fin.castLE hk j)]) i, by
      rw [Fin.sum_cons]
      have hsum : ∑ j : Fin k, x.1 (Fin.castLE hk j) = ∑ i : Fin n, x.1 i := by
        rw [← Finset.sum_image (f := fun i : Fin n => x.1 i) (g := Fin.castLE hk)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) h))]
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        apply x.2.2.1 i
        by_contra hlt
        exact hi (Finset.mem_image.mpr ⟨⟨i.val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hsum, sub_add_cancel]⟩⟩

/-- Transport a point of `stdSimplex ℝ (Fin (k + 1))` along a vertex enumeration
`e : Fin (k + 1) ≃ σ`. -/
def equivStdSimplex {V : Type*} {σ : Finset V} {k : ℕ} (e : Fin (k + 1) ≃ σ)
    (w : stdSimplex ℝ (Fin (k + 1))) : stdSimplex ℝ σ :=
  ⟨fun v => w.1 (e.symm v),
    ⟨fun v => w.2.1 (e.symm v), (Equiv.sum_comp e.symm w.1).trans w.2.2⟩⟩

/-- The canonical affine map from the standard `k`-simplex in `ℝ^n` to the closed simplex `|σ|`
in `Realization K`, induced by a vertex enumeration `e : Fin (k + 1) ≃ σ`. -/
noncomputable def simplexMap {V : Type*} (K : AbstractSimplicialComplex V)
    (σ : Finset V) (hσ : σ ∈ K.faces) {n k : ℕ} (hk : k ≤ n) (e : Fin (k + 1) ≃ σ)
    (x : stdSimplexInRn n k) : Realization K :=
  faceMap K σ hσ (equivStdSimplex e (toStdSimplex hk x))

/-- A non-cuspy triangulation of a smooth `n`-manifold `M` by an abstract simplicial complex `K`. -/
structure NonCuspyTriangulation {V : Type*} (K : AbstractSimplicialComplex V)
    (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] where
  toHomeomorph : Realization K ≃ₜ M
  dim_le : ∀ σ ∈ K.faces, σ.card ≤ n + 1
  extends_diffeo :
    ∀ (σ : Finset V) (hσ : σ ∈ K.faces) (k : ℕ) (hk : k ≤ n) (e : Fin (k + 1) ≃ σ),
      ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
        (V' : TopologicalSpace.Opens M)
        (hU : stdSimplexInRn n k ⊆ (U : Set (EuclideanSpace ℝ (Fin n))))
        (Φ : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ V'),
        toHomeomorph '' Set.range (faceMap K σ hσ) ⊆ (V' : Set M) ∧
        ∀ x : stdSimplexInRn n k,
          (Φ ⟨x.1, hU x.2⟩).1 = toHomeomorph (simplexMap K σ hσ hk e x)

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
      ∃ (V : Type) (K : AbstractSimplicialComplex V),
        Nonempty (NonCuspyTriangulation K n M) := by
  sorry

end OMA.S_mo_309734
