import Mathlib

/-!
MathOverflow 481824
Source: https://mathoverflow.net/questions/481824/basis-of-topology-on-space-of-properly-embedded-smooth-manifolds
Credit: @asieke

The sets `C(B,V)` form a basis for a topology on the space `𝒞ⁿ` of all smooth oriented
`d`-dimensional properly embedded submanifolds of `ℝⁿ`: they cover `𝒞ⁿ`, and a point in the
intersection of two of them lies in a third one contained in the intersection.

As in the source, the members of `𝒞ⁿ` are oriented, and `V` is an open set of compact submanifolds
of the ball `B` which are treated as subsets of `B`, without orientation. The topology on these is
the quotient of the `C^∞` topology on embeddings.

The variant in which `V` is an open set of oriented compact submanifolds of `B` is a different
statement. It is not part of `main`, but it is also shown in the file with the proof.
-/

open Set Metric
open scoped ContDiff

namespace OMA.S_mo_481824

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A subset of `ℝⁿ` with a linear subspace (the tangent space) and an orientation of that
subspace attached to each of its points. -/
structure OrientedSet (n d : ℕ) where
  carrier : Set (E n)
  tangent : carrier → Submodule ℝ (E n)
  orient : ∀ x : carrier, Orientation ℝ (tangent x) (Fin d)

/-- `A` restricts to an orientation preserving linear isomorphism from `T` onto `T'`. -/
def MapsOriented {n d : ℕ} (A : E n →L[ℝ] E n) {T T' : Submodule ℝ (E n)}
    (o : Orientation ℝ T (Fin d)) (o' : Orientation ℝ T' (Fin d)) : Prop :=
  ∃ e : T ≃ₗ[ℝ] T', (∀ v : T, (e v : E n) = A v) ∧ Orientation.map (Fin d) e o = o'

namespace OrientedSet

variable {n d : ℕ}

/-- `S` is, near each of its points, the intersection of `D` with a smooth oriented
`d`-dimensional submanifold without boundary: there is a smooth chart `Φ` of `ℝⁿ` which
straightens the submanifold to an oriented `d`-dimensional linear subspace `P`, and whose
derivative carries the given tangent spaces and orientations of `S` to `P`. In particular the
tangent spaces are determined by the submanifold. -/
def IsSmoothIn (S : OrientedSet n d) (D : Set (E n)) : Prop :=
  S.carrier ⊆ D ∧ ∀ x ∈ S.carrier, ∃ Φ : OpenPartialHomeomorph (E n) (E n),
    x ∈ Φ.source ∧ ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
    ∃ (P : Submodule ℝ (E n)) (oP : Orientation ℝ P (Fin d)), Module.finrank ℝ P = d ∧
      S.carrier ∩ Φ.source = D ∩ (Φ.source ∩ Φ ⁻¹' P) ∧
      ∀ y : S.carrier, y.1 ∈ Φ.source → MapsOriented (fderiv ℝ Φ y) (S.orient y) oP

/-- Transversality to the sphere of radius `r > 0` about the origin, whose tangent space at `x`
is the orthogonal complement of the line spanned by `x`. -/
def TransverseToSphere (S : OrientedSet n d) (r : ℝ) : Prop :=
  ∀ x : S.carrier, ‖x.1‖ = r → S.tangent x ⊔ (Submodule.span ℝ {x.1})ᗮ = ⊤

end OrientedSet

/-- The space `𝒞ⁿ`: smooth oriented `d`-dimensional submanifolds of `ℝⁿ` (without boundary)
which are properly embedded, i.e. closed subsets. -/
structure ProperSubmanifold (n d : ℕ) extends OrientedSet n d where
  isClosed : IsClosed carrier
  smooth : toOrientedSet.IsSmoothIn univ

/-- The subset `N` of `ℝⁿ` is a smooth compact `d`-dimensional submanifold of the closed ball `B` of
radius `r` about the origin which is properly embedded: its boundary is the intersection with `∂B`,
and the intersection with `∂B` is transverse. Near each point `x` of `N` there is a smooth chart `Φ`
of `ℝⁿ` in which `N` is the part in `B` of a `d`-dimensional linear subspace `P`. The tangent space
of `N` at `x` is the preimage of `P` under the derivative of `Φ` at `x`. No orientation is chosen,
and none is required to exist. -/
def IsNeat {n : ℕ} (d : ℕ) (r : ℝ) (N : Set (E n)) : Prop :=
  IsCompact N ∧ N ⊆ closedBall 0 r ∧ ∀ x ∈ N, ∃ Φ : OpenPartialHomeomorph (E n) (E n),
    x ∈ Φ.source ∧ ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
    ∃ P : Submodule ℝ (E n), Module.finrank ℝ P = d ∧
      N ∩ Φ.source = closedBall 0 r ∩ (Φ.source ∩ Φ ⁻¹' P) ∧
      (‖x‖ = r → P.comap (fderiv ℝ Φ x : E n →ₗ[ℝ] E n) ⊔ (Submodule.span ℝ {x})ᗮ = ⊤)

/-- The space of smooth compact `d`-dimensional submanifolds of the closed ball `B` of radius `r`
about the origin which are properly embedded. Its members are subsets of `B`, without orientation. -/
structure UnorientedNeatSubmanifold (n d : ℕ) (r : ℝ) where
  carrier : Set (E n)
  isNeat : IsNeat d r carrier

/-- The smooth embeddings `f` of the compact manifold `N₀` in the ball `B` whose image is again a
properly embedded submanifold of `B`. A map on a compact subset of `ℝⁿ` is smooth if it is the
restriction of a smooth map on `ℝⁿ`, and `f` is an embedding if it is a diffeomorphism onto its
image, i.e. if `f` and the inverse map `f(N₀) → N₀` are smooth. These are the smooth injective
immersions with such an image; this is proved in the file with the proof (`neatEmbedding_iff`). -/
structure NeatEmbedding {n d : ℕ} {r : ℝ} (N₀ : UnorientedNeatSubmanifold n d r) where
  toFun : N₀.carrier → E n
  smooth : ∃ F : E n → E n, ContDiff ℝ ∞ F ∧ ∀ x : N₀.carrier, F x = toFun x
  smooth_inverse : ∃ G : E n → E n, ContDiff ℝ ∞ G ∧ ∀ x : N₀.carrier, G (toFun x) = x
  isNeat : IsNeat d r (range toFun)

/-- The image `f(N₀)`, as a submanifold of the ball. -/
def NeatEmbedding.image {n d : ℕ} {r : ℝ} {N₀ : UnorientedNeatSubmanifold n d r}
    (f : NeatEmbedding N₀) : UnorientedNeatSubmanifold n d r :=
  ⟨range f.toFun, f.isNeat⟩

/-- The `C^∞` topology on the embeddings of the compact manifold `N₀`: a set `O` is open iff with
each `f` it contains, for some finite `k` and some `ε > 0`, all `g` such that `g - f` is the
restriction to `N₀` of a smooth map `H` on `ℝⁿ` whose derivatives of order at most `k` are smaller
than `ε`.

This is the usual topology of uniform convergence of all derivatives in charts of `N₀`: the
restriction of smooth maps from `ℝⁿ` to `N₀` is a surjective continuous linear map of Fréchet
spaces, hence open, so that a map on `N₀` is small in the `C^∞` topology iff it has a small smooth
extension to `ℝⁿ`. -/
instance {n d : ℕ} {r : ℝ} (N₀ : UnorientedNeatSubmanifold n d r) :
    TopologicalSpace (NeatEmbedding N₀) where
  IsOpen O := ∀ f ∈ O, ∃ k : ℕ, ∃ ε > 0, ∀ g : NeatEmbedding N₀, ∀ H : E n → E n,
    ContDiff ℝ ∞ H → (∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i H x‖ < ε) →
    (∀ x : N₀.carrier, g.toFun x = f.toFun x + H x) → g ∈ O
  isOpen_univ := fun _ _ => ⟨0, 1, one_pos, fun _ _ _ _ _ => mem_univ _⟩
  isOpen_inter := by
    intro V W hV hW f hf
    obtain ⟨k, ε, hε, h⟩ := hV f hf.1
    obtain ⟨l, δ, hδ, h'⟩ := hW f hf.2
    refine ⟨max k l, min ε δ, lt_min hε hδ, fun g H hH hb hg => ⟨h g H hH ?_ hg, h' g H hH ?_ hg⟩⟩
    · exact fun i hi x => (hb i (hi.trans (le_max_left _ _)) x).trans_le (min_le_left _ _)
    · exact fun i hi x => (hb i (hi.trans (le_max_right _ _)) x).trans_le (min_le_right _ _)
  isOpen_sUnion := by
    intro s hs f hf
    obtain ⟨V, hV, hfV⟩ := hf
    obtain ⟨k, ε, hε, h⟩ := hs V hV f hfV
    exact ⟨k, ε, hε, fun g H hH hb hg => ⟨V, hV, h g H hH hb hg⟩⟩

/-- The standard `C^∞` topology on the space of compact properly embedded submanifolds of the ball
`B`: the quotient of the `C^∞` topology on embeddings by reparametrization. It is the quotient
topology for the map which sends an embedding `f : N₀ → B` to its image, defined on the disjoint
union over all `N₀` of the spaces of embeddings of `N₀`. Two embeddings have the same image iff they
differ by a diffeomorphism of their domains (`image_eq_iff` in the file with the proof). Each compact
manifold which has a properly embedded copy in `B` is diffeomorphic to such a copy, so it is enough
to let `N₀` run over the submanifolds of `B`.

Equivalently, `U` is open iff with each `N₀` it contains all properly embedded submanifolds `F(N₀)`
for smooth maps `F` on `ℝⁿ` which are sufficiently `C^k`-close to the identity, for some finite `k`.
This is proved in the file with the proof (`isOpen_iff_close`). -/
instance (n d : ℕ) (r : ℝ) : TopologicalSpace (UnorientedNeatSubmanifold n d r) :=
  TopologicalSpace.coinduced
    (fun p : Σ N₀ : UnorientedNeatSubmanifold n d r, NeatEmbedding N₀ => p.2.image) inferInstance

/-- The subset `M ∩ B` as a properly embedded compact submanifold of the ball `B` of radius `r`, for
`M` transverse to `∂B`. The orientation of `M` is forgotten. -/
def ProperSubmanifold.unorientedCut {n d : ℕ} (M : ProperSubmanifold n d) (r : ℝ)
    (h : M.TransverseToSphere r) : UnorientedNeatSubmanifold n d r where
  carrier := M.carrier ∩ closedBall 0 r
  isNeat := by
    refine ⟨(isCompact_closedBall 0 r).inter_left M.isClosed, inter_subset_right, fun x hx => ?_⟩
    obtain ⟨Φ, hxΦ, h1, h2, P, oP, hP, hS, ho⟩ := M.smooth.2 x hx.1
    refine ⟨Φ, hxΦ, h1, h2, P, hP, ?_, fun hxr => ?_⟩
    · rw [univ_inter] at hS
      rw [← hS]
      ext y
      simp only [mem_inter_iff]
      tauto
    · obtain ⟨e, he, -⟩ := ho ⟨x, hx.1⟩ hxΦ
      refine top_unique ((h ⟨x, hx.1⟩ hxr).symm.le.trans (sup_le_sup_right (fun v hv => ?_) _))
      have := (e ⟨v, hv⟩).2
      rwa [he] at this

/-- `C(B,U)`, where `B` is the closed ball of radius `r` about the origin and `U` is a set of compact
submanifolds of `B` without orientation: all oriented `M` in `𝒞ⁿ` which intersect `∂B` transversely
and satisfy `M ∩ B ∈ U`. -/
def unorientedBasicSet {n d : ℕ} (r : ℝ) (U : Set (UnorientedNeatSubmanifold n d r)) :
    Set (ProperSubmanifold n d) :=
  {M | ∃ h : M.TransverseToSphere r, M.unorientedCut r h ∈ U}

/-- The collection of all `C(B,U)` with `B` a closed ball of positive radius about the origin and
`U` open. -/
def unorientedBasicSets (n d : ℕ) : Set (Set (ProperSubmanifold n d)) :=
  {s | ∃ r : ℝ, 0 < r ∧ ∃ U : Set (UnorientedNeatSubmanifold n d r),
    IsOpen U ∧ s = unorientedBasicSet r U}

/-- The sets `C(B,U)` cover `𝒞ⁿ`, and for every `M ∈ C(B,U) ∩ C(B',U')` there are `B''` and `U''`
such that `M ∈ C(B'',U'') ⊆ C(B,U) ∩ C(B',U')`. Here `𝒞ⁿ` consists of oriented submanifolds of `ℝⁿ`,
and `U`, `U'`, `U''` are open sets of compact submanifolds of the balls without orientation. (The
variant with open sets of oriented compact submanifolds is also shown in the file with the proof.) -/
theorem main : ∀ n d : ℕ,
    ⋃₀ unorientedBasicSets n d = univ ∧
    ∀ r r' : ℝ, 0 < r → 0 < r' →
      ∀ (U : Set (UnorientedNeatSubmanifold n d r)) (U' : Set (UnorientedNeatSubmanifold n d r')),
      IsOpen U → IsOpen U' → ∀ M ∈ unorientedBasicSet r U ∩ unorientedBasicSet r' U',
      ∃ r'' : ℝ, 0 < r'' ∧ ∃ U'' : Set (UnorientedNeatSubmanifold n d r''), IsOpen U'' ∧
        M ∈ unorientedBasicSet r'' U'' ∧
        unorientedBasicSet r'' U'' ⊆ unorientedBasicSet r U ∩ unorientedBasicSet r' U' := by
  sorry

end OMA.S_mo_481824
