import Mathlib

/-!
# The finite subgroups PSU(3,3) and GL(3,2) of the Lie group G2

Source: https://mathoverflow.net/questions/485778
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks two yes/no questions about the Griess embeddings into
  `G2(C)`: (1) is `PSU(3,3)` a Lie primitive subgroup of `G2(C)`, and
  (2) is `GL(3,2)` a Lie primitive subgroup of `G2(C)`. The MathOverflow
  page has no answers; its comments only restate the definition (a finite
  subgroup is Lie primitive if it is not contained in any proper,
  positive-dimensional closed subgroup, equivalently the only other closed
  subgroups containing it are finite; a finite overgroup such as `G2(2)`
  does not obstruct primitivity). The main statement below therefore
  records the corrected conjunction the author argues for: `PSU(3,3)` is
  Lie primitive, and `GL(3,2)` is not.
* Literature conflict recorded in the source: Griess, Basic conjugacy
  theorems for G2, Inventiones Mathematicae 121 (1995), Corollary 2,
  lists `GL(3,2)` and `PSU(3,3)` among the finite subgroups of `G2(C)`
  in case (2), with a unique `G2(C)`-conjugacy class of each type, and
  states that all groups in (2) are Lie primitive. The later review by
  Griess and Ryba, Bulletin of the American Mathematical Society 36
  (1999), Table PE, does not mark the `PSU(3,3)` embedding as Lie
  primitive, and does not mark `GL(3,2)` as Lie primitive. The author
  argues the 1995 claim is right for `PSU(3,3)` and wrong for
  `GL(3,2)`, because `GL(3,2)` embeds, in its 3-dimensional complex
  representation, into `SL(3,C)`, and `SL(3,C)` embeds into `G2(C)` as a
  proper positive-dimensional closed subgroup. That containment is one
  of the fields below; the `PSU(3,3)` half is the open content.
* Encoding: Mathlib has no exceptional Lie group `G2(C)`, no finite
  simple group `PSU(3,3)` as a unitary group, no notion of Lie primitive
  subgroup, and no dimension theory for closed subgroups of Lie groups.
  The embedding situation is therefore encoded by algebraic data:
  an ambient group `G` with a topology, a dimension function on its
  subgroups (the complex dimension of the intended closed subgroup:
  `G2(C)` has dimension 14, the `SL(3,C)` subgroup has dimension 8,
  finite subgroups have dimension 0, dimension is monotone), finite
  simple groups `Psu` of order 6048 and `Gl` of order 168 with injective
  homomorphisms into `G` (the Griess embeddings, unique up to conjugacy
  in the source), the closed proper `SL(3,C)` subgroup containing the
  `GL(3,2)` image, a finite overgroup `G2(2)` containing the `PSU(3,3)`
  image, and the non-containment of the `PSU(3,3)` image in any conjugate
  of the `SL(3,C)` subgroup (the 7-dimensional representation of
  `PSU(3,3)` is irreducible, while its restriction to an `SL(3,C)`
  subgroup is reducible). The ambient Lie group and the intended
  embeddings are part of the intended reading of this data, as fixed
  throughout the source question.
* Proof blocker (why this is statement-only): the `GL(3,2)` half follows
  immediately from the fields, using the `SL(3,C)` subgroup as a closed
  proper overgroup of dimension 8. The `PSU(3,3)` half does not: data
  satisfying the structural fields above could still place the
  `PSU(3,3)` image inside another positive-dimensional proper closed
  subgroup (for example an `A1 x A1`, principal `A1`, or torus-normalizer
  type subgroup). Ruling those out needs the Griess/Dynkin classification
  of the maximal positive-dimensional closed subgroups of `G2(C)`, the
  non-containment of `PSU(3,3)` in each maximal type from its character
  theory, and the theory of closed subgroups of Lie groups (identity
  components, normalizers, dimension). None of that infrastructure is
  in Mathlib, so the body of `main` stays `sorry` by design, awaiting
  human review of the translation.
-/

namespace OMA.S_mo_485778

/-- Algebraic data for the two finite subgroups of `G2(C)` in the source:
the ambient group with its dimension function on subgroups, the finite
simple groups `PSU(3,3)` (order 6048) and `GL(3,2)` (order 168) with their
injective Griess embeddings into `G2(C)`, the closed proper `SL(3,C)`
subgroup containing the `GL(3,2)` image, and a finite overgroup `G2(2)`
containing the `PSU(3,3)` image. -/
structure G2FiniteData (G Psu Gl : Type) [Group G] [TopologicalSpace G]
    [Group Psu] [Finite Psu] [IsSimpleGroup Psu]
    [Group Gl] [Finite Gl] [IsSimpleGroup Gl] where
  /-- The Griess embedding of `PSU(3,3)` into `G2(C)`. -/
  psuHom : Psu →* G
  /-- The `PSU(3,3)` embedding is faithful. -/
  psuHom_injective : Function.Injective psuHom
  /-- The Griess embedding of `GL(3,2)` into `G2(C)`. -/
  glHom : Gl →* G
  /-- The `GL(3,2)` embedding is faithful. -/
  glHom_injective : Function.Injective glHom
  /-- `PSU(3,3)` has order 6048: `27 * 8 * 28`, the centre being trivial
  since `gcd(3, 4) = 1`. -/
  card_psu : Nat.card Psu = 6048
  /-- `GL(3,2)` has order 168: `(8-1) * (8-2) * (8-4)`. -/
  card_gl : Nat.card Gl = 168
  /-- The `SL(3,C)` subgroup of `G2(C)`. -/
  sl3 : Subgroup G
  /-- The `SL(3,C)` subgroup is closed. -/
  sl3_closed : IsClosed (sl3 : Set G)
  /-- The `SL(3,C)` subgroup is proper. -/
  sl3_ne_top : sl3 ≠ ⊤
  /-- The `GL(3,2)` image lies in the `SL(3,C)` subgroup, via its
  3-dimensional complex representation. -/
  gl_le_sl3 : MonoidHom.range glHom ≤ sl3
  /-- The finite overgroup `G2(2)`, the automorphism group of `PSU(3,3)`,
  in `G2(C)`. -/
  g22 : Subgroup G
  /-- The `PSU(3,3)` image lies in `G2(2)`. -/
  psu_le_g22 : MonoidHom.range psuHom ≤ g22
  /-- `G2(2)` is finite, hence zero-dimensional; a finite overgroup does
  not obstruct Lie primitivity. -/
  g22_finite : (g22 : Set G).Finite
  /-- The `PSU(3,3)` image lies in no conjugate of the `SL(3,C)` subgroup:
  its 7-dimensional representation is irreducible, unlike the restriction
  to `SL(3,C)`. -/
  psu_not_le_sl3_conj : ∀ g : G,
    ¬ MonoidHom.range psuHom ≤ sl3.map (MulAut.conj g).toMonoidHom
  /-- The complex dimension of a subgroup of `G2(C)`. -/
  dim : Subgroup G → ℕ
  /-- `G2(C)` has complex dimension 14. -/
  dim_top : dim ⊤ = 14
  /-- Dimension is monotone under inclusion of subgroups. -/
  dim_mono : ∀ {K M : Subgroup G}, K ≤ M → dim K ≤ dim M
  /-- Finite subgroups are zero-dimensional. -/
  dim_finite : ∀ K : Subgroup G, (K : Set G).Finite → dim K = 0
  /-- The `SL(3,C)` subgroup has dimension 8. -/
  dim_sl3 : dim sl3 = 8

/-- A subgroup `H` of `G2(C)` is Lie primitive if every closed proper
subgroup containing it is zero-dimensional, i.e. finite: the definition
given in the source clarification. -/
def IsLiePrimitive {G Psu Gl : Type} [Group G] [TopologicalSpace G]
    [Group Psu] [Finite Psu] [IsSimpleGroup Psu]
    [Group Gl] [Finite Gl] [IsSimpleGroup Gl]
    (D : G2FiniteData G Psu Gl) (H : Subgroup G) : Prop :=
  ∀ K : Subgroup G, IsClosed (K : Set G) → H ≤ K → K ≠ ⊤ → D.dim K = 0

/-- The corrected conjunction asked for in the source: the `PSU(3,3)`
image is a Lie primitive subgroup of `G2(C)`, and the `GL(3,2)` image
is not. -/
theorem main :
    ∀ {G Psu Gl : Type} [Group G] [TopologicalSpace G]
      [Group Psu] [Finite Psu] [IsSimpleGroup Psu]
      [Group Gl] [Finite Gl] [IsSimpleGroup Gl]
      (D : G2FiniteData G Psu Gl),
      IsLiePrimitive D (MonoidHom.range D.psuHom) ∧
        ¬ IsLiePrimitive D (MonoidHom.range D.glHom) := by
  sorry

end OMA.S_mo_485778
