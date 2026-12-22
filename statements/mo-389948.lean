import Mathlib

/-!
# Generic rank of proper pushforward of the trivial line bundle

Source: https://mathoverflow.net/questions/389948
Credit: @TeranUpchurch

The source asks: given a proper surjective morphism `f : X -> Y` of
smooth projective varieties which are abelian varieties, with
`f_!` the proper pushforward on `K_0` sending `[M]` to
`sum_i (-1)^i [R^i f_* M]`, and `M` the structure sheaf `O_X`, GRR
implies the higher Chern classes of `f_![O_X]` vanish.  Is it
possible that `f_![O_X]` has generic rank zero, i.e. that it is zero
in `K_0(Y) ⊗ Q`?  The asker is interested in the covering case from
a Jacobian to an arbitrary abelian variety.

The comment thread resolves the shape of the answer, and this
statement encodes the corrected version (the comments, read in
full via the Stack Exchange API, are part of the source):

* Damian Rossler: by GRR for `f`, the rank of
  `Rf_* [O_X] = f_![O_X]` is zero if `dim X > dim Y`, and is the
  generic degree of `f` if `dim X = dim Y`.  The asker accepts
  this as a complete answer.
* abx: a surjective homomorphism of abelian varieties is flat
  (and the rank-zero conclusion holds when the fibers are
  connected).
* Sasha: for a covering (flat finite of positive degree) the
  rank of `R^0 f_* O_X` is the degree and higher direct images
  vanish, so the rank is positive in that case.

What is stated (`main`): there is a datum (below) with
`dim Y < dim X` and `f_![O_X] = 0` in `K_0(Y) ⊗ Q` — so yes,
generic rank zero can occur, exactly in the dimension-dropping
case (e.g. a projection of a product of abelian varieties) — and
for every datum with `dim X = dim Y` the class is nonzero in
`K_0(Y) ⊗ Q`, since its generic rank is the (positive) generic
degree.  In particular no covering between abelian varieties of
the same dimension, such as a Jacobian covering an abelian
variety, has `f_![O_X] = 0` rationally.

Encoding choices and limitations, stated plainly:

* Mathlib has proper morphisms (`IsProper`), smooth morphisms
  (`Smooth`), flat morphisms (`Flat`), surjective morphisms
  (`Surjective`), finite flat rank of a morphism
  (`Scheme.Hom.finrank`), integral schemes, and group schemes
  over a field (`GrpObj` in the cartesian monoidal category of
  schemes over `Spec k`).  An abelian variety over `k` is encoded
  as a proper, smooth, integral group scheme over `k` (compare
  Mathlib `AlgebraicGeometry.Group.Abelian`: a proper
  geometrically integral group scheme over a field is
  commutative).  Mathlib has no `IsProjective` predicate for
  scheme morphisms found by grep, so projectivity of the
  varieties is encoded as properness of the structure morphism
  to `Spec k`; abelian varieties are projective in the classical
  theory, and properness plus smoothness and integrality is the
  package used by the pushforward hypotheses.  The morphism
  `f` is a morphism in `Over (Spec k)` satisfying the group
  homomorphism equation for multiplication, as a surjective
  homomorphism of abelian varieties (the corrected hypothesis
  from the comments, replacing the original bare proper
  surjective morphism).

* Mathlib has no `K_0` of coherent sheaves on a scheme, no
  higher direct images `R^i f_*` as a developed API, and no GRR.
  The rational Grothendieck group `K_0(Y) ⊗ Q`, the class
  `f_![O_X]` in it, its generic rank, and its generic degree are
  therefore bundled fields of `AbelianPushforwardData`, together
  with the two cited inputs that the source and comments
  actually use: the GRR rank formula (zero if the dimension
  drops, the generic degree if it does not, and positivity of
  the degree for a surjective morphism of equal dimension
  varieties, cf. `Scheme.Hom.finrank` and its characterization
  by surjectivity for finite flat morphisms), flatness of a
  surjective homomorphism, and the source premise that the
  higher Chern classes vanish for abelian varieties (trivial
  tangent bundles), encoded as: rank zero implies the rational
  class is zero.  Dimension is `topologicalKrullDim` of the
  underlying scheme.

* No proof is claimed here: exhibiting the positive-dimensional
  abelian variety of the first clause inside Mathlib is the
  blocker for a proof batch (Mathlib has elliptic curves only as
  point-wise Weierstrass data, no elliptic-curve scheme with
  group law found by grep, and no coherent `K_0`/pushforward
  API).  The second clause does follow from the bundled fields.
-/

namespace OMA.S_mo_389948

open CategoryTheory AlgebraicGeometry

universe u

/-- The geometric and K-theoretic package of a surjective
homomorphism of abelian varieties over a field, with the
proper pushforward of the structure sheaf and its generic rank
as bundled rational K-theory data, together with the GRR
inputs used in the source and its comments. -/
structure AbelianPushforwardData where
  /-- The base field. -/
  K : Type u
  [fieldK : Field K]
  /-- The source abelian variety, as a group scheme over `k`. -/
  GX : Over (Spec (.of K))
  [grpX : GrpObj GX]
  [properX : IsProper GX.hom]
  [smoothX : Smooth GX.hom]
  [integralX : IsIntegral GX.left]
  /-- The target abelian variety. -/
  GY : Over (Spec (.of K))
  [grpY : GrpObj GY]
  [properY : IsProper GY.hom]
  [smoothY : Smooth GY.hom]
  [integralY : IsIntegral GY.left]
  /-- The morphism of abelian varieties over `k`. -/
  f : GX ⟶ GY
  /-- `f` is a group homomorphism. -/
  hom_mul : MonObj.mul ≫ f = MonoidalCategory.tensorHom f f ≫ MonObj.mul
  /-- `f` is proper. -/
  proper_f : IsProper f.left
  /-- `f` is surjective. -/
  surj_f : Surjective f.left
  /-- A surjective homomorphism of abelian varieties is flat. -/
  flat_f : Flat f.left
  /-- The rational Grothendieck group `K_0(Y) ⊗ Q`, bundled. -/
  K0Q : Type u
  [addCommK0Q : AddCommGroup K0Q]
  [moduleK0Q : Module ℚ K0Q]
  /-- The class `f_![O_X]` in `K_0(Y) ⊗ Q`, bundled. -/
  pushQ : K0Q
  /-- The generic rank, a `Q`-linear functional on `K_0(Y) ⊗ Q`. -/
  rankQ : K0Q →ₗ[ℚ] ℚ
  /-- The generic degree of `f`. -/
  deg : ℕ
  /-- GRR: if the dimension drops, the generic rank is zero. -/
  rank_of_dim_lt :
    topologicalKrullDim GY.left < topologicalKrullDim GX.left →
      rankQ pushQ = 0
  /-- GRR: in equal dimension, the generic rank is the generic
  degree. -/
  rank_of_dim_eq :
    topologicalKrullDim GX.left = topologicalKrullDim GY.left →
      rankQ pushQ = (deg : ℚ)
  /-- In equal dimension the generic degree is positive. -/
  degree_pos :
    topologicalKrullDim GX.left = topologicalKrullDim GY.left → 0 < deg
  /-- Source premise (GRR plus trivial tangent bundles of
  abelian varieties): the higher Chern classes of `f_![O_X]`
  vanish, so vanishing generic rank implies the rational class
  is zero. -/
  push_eq_zero_of_rank_eq_zero : rankQ pushQ = 0 → pushQ = 0

instance (D : AbelianPushforwardData) : AddCommGroup D.K0Q :=
  D.addCommK0Q

instance (D : AbelianPushforwardData) : Module ℚ D.K0Q :=
  D.moduleK0Q

/-- Generic rank zero for the proper pushforward of the trivial
line bundle between abelian varieties occurs exactly in the
dimension-dropping case: some surjective homomorphism of
abelian varieties with `dim Y < dim X` has `f_![O_X] = 0` in
`K_0(Y) ⊗ Q`, and every such homomorphism in equal dimension
has `f_![O_X]` nonzero in `K_0(Y) ⊗ Q` (its generic rank is the
positive generic degree). -/
theorem main :
    (∃ D : AbelianPushforwardData,
      topologicalKrullDim D.GY.left < topologicalKrullDim D.GX.left ∧
      D.pushQ = 0) ∧
    (∀ D : AbelianPushforwardData,
      topologicalKrullDim D.GX.left = topologicalKrullDim D.GY.left →
      D.pushQ ≠ 0) := by
  sorry

end OMA.S_mo_389948
