import Mathlib

/-!
# Diagonal is representable then composition is representable

Source: https://mathoverflow.net/questions/316494

The post asks whether a representable map `p : M → D` from a manifold remains representable
after composition with a map of stacks `F : D → C` whose relative diagonal is representable.
The theorem refutes that displayed proposition. Identifying sufficient replacement hypotheses,
such as requiring `F` to be a representable submersion, is a separate question.

For a manifold `X`, the sheaf of smooth maps into `X` is a stack with discrete groupoids.
By Yoneda, morphisms between such stacks are smooth maps. The 2-fibre product for smooth
maps `f : X → Y` and `g : N → Y` evaluates on `T` to the pairs of smooth maps
`a : T → X` and `b : T → N` with `f ∘ a = g ∘ b`. A manifold represents this functor
exactly when it has compatible projections through which every such pair lifts uniquely
(`IsPullback`). These bijections are natural in `T` because they are induced by composition
with the projections. Thus `Representable` asks for a representing manifold for every
smooth base change into the target, as in Bunke–Schick, *Differential orbifold K-theory*,
§2.1.1–2 (https://epub.uni-regensburg.de/34519/1/2013-007-004-05.pdf#page=4).

Take `M = C = ℝ²`, `D = ℝ`, `p(x,y) = x`, and `F(x) = (x,0)`. The first clause says
that `p` is representable. The next two clauses identify the fibre product of `F` with itself
with `ℝ` via the two identity projections, and assert representability of the identity.
The relative diagonal is identified with that identity. The last clause shows that the
base change of `F ∘ p` along `q(u,v) = (u,u*v)` has no representing manifold.

The manifolds are Hausdorff, second countable, finite-dimensional real Mathlib manifolds of
class `C^∞` without boundary, including disconnected manifolds. The universe of the candidate
representing the last base change is arbitrary, as is its dimension. The last clause already
fails on tests in the universe of the real line, since the obstruction uses smooth curves from
that line. The positive universal properties are polymorphic in the test universe. A model
space can always be taken in the same universe as its carrier by using a universe lift of a
finite-dimensional Euclidean model. The obstruction takes place in a single chart and also
applies when different connected components are allowed to have different dimensions.

The live question has no answer, and no published resolution of this proposition was found.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_316494

/-- A finite-dimensional real smooth manifold without boundary. -/
structure SmoothManifold.{u} where
  model : Type u
  carrier : Type u
  [normedGroup : NormedAddCommGroup model]
  [normedSpace : NormedSpace ℝ model]
  [finiteDimensional : FiniteDimensional ℝ model]
  [topology : TopologicalSpace carrier]
  [charted : ChartedSpace model carrier]
  [smooth : IsManifold 𝓘(ℝ, model) ∞ carrier]
  [hausdorff : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]

namespace SmoothManifold

instance (X : SmoothManifold) : NormedAddCommGroup X.model := X.normedGroup
instance (X : SmoothManifold) : NormedSpace ℝ X.model := X.normedSpace
instance (X : SmoothManifold) : FiniteDimensional ℝ X.model := X.finiteDimensional
instance (X : SmoothManifold) : TopologicalSpace X.carrier := X.topology
instance (X : SmoothManifold) : ChartedSpace X.model X.carrier := X.charted
instance (X : SmoothManifold) : IsManifold 𝓘(ℝ, X.model) ∞ X.carrier := X.smooth
instance (X : SmoothManifold) : T2Space X.carrier := X.hausdorff
instance (X : SmoothManifold) : SecondCountableTopology X.carrier := X.secondCountable

abbrev Hom (X Y : SmoothManifold) :=
  ContMDiffMap 𝓘(ℝ, X.model) 𝓘(ℝ, Y.model) X.carrier Y.carrier ∞

noncomputable abbrev prod.{u,v} (X : SmoothManifold.{u}) (Y : SmoothManifold.{v}) : SmoothManifold.{max u v} where
  model := X.model × Y.model
  carrier := X.carrier × Y.carrier
  charted := prodChartedSpace X.model X.carrier Y.model Y.carrier
  smooth := by rw [modelWithCornersSelf_prod]; exact IsManifold.prod X.carrier Y.carrier

def fst (X Y : SmoothManifold) : Hom (X.prod Y) X :=
  ⟨Prod.fst, by rw [modelWithCornersSelf_prod]; exact contMDiff_fst⟩

def snd (X Y : SmoothManifold) : Hom (X.prod Y) Y :=
  ⟨Prod.snd, by rw [modelWithCornersSelf_prod]; exact contMDiff_snd⟩

noncomputable def pair {T X Y : SmoothManifold} (a : Hom T X) (b : Hom T Y) : Hom T (X.prod Y) :=
  ⟨fun t => (a t, b t), by rw [modelWithCornersSelf_prod]; exact a.contMDiff.prodMk b.contMDiff⟩

noncomputable abbrev line : SmoothManifold.{0} where
  model := ℝ
  carrier := ℝ

noncomputable abbrev plane : SmoothManifold.{0} where
  model := ℝ × ℝ
  carrier := ℝ × ℝ

end SmoothManifold

open SmoothManifold (Hom line plane)

/-- The projections of a representing manifold for the fibre product. -/
def IsPullback.{t,u,v,w,r} {X : SmoothManifold.{u}} {Y : SmoothManifold.{v}}
    {N : SmoothManifold.{w}} {P : SmoothManifold.{r}}
    (f : Hom X Y) (g : Hom N Y) (left : Hom P X) (right : Hom P N) : Prop :=
  f.comp left = g.comp right ∧
    ∀ (T : SmoothManifold.{t}) (a : Hom T X) (b : Hom T N), f.comp a = g.comp b →
      ∃! lift : Hom T P, left.comp lift = a ∧ right.comp lift = b

def HasPullback.{t,r,u,v,w} {X : SmoothManifold.{u}} {Y : SmoothManifold.{v}}
    {N : SmoothManifold.{w}} (f : Hom X Y) (g : Hom N Y) : Prop :=
  ∃ (P : SmoothManifold.{r}) (left : Hom P X) (right : Hom P N),
    IsPullback.{t,u,v,w,r} f g left right

def Representable.{t,r,u,v} {X : SmoothManifold.{u}} {Y : SmoothManifold.{v}}
    (f : Hom X Y) : Prop :=
  ∀ (N : SmoothManifold.{r}) (g : Hom N Y), HasPullback.{t,r,u,v,r} f g

noncomputable def p : Hom plane line := ⟨Prod.fst, contDiff_fst.contMDiff⟩

noncomputable def F : Hom line plane :=
  ⟨fun x => (x, 0), (contDiff_id.prodMk contDiff_const).contMDiff⟩

noncomputable def q : Hom plane plane :=
  ⟨fun x => (x.1, x.1 * x.2), (contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd)).contMDiff⟩

universe t u

theorem main :
    Representable.{t,u,0,0} p ∧
    IsPullback.{t,0,0,0,0} F F (P := line) ContMDiffMap.id ContMDiffMap.id ∧
    Representable.{t,u,0,0} (ContMDiffMap.id : Hom line line) ∧
    ¬ HasPullback.{0,u,0,0,0} (F.comp p) q := by
  sorry

end OMA.S_mo_316494
