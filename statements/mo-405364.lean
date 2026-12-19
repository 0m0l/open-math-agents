import Mathlib

/-!
Source: https://mathoverflow.net/questions/405364

For the wedge of two circles, stratified by the common point and the two open
intervals, is the full dg subcategory on the two degree-zero constant complex
sheaves supported on the respective closed circles formal? The claim is yes.

We use the exit-path model (as in the comments on the source). Its quiver has a
source at the common point and two arrows from the source to each interval.
There are no composable nonidentity arrows. The four arrows are the four
germs of the intervals at the common point. By the exit-path description of
constructible sheaves, the two sheaves correspond to representations that are
one-dimensional at the source and their own interval, with both corresponding
arrow maps equal to the identity, and zero at the other interval.

The projective at the source has space ℂ at the source and ℂ² at each interval,
with the two arrows the two coordinate inclusions. The augmentation onto the
i-th representation is the identity at the source and the sum of the
coordinates at interval i, with zero map at the other interval. Its kernel is
zero at the source and therefore projective, a sum of projectives at the sinks.
The kernel inclusion into the source projective gives a resolution in degrees
−1 and 0. The Hom complexes of the two resolutions give a dg model of the
specified full subcategory. Their only possibly nonzero terms are in degrees
0 and 1, since any map from the source projective to a representation vanishing
at the source is zero.

Formality here is witnessed by an identity-on-objects dg quasi-isomorphism
from the cohomology category. In degree 0, cohomology is the actual cycle space.
In degree 1, a complement to the boundaries gives linear representatives of
all cohomology classes. For the representatives to give the dg functor they
must be closed under composition with degree-zero cycles on both sides.
Degree-one pairs compose to zero because degree 2 vanishes.
-/

namespace OMA.S_mo_405364

abbrev Interval := Fin 2
abbrev Stalk := Fin 2 → ℂ

def augmentation (i k : Interval) : Stalk →ₗ[ℂ] ℂ :=
  if i = k then
    (LinearMap.proj (0 : Fin 2) : Stalk →ₗ[ℂ] ℂ) +
      (LinearMap.proj (1 : Fin 2) : Stalk →ₗ[ℂ] ℂ)
  else 0

abbrev Kernel (i k : Interval) := (augmentation i k).ker

abbrev HomZero (i j : Interval) :=
  ℂ × ((k : Interval) → Kernel i k →ₗ[ℂ] Kernel j k)

abbrev HomOne (i _j : Interval) :=
  (k : Interval) → Kernel i k →ₗ[ℂ] Stalk

def differential (i j : Interval) : HomZero i j →ₗ[ℂ] HomOne i j where
  toFun f k := (augmentation j k).ker.subtype.comp (f.2 k) -
    f.1 • (augmentation i k).ker.subtype
  map_add' f g := by
    ext k x t
    change (((f.2 k x + g.2 k x : Kernel j k) : Stalk) t) -
      (f.1 + g.1) * (x : Stalk) t =
      ((f.2 k x : Stalk) t - f.1 * (x : Stalk) t) +
      ((g.2 k x : Stalk) t - g.1 * (x : Stalk) t)
    simp only [Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' c f := by
    ext k x t
    change ((c • f.2 k x : Kernel j k) : Stalk) t - (c * f.1) * (x : Stalk) t =
      c * ((f.2 k x : Stalk) t - f.1 * (x : Stalk) t)
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

def identity (i : Interval) : HomZero i i :=
  (1, fun _ => LinearMap.id)

def compZero {i j k : Interval} (g : HomZero j k) (f : HomZero i j) : HomZero i k :=
  (g.1 * f.1, fun l => (g.2 l).comp (f.2 l))

def compLeft {i j k : Interval} (g : HomZero j k) (f : HomOne i j) : HomOne i k :=
  g.1 • f

def compRight {i j k : Interval} (g : HomOne j k) (f : HomZero i j) : HomOne i k :=
  fun l => (g l).comp (f.2 l)

abbrev Cycles (i j : Interval) := (differential i j).ker
abbrev Boundaries (i j : Interval) := (differential i j).range

/-- A zero-differential dg subcategory inducing an isomorphism on cohomology.
Its degree-zero terms are the cycles and its degree-one terms are chosen
representatives. The inclusions and the maps to cohomology preserve grading,
identities, differential and composition. -/
def HasFormalModel : Prop :=
  ∃ reps : (i j : Interval) → Submodule ℂ (HomOne i j),
    (∀ i j, IsCompl (Boundaries i j) (reps i j)) ∧
    (∀ i, identity i ∈ Cycles i i) ∧
    (∀ i j k (g : HomZero j k) (f : HomZero i j),
      g ∈ Cycles j k → f ∈ Cycles i j → compZero g f ∈ Cycles i k) ∧
    (∀ i j k (g : HomZero j k) (f : HomOne i j),
      g ∈ Cycles j k → f ∈ reps i j → compLeft g f ∈ reps i k) ∧
    (∀ i j k (g : HomOne j k) (f : HomZero i j),
      g ∈ reps j k → f ∈ Cycles i j → compRight (k := k) g f ∈ reps i k)

theorem main : HasFormalModel := by sorry

end OMA.S_mo_405364
