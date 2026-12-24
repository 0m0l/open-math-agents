import Mathlib.Data.Complex.Basic
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MO 499669. The Picard number is not determined by the two degrees

Work over ℂ and keep the smooth cubic C : y²z − x³ + xz² = 0 fixed.
Compare the lines y = 0 and z = 0. We compute on the normal double covers,
not on their minimal resolutions.

Use the analytic exponential sequence on each cover, with Picard group
H¹ of the sheaf of units by GAGA. The background inputs are as follows.
Global units have logarithms (the surface is compact and connected);
H¹ and H² of the structure sheaf vanish since its finite pushforward
is O plus O(-2) on the plane. In particular Pic⁰ vanishes. The two smooth
branches meeting to order m give locally w² = v(v - uᵐ), hence after
completing the square an A_(2m-1) singularity. The links are rational
homology spheres, so rational Poincaré duality gives b₀ = b₄ = 1 and
b₁ = b₃. We use these general facts explicitly. The exponential connecting
isomorphism, b₁ = 0, and the Picard number are derived, not inputs.

Compute the Euler characteristic by additivity and multiplicativity for
finite unramified covers off the branch curve. The plane has Euler number 3,
the line 2 and the smooth plane cubic 0 by the genus formula. Only the
number of distinct intersection points enters inclusion-exclusion.
Below the two branch loci are computed from the homogeneous polynomial,
including the points at infinity, and the two integer Picard numbers are
recovered from the Euler identity. No prescribed singularity list is used.
-/

namespace OMA.S_mo_499669

def cubic (x y z : ℂ) : ℂ := y^2*z - x^3 + x*z^2

/-- The disjoint affine and infinity charts of a projective line. -/
def linePoint : Option ℂ → ℂ × ℂ
  | none => (1, 0)
  | some t => (t, 1)

/-- The two lines are parametrized by [x:z] and [x:y], respectively. -/
def intersections (line : ℂ → ℂ → ℂ) : Set (Option ℂ) :=
  {p | line (linePoint p).1 (linePoint p).2 = 0}

def secant (x z : ℂ) : ℂ := cubic x 0 z

def flex (x y : ℂ) : ℂ := cubic x y 0

/-- Stratification into the unramified double cover and ramification locus. -/
noncomputable def coverEuler (s : Set (Option ℂ)) : ℤ :=
  let branch : ℤ := 2 + 0 - (s.ncard : ℤ)
  2 * (3 - branch) + branch

open CategoryTheory Abelian

noncomputable section

abbrev Zsheaf {C : Type} [Category.{0} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{0}] :=
  (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))

/-- The rank of the analytic Picard group H¹(Oˣ) of the cover.
The last input is the Euler characteristic computed by stratification. -/
def PicardRank (s : Set (Option ℂ)) (r : ℕ) : Prop :=
  ∀ {C : Type} [Category.{0} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{0}] [HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
    (O units : Sheaf J AddCommGrpCat.{0}) (i : Zsheaf J ⟶ O) (exp : O ⟶ units)
    (z : i ≫ exp = 0),
    (ShortComplex.mk i exp z).ShortExact →
    Function.Surjective (Sheaf.H.map exp 0) →
    Subsingleton (Sheaf.H O 1) → Subsingleton (Sheaf.H O 2) →
    let b := fun n : ℕ => (Module.finrank ℤ (Sheaf.H (Zsheaf J) n) : ℤ)
    b 0 = 1 → b 4 = 1 → b 3 = b 1 →
    b 0 - b 1 + b 2 - b 3 + b 4 = coverEuler s →
    Module.finrank ℤ (Sheaf.H units 1) = r

theorem main :
    (∀ x y z : ℂ, cubic x y z = 0 →
      -3*x^2 + z^2 = 0 → 2*y*z = 0 → y^2 + 2*x*z = 0 →
      x = 0 ∧ y = 0 ∧ z = 0) ∧
    intersections secant = {some (0 : ℂ), some 1, some (-1)} ∧
    intersections flex = {some (0 : ℂ)} ∧
    PicardRank (intersections secant) 5 ∧
    PicardRank (intersections flex) 3 := by
  sorry

end
end OMA.S_mo_499669
