import Mathlib

/-!
# Closed containment of open projections in C*-algebras

Source: https://mathoverflow.net/questions/221671
Credit: @bufoproover

Let A be a complex C*-algebra and let p and q be open projections in A**.
The source compares four conditions:

1. The closure of p is below q.
2. p ≤ q, and some open projection r satisfies rp = 0 and r ∨ q = 1.
3. p ≤ q, and some open projection r satisfies r ∧ p = 0 and r ∨ q = 1.
4. p ≤ q, and some open projection r satisfies (r ∧ p)° = 0 and r ∨ q = 1.

The forward implications hold in general, and the conditions are equivalent
for commutative A. The source gives counterexamples to the first two reverse
implications and asks whether the last reverse implication also fails.
The expected answer is that there exist a unital A and open projections p
and q satisfying condition 4 but not condition 3.

A** is the continuous complex bidual with the Arens product and the canonical
involution. Projections are self-adjoint idempotents. An open projection e
belongs to the weak-star closure of the embedded corner A ∩ e A** e.
The order, meet and join are those of all projections in A**, not just
the open ones. The unit is the greatest projection. The interior s° is
the greatest open projection below s; the closure of s is the least closed
projection above s, with closed meaning that the complementary projection
is open.
-/

namespace OMA.S_mo_221671

abbrev Bidual (A : Type*) [NonUnitalCStarAlgebra A] :=
  StrongDual ℂ (StrongDual ℂ A)

variable {A : Type*} [NonUnitalCStarAlgebra A]

noncomputable def arensMul (x y : Bidual A) : Bidual A :=
  let m := ContinuousLinearMap.mul ℂ A
  let c := ContinuousLinearMap.compL ℂ A A ℂ
  let d := (ContinuousLinearMap.compL ℂ A (A →L[ℂ] A) (StrongDual ℂ A)).flip m
  let e := ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ y
  x.comp (e.comp (d.comp c))

noncomputable def dualStar (f : StrongDual ℂ A) : StrongDual ℂ A :=
  let s : A →L⋆[ℂ] A :=
    ⟨(starLinearEquiv ℂ : A ≃ₗ⋆[ℂ] A).toLinearMap, continuous_star⟩
  let c : ℂ →L⋆[ℂ] ℂ :=
    ⟨(starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap, continuous_star⟩
  let g : A →L⋆[ℂ] ℂ := f.comp s
  c.comp g

def IsBidualProjection (p : Bidual A) : Prop :=
  arensMul p p = p ∧ ∀ f : StrongDual ℂ A, p (dualStar f) = star (p f)

abbrev Projection (A : Type*) [NonUnitalCStarAlgebra A] :=
  {p : Bidual A // IsBidualProjection p}

def projectionOrder (A : Type*) [NonUnitalCStarAlgebra A] : LE (Projection A) :=
  ⟨fun p q => arensMul q.val p.val = p.val⟩

def IsOpenProjection (p : Projection A) : Prop :=
  let i := NormedSpace.inclusionInDoubleDual ℂ A
  let w : Bidual A ≃ₗ[ℂ] WeakDual ℂ (StrongDual ℂ A) := by
    first
    | exact StrongDual.toWeakDual
    | exact StrongDual.toWeakDual ℂ (StrongDual ℂ A)
  w p.val ∈ closure {x : WeakDual ℂ (StrongDual ℂ A) |
    ∃ a : A, arensMul p.val (arensMul (i a) p.val) = i a ∧ x = w (i a)}

def JoinIsOne (r q : Projection A) : Prop :=
  letI : LE (Projection A) := projectionOrder A
  ∃ t : Projection A, IsLUB ({r, q} : Set (Projection A)) t ∧
    IsGreatest Set.univ t

def ConditionThree (p q : Projection A) : Prop :=
  letI : LE (Projection A) := projectionOrder A
  p ≤ q ∧ ∃ r : Projection A, IsOpenProjection r ∧
    (∃ z : Projection A, IsGLB ({r, p} : Set (Projection A)) z ∧ z.val = 0) ∧
    JoinIsOne r q

def ConditionFour (p q : Projection A) : Prop :=
  letI : LE (Projection A) := projectionOrder A
  p ≤ q ∧ ∃ r : Projection A, IsOpenProjection r ∧
    (∃ m z : Projection A, IsGLB ({r, p} : Set (Projection A)) m ∧
      IsGreatest {s : Projection A | IsOpenProjection s ∧ s ≤ m} z ∧
      z.val = 0) ∧
    JoinIsOne r q

theorem main :
    ∃ (A : Type) (hA : CStarAlgebra A),
      letI : CStarAlgebra A := hA
      ∃ p q : Projection A, IsOpenProjection p ∧ IsOpenProjection q ∧
        ConditionFour p q ∧ ¬ ConditionThree p q := by
  sorry

end OMA.S_mo_221671
