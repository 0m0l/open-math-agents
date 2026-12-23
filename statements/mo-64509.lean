import Mathlib

/-!
# Slope, central charge and phase
https://mathoverflow.net/questions/64509 (including the author's clarification).
References: Kontsevich and Soibelman, arXiv:0811.2435, Definition 1, pp. 20–21,
and Remark 2. For the heart interpretation see Bridgeland, arXiv:math/0611510,
as suggested in the comments, and arXiv:math/0212237, Example 5.4.

The graded Lie algebra definition only asks for a lattice homomorphism and
support control on the nonzero coefficients. It does not specify subobjects.
For the stability test one works in a heart, classically coherent sheaves on
a smooth projective curve. The coordinates of cl are rank and degree.
Additivity is expressed on a subobject and its quotient. A nonzero torsion
sheaf on a curve has positive length, hence positive degree. A bundle is
torsion free, so all its nonzero subsheaves have positive rank.

We compare actual principal arguments (division by pi preserves order).
The comparison on positive ranks is independent of dimension. On the whole
heart the extra positivity matters: in higher dimension a point sheaf can
have rank and degree both zero. No charge factoring through those coordinates
alone can then be a stability function on that heart.
-/

namespace OMA.S_mo_64509
open CategoryTheory CategoryTheory.Limits
noncomputable section

abbrev ClassPair := ℤ × ℤ

def slope (v : ClassPair) : ℝ := (v.2 : ℝ) / v.1

def Z : ClassPair →+ ℂ where
  toFun v := ⟨-(v.2 : ℝ), v.1⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' := by intros; apply Complex.ext <;> simp [add_comm]

def upper (z : ℂ) : Prop := 0 < z.im ∨ (z.im = 0 ∧ z.re < 0)

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

def slopeTest (cl : C → ClassPair) (E : C) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ (F : C) (i : F ⟶ E), Mono i → ¬ IsIso i →
    0 < (cl F).1 → (cl F).1 < (cl E).1 → R (slope (cl F)) (slope (cl E))

def phaseTest (cl : C → ClassPair) (E : C) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ (F : C) (i : F ⟶ E), Mono i → ¬ IsIso i → ¬ IsZero F →
    R (Z (cl F)).arg (Z (cl E)).arg

def torsionFree (cl : C → ClassPair) (E : C) : Prop :=
  ∀ (F : C) (i : F ⟶ E), Mono i → ¬ IsZero F → 0 < (cl F).1

/-- On a smooth curve the subbundles with bundle quotient are precisely
the kernels of surjections onto torsion-free sheaves. -/
def bundleTest (cl : C → ClassPair) (E : C) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ (B : C) (p : E ⟶ B), Epi p → torsionFree cl B →
    0 < (cl (kernel p)).1 → (cl (kernel p)).1 < (cl E).1 →
      R (slope (cl (kernel p))) (slope (cl E))

/-- The last comparison uses exact additivity and the torsion decomposition
of each quotient Q. No assumption compares the slopes or phases of subobjects. -/
theorem main :
    (¬ ∃ L : ClassPair →+ ℂ, ∀ x, 0 < x.1 → L x = (slope x : ℂ)) ∧
    (∀ x : ClassPair, ‖((x.1 : ℝ), (x.2 : ℝ))‖ ≤ ‖Z x‖) ∧
    (∀ x : ClassPair, 0 < x.1 →
      (Z x).arg = Real.pi / 2 + Real.arctan (slope x)) ∧
    (∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
      ((slope x < slope y ↔ (Z x).arg < (Z y).arg) ∧
       (slope x ≤ slope y ↔ (Z x).arg ≤ (Z y).arg))) ∧
    (∀ (cl : C → ClassPair),
      ((∃ X, ¬ IsZero X ∧ cl X = 0) →
        ¬ ∃ L : ClassPair →+ ℂ, ∀ X, ¬ IsZero X → upper (L (cl X))) ∧
      ((∀ X, IsZero X → cl X = 0) →
       (∀ X, ¬ IsZero X → 0 < (cl X).1 ∨ ((cl X).1 = 0 ∧ 0 < (cl X).2)) →
       (∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i)) →
       (∀ X, ¬ IsZero X → upper (Z (cl X))) ∧
       (∀ {F E : C} (i : F ⟶ E), Mono i →
         Z (cl E) = Z (cl F) + Z (cl (cokernel i))) ∧
       (∀ E, 0 < (cl E).1 →
         torsionFree cl E →
         (slopeTest cl E (· < ·) ↔ phaseTest cl E (· < ·)) ∧
         (slopeTest cl E (· ≤ ·) ↔ phaseTest cl E (· ≤ ·)) ∧
         ((∀ {A B : C}, (A ≅ B) → cl A = cl B) →
          (∀ Q : C, ∃ (B : C) (q : Q ⟶ B), Epi q ∧ (cl (kernel q)).1 = 0 ∧ torsionFree cl B) →
          (bundleTest cl E (· < ·) ↔ phaseTest cl E (· < ·)) ∧
          (bundleTest cl E (· ≤ ·) ↔ phaseTest cl E (· ≤ ·)))))) := by
  sorry

end
end OMA.S_mo_64509
