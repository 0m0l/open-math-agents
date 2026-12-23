import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic

/-!
# Manifolds up to homeomorphisms VS Manifolds up to homotopy equivalence

Source: https://mathoverflow.net/questions/401026

The question forms the Grothendieck group completion `K(M)` of the commutative monoid `M` of
manifolds under Cartesian product and studies the map `K(i) : K(M) → K(N)` induced by the
surjective homomorphism `i : M → N` to homotopy equivalence classes. The top comments establish
three structural facts about the group completion `K(M)` of a commutative monoid `M`:
1. A surjective monoid homomorphism `i : M →* N` induces a surjective homomorphism
   `K(i) : K(M) →* K(N)`.
2. Two elements `x, y : M` become equal in `K(M)` iff `∃ z, x * z = y * z`; in particular
   `x ^ 2 = y ^ 2` implies `of x * (of y)⁻¹` is 2-torsion in `K(M)`, yet `x ≠ y` with
   `x ^ 2 = y ^ 2` can still have `of x * (of y)⁻¹ = 1` in `K(M)` (Comment [6]).
3. Any multiplicative invariant `P : M →* G` into a commutative group `G` (such as the
   Poincaré polynomial into rational functions, Comment [4]) extends uniquely to `K(M) →* G`.
-/

namespace OMA.S_mo_401026

/-- Equivalence relation defining the multiplicative Grothendieck group of a commutative monoid. -/
def grothSetoid (M : Type) [CommMonoid M] : Setoid (M × M) where
  r p q := ∃ c : M, p.1 * q.2 * c = q.1 * p.2 * c
  iseqv :=
    { refl := fun p => ⟨1, rfl⟩
      symm := fun ⟨c, hc⟩ => ⟨c, hc.symm⟩
      trans := fun {p q r} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
        ⟨q.2 * c₁ * c₂, by
          calc p.1 * r.2 * (q.2 * c₁ * c₂)
              = (p.1 * q.2 * c₁) * r.2 * c₂ := by simp only [mul_left_comm, mul_comm]
            _ = (q.1 * p.2 * c₁) * r.2 * c₂ := by rw [h₁]
            _ = (q.1 * r.2 * c₂) * p.2 * c₁ := by simp only [mul_left_comm, mul_comm]
            _ = (r.1 * q.2 * c₂) * p.2 * c₁ := by rw [h₂]
            _ = r.1 * p.2 * (q.2 * c₁ * c₂) := by simp only [mul_left_comm, mul_comm]⟩ }

/-- The Grothendieck group (group completion) `K(M)` of a commutative monoid `M`. -/
def Groth (M : Type) [CommMonoid M] : Type := Quotient (grothSetoid M)

instance instCommGroupGroth (M : Type) [CommMonoid M] : CommGroup (Groth M) where
  mul := Quotient.lift₂ (fun p q => Quotient.mk (grothSetoid M) (p.1 * q.1, p.2 * q.2))
    (fun p₁ p₂ q₁ q₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => Quotient.sound ⟨c₁ * c₂, by
      calc p₁.1 * p₂.1 * (q₁.2 * q₂.2) * (c₁ * c₂)
          = (p₁.1 * q₁.2 * c₁) * (p₂.1 * q₂.2 * c₂) := by
            simp only [mul_left_comm, mul_comm]
        _ = (q₁.1 * p₁.2 * c₁) * (q₂.1 * p₂.2 * c₂) := by rw [h₁, h₂]
        _ = q₁.1 * q₂.1 * (p₁.2 * p₂.2) * (c₁ * c₂) := by
            simp only [mul_left_comm, mul_comm]⟩)
  one := Quotient.mk (grothSetoid M) (1, 1)
  inv := Quotient.lift (fun p => Quotient.mk (grothSetoid M) (p.2, p.1))
    (fun p q ⟨c, hc⟩ => Quotient.sound ⟨c, by
      calc p.2 * q.1 * c = q.1 * p.2 * c := by rw [mul_comm p.2 q.1]
        _ = p.1 * q.2 * c := hc.symm
        _ = q.2 * p.1 * c := by rw [mul_comm p.1 q.2]⟩)
  mul_assoc a b c := by
    induction a using Quotient.ind with
    | _ p =>
      induction b using Quotient.ind with
      | _ q =>
        induction c using Quotient.ind with
        | _ r =>
          exact Quotient.sound ⟨1, by simp [mul_assoc]⟩
  one_mul a := by
    induction a using Quotient.ind with
    | _ p => exact Quotient.sound ⟨1, by simp⟩
  mul_one a := by
    induction a using Quotient.ind with
    | _ p => exact Quotient.sound ⟨1, by simp⟩
  mul_comm a b := by
    induction a using Quotient.ind with
    | _ p =>
      induction b using Quotient.ind with
      | _ q =>
        exact Quotient.sound ⟨1, by simp only [mul_assoc, mul_left_comm, mul_comm]⟩
  inv_mul_cancel a := by
    induction a using Quotient.ind with
    | _ p => exact Quotient.sound ⟨1, by simp only [mul_one, mul_comm]⟩

/-- Canonical map `M →* K(M)`. -/
def of (M : Type) [CommMonoid M] : M →* Groth M where
  toFun x := Quotient.mk (grothSetoid M) (x, 1)
  map_one' := rfl
  map_mul' _ _ := Quotient.sound ⟨1, by simp⟩

/-- Functorial map `K(i) : K(M) →* K(N)` induced by `i : M →* N`. -/
def map {M N : Type} [CommMonoid M] [CommMonoid N] (i : M →* N) : Groth M →* Groth N where
  toFun := Quotient.lift (fun p => Quotient.mk (grothSetoid N) (i p.1, i p.2))
    (fun p q ⟨c, hc⟩ => Quotient.sound ⟨i c, by
      have h := congrArg i hc
      simpa [map_mul] using h⟩)
  map_one' := Quotient.sound ⟨1, by simp⟩
  map_mul' a b := by
    induction a using Quotient.ind with
    | _ p =>
      induction b using Quotient.ind with
      | _ q => exact Quotient.sound ⟨1, by simp⟩

/-- Surjectivity of `K(i)`, cancellation/2-torsion behavior (including `x ≠ y`, `x² = y²`
collapsing to `1` in `K(M)`), and the universal property of `K(M)`. -/
theorem main :
    (∀ (M N : Type) [CommMonoid M] [CommMonoid N] (i : M →* N),
      Function.Surjective i → Function.Surjective (map i)) ∧
    (∀ (M : Type) [CommMonoid M] (x y : M),
      (of M x = of M y ↔ ∃ z : M, x * z = y * z) ∧
      (x ^ 2 = y ^ 2 → (of M x * (of M y)⁻¹) ^ 2 = 1)) ∧
    (∃ (M : Type) (_ : CommMonoid M) (x y : M),
      x ≠ y ∧ x ^ 2 = y ^ 2 ∧ of M x * (of M y)⁻¹ = 1) ∧
    (∀ (M G : Type) [CommMonoid M] [CommGroup G] (P : M →* G),
      ∃! Q : Groth M →* G, Q.comp (of M) = P) := by
  sorry

end OMA.S_mo_401026
