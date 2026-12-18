import Mathlib

/-!
# The pullback and the proposed Artin factorization

Source https://mathoverflow.net/questions/193755

The first conclusion makes the pullback isomorphism in Cohen and Wu,
Corollary 2.6, explicit. Here `P` and `Q` stand for `P_n` and `P_{n+1}`.
The split exact sequence for deleting the last strand supplies `forget`,
`sectionMap`, and `kernel`, with the latter sending a free generator
to the corresponding pure braid winding around the last strand. The
conjugation formulas on the generating pure braids are Theorem 2.3,
applied to the inverse of the conjugating braid.

The second conclusion tests the claimed factorization for the
standard free basis and the maps in Definition 2.4. The kernel
generator for the last two strands is the square of the corresponding
Artin generator. Its action is therefore the square of the explicit
action in Theorem 2.1. The strand count is at least three.
-/

namespace OMA.S_mo_193755

abbrev OldFree (n : ℕ) := FreeGroup (Fin n)

abbrev NewFree (n : ℕ) := FreeGroup (Option (Fin n))

/-- Left coordinates for the holomorph. The paper's pair `(f, h)`
has left coordinates `(f h, f)`. -/
abbrev Hol (n : ℕ) :=
  OldFree n ⋊[MonoidHom.id (MulAut (OldFree n))] MulAut (OldFree n)

/-- The subgroup of pairs whose actions on the free kernel agree. -/
def Pullback {n : ℕ} {P : Type} [Group P] (A : P →* MulAut (OldFree n)) :
    Subgroup (P × Hol n) where
  carrier := {pair | A pair.1 = pair.2.right}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change A a.1 = a.2.right at ha
    change A b.1 = b.2.right at hb
    change A (a.1 * b.1) = (a.2 * b.2).right
    rw [map_mul, SemidirectProduct.mul_right, ha, hb]
  inv_mem' := by
    intro a ha
    change A a.1 = a.2.right at ha
    change A (a.1⁻¹) = (a.2⁻¹).right
    rw [map_inv, SemidirectProduct.inv_right, ha]

/-- Inclusion of the first `n` free generators. -/
def oldInclusion (n : ℕ) : OldFree n →* NewFree n :=
  FreeGroup.lift (fun i => FreeGroup.of (some i))

/-- The underlying endomorphism of `E = e ∘ χ` on a holomorph element.
A left coordinate `w = f h` conjugates the new generator by `w`. -/
def holAction {n : ℕ} (z : Hol n) : NewFree n →* NewFree n :=
  FreeGroup.lift fun
    | some i => oldInclusion n (z.right (FreeGroup.of i))
    | none =>
        oldInclusion n z.left * FreeGroup.of none * (oldInclusion n z.left)⁻¹

/-- The last adjacent Artin generator, with the convention of Theorem 2.1. -/
def lastArtinGenerator {n : ℕ} (i : Fin n) : NewFree n →* NewFree n :=
  FreeGroup.lift fun
    | some j => if j = i then FreeGroup.of none else FreeGroup.of (some j)
    | none => (FreeGroup.of none)⁻¹ * FreeGroup.of (some i) * FreeGroup.of none

theorem main :
    ∀ (r : ℕ) (P Q : Type) [Group P] [Group Q]
      (A : P →* MulAut (OldFree (r + 2)))
      (forget : Q →* P) (sectionMap : P →* Q) (kernel : OldFree (r + 2) →* Q)
      (generators : Set P),
      Function.Injective kernel →
      (∀ q, forget q = 1 ↔ q ∈ kernel.range) →
      (∀ b, forget (sectionMap b) = b) →
      Subgroup.closure generators = ⊤ →
      (∀ b ∈ generators, ∀ i, kernel (A b (FreeGroup.of i)) =
        sectionMap b * kernel (FreeGroup.of i) * (sectionMap b)⁻¹) →
      (∃ equiv : Q ≃* Pullback A,
        (∀ q, (equiv q).val.1 = forget q) ∧
        (∀ x, (equiv (kernel x)).val = (1, ⟨x, 1⟩)) ∧
        (∀ b, (equiv (sectionMap b)).val = (b, ⟨1, A b⟩))) ∧
      (∀ (artin : Q →* MulAut (NewFree (r + 2))),
        let i := Fin.last (r + 1)
        let adjacent := lastArtinGenerator i
        (artin (kernel (FreeGroup.of i))).toMonoidHom = adjacent.comp adjacent →
        ∀ I : Q → Hol (r + 2), ∃ q, (artin q).toMonoidHom ≠ holAction (I q)) := by
  sorry

end OMA.S_mo_193755
