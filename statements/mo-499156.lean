import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Data.Setoid.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Order.Minimal
import Mathlib.Order.WellQuasiOrder

/-!
# A finite antichain presentation for the graded modules in question (3)

Source: https://mathoverflow.net/questions/499156

We answer the third numbered question, which specifies the grading
((1,0)mapsto(-1,-1)), ((0,1)mapsto(1,-1)).
Choose a finite generating list for the graded set. For each ordered pair
of generators, record the minimal exponent pairs on the first generator
that coincide with a translate of the second. These minimal pairs form
a finite antichain. An arbitrary relation is detected by comparing the
explicit degrees and then checking whether the exponent on the first
generator dominates one of the recorded pairs. Thus the finite data
describe every relation, including those arbitrarily far from the
generating degrees. The quotient recovers the graded set and its
linearization, with every monomial action intertwined.
-/

namespace OMA.S_mo_499156

abbrev Exponent := ℕ × ℕ
abbrev Degree := ℤ × ℤ

def weight (a : Exponent) : Degree :=
  ((a.2 : ℤ) - a.1, -(a.1 : ℤ) - a.2)

variable {S : Type*} [AddAction Exponent S] {ι : Type*}

def value (g : ι → S) (w : ι × Exponent) : S := w.2 +ᵥ g w.1

/-- Exponents on generator i whose elements also lie in the orbit of generator j. -/
def meets (g : ι → S) (i j : ι) (a : Exponent) : Prop :=
  ∃ b : Exponent, a +ᵥ g i = b +ᵥ g j

def minimalMeet (g : ι → S) (i j : ι) : Set Exponent :=
  {a | Minimal (meets g i j) a}

abbrev Presented (g : ι → S) := Quotient (Setoid.ker (value g))

def wordDegree (degree : S → Degree) (g : ι → S) (w : ι × Exponent) : Degree :=
  weight w.2 + degree (g w.1)

def translate (g : ι → S) (a : Exponent) : Presented g → Presented g :=
  Quotient.map (fun w : ι × Exponent => (w.1, a + w.2)) (by
    intro w z h
    change w.2 +ᵥ g w.1 = z.2 +ᵥ g z.1 at h
    change (a + w.2) +ᵥ g w.1 = (a + z.2) +ᵥ g z.1
    simp only [add_vadd, h])

theorem main :
    ∀ {S ι : Type*} [AddAction Exponent S] [Finite ι]
      (degree : S → Degree) (g : ι → S),
      (∀ a s, degree (a +ᵥ s) = weight a + degree s) →
      Function.Surjective (value g) →
      (∀ i j, (minimalMeet g i j).Finite ∧ IsAntichain (· ≤ ·) (minimalMeet g i j)) ∧
      (∀ w z : ι × Exponent,
        (⟦w⟧ : Presented g) = ⟦z⟧ ↔
          wordDegree degree g w = wordDegree degree g z ∧
            ∃ a ∈ minimalMeet g w.1 z.1, a ≤ w.2) ∧
      ∀ (K : Type*) [Field K],
        ∃ e : (Presented g →₀ K) ≃ₗ[K] (S →₀ K),
          (∀ w : ι × Exponent, ∀ c : K,
            e (Finsupp.single ⟦w⟧ c) = Finsupp.single (value g w) c ∧
              degree (value g w) = wordDegree degree g w) ∧
          (∀ a : Exponent, ∀ f : Presented g →₀ K,
            e (Finsupp.mapDomain (translate g a) f) =
              Finsupp.mapDomain (fun s : S => a +ᵥ s) (e f)) := by
  sorry

end OMA.S_mo_499156
