import Mathlib

/-!
# Finding coefficients in the Verlinde ideal

Source: https://mathoverflow.net/questions/404998

We use the usual character-ring presentation of the representation ring of
SU(m + 1): an integer polynomial ring on the elementary characters e₁ through
eₘ, with eₘ₊₁ = 1. In this presentation the character of a symmetric power is
the corresponding complete homogeneous polynomial, obtained from the inverse
of 1 - e₁ t + e₂ t² - ⋯. A highest-weight character can be entered in these
coordinates by the Jacobi–Trudi determinant. The search works for every element
of the character ring, so it also applies to every such determinant.

The source's first SU(3) identity is the Jacobi–Trudi formula for (4, 1),
so its symbols Lᵢ denote coordinate weights. In those coordinates 2L₁ + L₂
gives the partition (2, 1). We also state the decomposition for (3, 1),
which is the weight with fundamental-weight coordinates (2, 1).
-/

open scoped BigOperators

namespace OMA.S_mo_404998

abbrev CharacterRing (m : ℕ) := MvPolynomial (Fin m) ℤ

instance (m : ℕ) : Encodable (CharacterRing m) :=
  Encodable.ofEquiv ((Fin m →₀ ℕ) →₀ ℤ)
    { toFun := fun ⟨p⟩ => p
      invFun := fun p => ⟨p⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Elementary character e_(i+1), including the determinant character. -/
def elementary {R : Type*} [CommRing R] {m : ℕ} (e : Fin m → R) (i : ℕ) : R :=
  if hi : i < m then e ⟨i, hi⟩ else if i = m then 1 else 0

/-- Complete homogeneous characters with the determinant specialized to one. -/
def homogeneous {R : Type*} [CommRing R] {m : ℕ} (e : Fin m → R) : ℕ → R
  | 0 => 1
  | d + 1 => ∑ i : Fin (d + 1),
      (-1 : R) ^ i.val * elementary e i.val * homogeneous e (d - i.val)
termination_by d => d
decreasing_by omega

/-- The two-row Jacobi–Trudi formula for the partition (a, 1). -/
def twoRow {R : Type*} [CommRing R] {m : ℕ} (e : Fin m → R) (a : ℕ) : R :=
  homogeneous e a * homogeneous e 1 - homogeneous e (a + 1)

noncomputable def elementaryVariables (m : ℕ) : Fin m → CharacterRing m := MvPolynomial.X

noncomputable def generator (m k : ℕ) (i : Fin m) : CharacterRing m :=
  homogeneous (elementaryVariables m) (k + i.val + 1)

noncomputable def verlindeIdeal (m k : ℕ) : Ideal (CharacterRing m) :=
  Ideal.span (Set.range (generator m k))

def combination {R : Type*} [CommRing R] {m : ℕ} (g c : Fin m → R) : R :=
  ∑ i, c i * g i

/-- Natural-number codes enumerate all tuples of coefficient polynomials. -/
def tupleAt {R : Type*} [Encodable R] (m code : ℕ) : Option (Fin m → R) :=
  @Encodable.decode (Fin m → R) Encodable.finArrow code

def testCode {R : Type*} [CommRing R] [DecidableEq R] [Encodable R] {m : ℕ}
    (g : Fin m → R) (f : R) (code : ℕ) : Option (Fin m → R) :=
  match tupleAt m code with
  | none => none
  | some c => if combination g c = f then some c else none

/-- Search through codes from zero to the given bound, returning the first
tuple whose combination equals the input. Run with increasing bounds until it
returns a tuple. -/
def search {R : Type*} [CommRing R] [DecidableEq R] [Encodable R] {m : ℕ}
    (g : Fin m → R) (f : R) : ℕ → Option (Fin m → R)
  | 0 => testCode g f 0
  | b + 1 => (search g f b).orElse (fun _ => testCode g f (b + 1))

theorem main :
    (∀ (m k : ℕ) (f : CharacterRing m),
      (f ∈ verlindeIdeal m k ↔ ∃ b c, search (generator m k) f b = some c) ∧
        ∀ b c, search (generator m k) f b = some c → combination (generator m k) c = f) ∧
    twoRow (elementaryVariables 3) 2 ∉ verlindeIdeal 3 2 ∧
    twoRow (elementaryVariables 3) 3 =
      homogeneous (elementaryVariables 3) 1 * generator 3 2 0 - generator 3 2 1 := by
  sorry

end OMA.S_mo_404998
