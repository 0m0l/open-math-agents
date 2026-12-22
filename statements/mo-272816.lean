import Mathlib

/-!
# Is there a reason nice coset representatives exist for Leech or E_8 lattice modulo 2?

Source: https://mathoverflow.net/questions/272816
Credit: @jagraj28

Tathagata Basak (MathOverflow, 2017) states, for the E_8 root lattice (assuming his
calculations are correct, not seen in print):
A full set of coset representatives for E_8/2E_8 consists of the zero vector, norm 2 vectors
chosen up to sign, and one norm 4 vector chosen from each coordinate frame of size 16. Here a
coordinate frame means a set of eight orthogonal norm 4 lattice vectors and their negatives.
(Counting identity: |E_8(0)| + |E_8(2)|/2 + |E_8(4)|/16 = |E_8/2E_8|, i.e. 1 + 120 + 135 = 256.)
His questions (is there a reason behind these facts, are there other examples, is the E_8
statement written out anywhere) are not formal; we formalize the precise E_8 claim above.

Interpretation choices:
- E_8 is realized in its standard even coordinate system: the vectors x in ℝ^8 whose
  coordinates are all integers or all in ℤ + 1/2, with even coordinate sum. Any model of E_8
  gives an equivalent statement.
- Norm means squared length (the Conway and Sloane convention, as in the source: norm 2 vectors
  are the 240 roots), computed with the standard inner product on ℝ^8.
- Two lattice vectors lie in the same coset of 2E_8 iff their difference is 2z with z in E_8.
- A coordinate frame is a set {± v_1, ..., ± v_8} where v_1, ..., v_8 are norm 4 vectors of E_8
  that are pairwise orthogonal.
- A set S is a choice as described when: S ⊆ E_8, 0 ∈ S, every element of S is 0 or has norm 2
  or norm 4, for each norm 2 vector v exactly one of v and -v lies in S, every norm 4 element
  of S lies in some coordinate frame, and every coordinate frame meets S in exactly one vector.
- The claim says that such choices exist and that every such choice is a full set of coset
  representatives: each lattice vector is congruent mod 2E_8 to exactly one element of S.
-/

namespace OMA.S_mo_272816

/-- The E_8 lattice in its even coordinate system: all coordinates in ℤ or all in ℤ + 1/2,
with even coordinate sum. -/
def E8 : Set (Fin 8 → ℝ) :=
  {x | ((∀ i, ∃ n : ℤ, x i = n) ∨ (∀ i, ∃ n : ℤ, x i = n + 1 / 2)) ∧
    ∃ m : ℤ, ∑ i, x i = 2 * m}

/-- Standard inner product on ℝ^8. -/
def ip (x y : Fin 8 → ℝ) : ℝ := ∑ i, x i * y i

/-- The norm (squared length) of a vector. -/
def nrm (x : Fin 8 → ℝ) : ℝ := ip x x

/-- `x` and `y` lie in the same coset of `2 E_8`. -/
def Cong (x y : Fin 8 → ℝ) : Prop := ∃ z ∈ E8, x - y = (2 : ℝ) • z

/-- A coordinate frame: eight pairwise orthogonal norm 4 vectors of E_8 and their negatives. -/
def IsFrame (F : Set (Fin 8 → ℝ)) : Prop :=
  ∃ v : Fin 8 → (Fin 8 → ℝ), (∀ i, v i ∈ E8 ∧ nrm (v i) = 4) ∧
    (∀ i j, i ≠ j → ip (v i) (v j) = 0) ∧ F = {w | ∃ i, w = v i ∨ w = -v i}

/-- `S` consists of the zero vector, the norm 2 vectors chosen up to sign, and one norm 4
vector chosen from each coordinate frame. -/
def IsNiceChoice (S : Set (Fin 8 → ℝ)) : Prop :=
  S ⊆ E8 ∧ (0 : Fin 8 → ℝ) ∈ S ∧
    (∀ s ∈ S, s = 0 ∨ nrm s = 2 ∨ nrm s = 4) ∧
    (∀ v ∈ E8, nrm v = 2 → (v ∈ S ↔ -v ∉ S)) ∧
    (∀ s ∈ S, nrm s = 4 → ∃ F, IsFrame F ∧ s ∈ F) ∧
    (∀ F, IsFrame F → ∃! w, w ∈ F ∧ w ∈ S)

/-- `S` is a full set of coset representatives of `E_8 / 2 E_8`. -/
def IsCosetReps (S : Set (Fin 8 → ℝ)) : Prop :=
  S ⊆ E8 ∧ ∀ x ∈ E8, ∃! s, s ∈ S ∧ Cong x s

theorem main :
    (∃ S, IsNiceChoice S) ∧ ∀ S, IsNiceChoice S → IsCosetReps S := by
  sorry

end OMA.S_mo_272816
