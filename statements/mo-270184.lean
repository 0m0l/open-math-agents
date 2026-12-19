import Mathlib

namespace OMA.S_mo_270184

/-- Homogeneous coordinates for three labeled points on the projective line. -/
abbrev Triple (K : Type*) := Fin 3 → K × K

def wedge {K : Type*} [CommRing K] (u v : K × K) : K := u.1 * v.2 - u.2 * v.1

/-- For three equal positive weights, stability is exactly pairwise distinctness
of the projective points, expressed in homogeneous coordinates. -/
def Stable {K : Type*} [Field K] (p : Triple K) : Prop :=
  (∀ i, p i ≠ 0) ∧ ∀ i j, i ≠ j → wedge (p i) (p j) ≠ 0

def standard {K : Type*} [Field K] : Triple K := ![(1,0), (0,1), (1,1)]
def reversed : Triple ℝ := ![(1,0), (0,1), (-1,1)]

/-- The projective action of a two by two matrix, in homogeneous coordinates. -/
def Maps {K : Type*} [Field K] (a b c d : K) (p q : Triple K) : Prop :=
  ∀ i, wedge (a * (p i).1 + b * (p i).2, c * (p i).1 + d * (p i).2) (q i) = 0

/-- Title: What is the real locus of moduli space of stable weighted points?
Source: https://mathoverflow.net/questions/270184

Counterexample with three labeled points of equal weight. Every stable complex
triple is Möbius equivalent to the standard real triple, so its complex moduli
space, and hence its real locus, is a singleton. But there are at least two
real PSL₂-orbits: the standard and reversed triples. Positive determinant
matrices give exactly the PSL₂(ℝ) projective action. Thus even a bijection
between the proposed spaces is impossible, not merely the natural identification.
-/
theorem main :
    (∀ p : Triple ℂ, Stable p →
      ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧ Maps a b c d p standard) ∧
    Stable (standard : Triple ℂ) ∧
    Stable (standard : Triple ℝ) ∧ Stable reversed ∧
    ¬ (∃ a b c d : ℝ, 0 < a*d-b*c ∧ Maps a b c d standard reversed) := by
  sorry
end OMA.S_mo_270184
