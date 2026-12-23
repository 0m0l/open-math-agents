import Mathlib

/-!
For https://mathoverflow.net/questions/314327, how do the even sign changes in the
type D Weyl denominator give the Schur expansion of the product of one minus each
pairwise product of variables? In rank m+1 the shifted exponent list starts at
zero through m. Flipping column j replaces j by 2m-j. The unused sign on the zero
weight enforces even parity, so any subset of the columns below m occurs once.
Sorting gives the beta numbers of the partition, in increasing order. Its arms
are the occupied positions above m minus m+1, and its legs are m minus the holes
at or below m. The theorem identifies these as the Frobenius pairs (a-1,a) and
proves the signed Schur product identity with the Vandermonde denominator cleared.
The identity holds over any commutative ring, also when variables coincide.
The question had no posted MathOverflow answer at the time of formalization.
The identity itself is the first formula of Macdonald, Symmetric Functions and Hall
Polynomials, Section I.5, Example 9 (going back to Littlewood); the question asks how
it follows from the type D denominator formula, and this is a proof of it.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_314327
open Finset Matrix

def beta {m : ℕ} (s : Finset (Fin (m+1))) (j : Fin (m+1)) : ℕ :=
  if j ∈ s then 2*m-j.val else j.val

noncomputable def increasing {m : ℕ} (s : Finset (Fin (m+1))) : Fin (m+1) → ℕ :=
  beta s ∘ Tuple.sort (beta s)

def halfSize {m : ℕ} (s : Finset (Fin (m+1))) := ∑ j ∈ s, (m-j.val)

theorem main : ∀ (m : ℕ) (R : Type) [CommRing R] (x : Fin (m+1) → R),
    ((∏ i, ∏ j ∈ Ioi i, (1-x i*x j)) * (vandermonde x).det =
      ∑ s ∈ (univ.erase (Fin.last m)).powerset, (-1:R)^(halfSize s) *
        (Matrix.of (fun i j => x i ^ increasing s j)).det) ∧
    ∀ s ∈ (univ.erase (Fin.last m)).powerset, ∀ d : ℕ,
      (m+1+d ∈ Set.range (increasing s) ↔ ∃ j ∈ s, m-j.val = d+1) ∧
      ((d ≤ m ∧ m-d ∉ Set.range (increasing s)) ↔ ∃ j ∈ s, m-j.val = d) := by sorry
end OMA.S_mo_314327
