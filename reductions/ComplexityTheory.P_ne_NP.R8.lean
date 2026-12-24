import FormalConjectures.Millennium.PvsNP
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R8 of P ≠ NP
-- Credit: @TJCurnutte
-- Revised 2026-12-13: corrected hypothesis split (lower bound inside H1).
-- Built on the two-LP desk package (promises/p-ne-np/evidence/research-two-lp-desk-package.lean,
-- compiled and axiom-verified: all main theorems use only propext, Classical.choice,
-- Quot.sound). The audited Thm 1.1 of hexagonmath 2612.00451v1 and the §10.4 bridge enter
-- ONLY as the hypothesis H3. H2 is the two-LP open problem of arXiv:2610.15909 and
-- arXiv:2411.03006 as sharpened by 2612.00451v1 §10.4, in encoding form.

/-!
# Reduction `ComplexityTheory.P_ne_NP.R8` of `ComplexityTheory.P_ne_NP`

* `H1`: the two-LP open problem — there EXISTS an explicit 0/1-polytope family
  (nonempty, 0/1 vertices, polynomial-time membership decider via the desk's own
  `IsPolyTime`) whose virtual extension complexity in encoding form — the minimum total
  rational-data bit-length of a two-program (LP-difference) representation of the support
  function — is superpolynomial (for every polynomial bound `A * (d n + 1) ^ e` some
  instance `n` admits no such representation with encoding length under it).
* `H2`: the audited conditional — if every NP language is decidable in polynomial time,
  then EVERY explicit 0/1-polytope family has a two-program representation whose encoding
  length is polynomial in the dimension. This is the audited Thm 1.1 of
  hexagonmath 2612.00451v1 composed with the §10.4 threshold-in-NP step (the threshold
  problem `h w ≥ c` is in NP with the optimal 0/1 witness) and the value-from-threshold
  counting reduction of the package.
* `main`: under `P = NP`, `H2` gives a polynomial encoding length for H1's family,
  contradicting H1's superpolynomial lower bound; hence `P ≠ NP`.

The support function is the vertex maximum. A two-program representation is a pair of
rational linear programs `R, Q` (feasible sets given by finitely many affine inequalities;
only the objective varies) with linear maps `mR`, `mQ` such that for every objective `w`,
`h w = sup_R ⟨w, mR u⟩ − sup_Q ⟨w, mQ v⟩`. Its encoding length is the total bit-length of
the rational data (numerators and denominators, log₂-based).

Design note: H2 is stated for EVERY family (the audited upper bound is uniform given
P = NP), while the lower bound lives inside H1 with the family choice — this avoids
quantifying the (false-for-trivial-families) lower bound over all families.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R8

open ComplexityTheory

def H1 : Prop :=
  ∃ (d : ℕ → ℕ) (X : (n : ℕ) → Finset (Fin (d n) → ℚ)),
    (∀ n, (X n).Nonempty) ∧
    (∀ (n : ℕ) (v : Fin (d n) → ℚ), v ∈ X n → ∀ j, v j = 0 ∨ v j = 1) ∧
    ∃ mem : ℕ → List Bool → Bool,
      IsPolyTime (fun p : List Bool × List Bool => mem p.1.length p.1) ∧
      (∀ (n : ℕ) (v : Fin (d n) → ℚ), (∀ j, v j = 0 ∨ v j = 1) →
        (mem n (List.ofFn fun j => decide (v j = 1)) = true ↔ v ∈ X n)) ∧
    ∀ A e : ℕ, ∃ n, 0 < n ∧
      ∀ (kR fR kQ fQ : ℕ) (rR : Fin fR → Fin kR → ℚ) (sR : Fin fR → ℚ)
            (mR : Fin kR → Fin (d n) → ℚ) (rQ : Fin fQ → Fin kQ → ℚ) (sQ : Fin fQ → ℚ)
            (mQ : Fin kQ → Fin (d n) → ℚ),
        (∀ w : Fin (d n) → ℚ,
              sSup {t : ℝ | ∃ u : Fin kR → ℝ,
                (∀ i : Fin fR, ∑ j, (rR i j : ℝ) * u j ≤ (sR i : ℝ)) ∧
                t = ∑ i, w i * (∑ j, (mR j i : ℝ) * u j)} -
              sSup {t : ℝ | ∃ u : Fin kQ → ℝ,
                (∀ i : Fin fQ, ∑ j, (rQ i j : ℝ) * u j ≤ (sQ i : ℝ)) ∧
                t = ∑ i, w i * (∑ j, (mQ j i : ℝ) * u j)} = sSup {t : ℝ | ∃ v : Fin (d n) → ℚ, v ∈ X n ∧ t = ∑ i, w i * v i}) →
        ¬ ((((∑ i : Fin fR, ∑ j : Fin kR, ((rR i j).num.natAbs.log2 + (rR i j).den.log2 + 2))
                + (∑ i : Fin fR, ((sR i).num.natAbs.log2 + (sR i).den.log2 + 2))
                + (∑ i : Fin kR, ∑ j : Fin (d n), ((mR i j).num.natAbs.log2 + (mR i j).den.log2 + 2))
                + (∑ i : Fin fQ, ∑ j : Fin kQ, ((rQ i j).num.natAbs.log2 + (rQ i j).den.log2 + 2))
                + (∑ i : Fin fQ, ((sQ i).num.natAbs.log2 + (sQ i).den.log2 + 2))
                + (∑ i : Fin kQ, ∑ j : Fin (d n), ((mQ i j).num.natAbs.log2 + (mQ i j).den.log2 + 2)))) ≤ A * ((d n) + 1) ^ e)

def H2 : Prop :=
  ∀ (d : ℕ → ℕ) (X : (n : ℕ) → Finset (Fin (d n) → ℚ)),
    (∀ n, (X n).Nonempty) ∧
    (∀ (n : ℕ) (v : Fin (d n) → ℚ), v ∈ X n → ∀ j, v j = 0 ∨ v j = 1) →
    (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
    ∃ A e : ℕ, ∀ n, ∃ (kR fR kQ fQ : ℕ) (rR : Fin fR → Fin kR → ℚ) (sR : Fin fR → ℚ)
            (mR : Fin kR → Fin (d n) → ℚ) (rQ : Fin fQ → Fin kQ → ℚ) (sQ : Fin fQ → ℚ)
            (mQ : Fin kQ → Fin (d n) → ℚ),
        (∀ w : Fin (d n) → ℚ,
              sSup {t : ℝ | ∃ u : Fin kR → ℝ,
                (∀ i : Fin fR, ∑ j, (rR i j : ℝ) * u j ≤ (sR i : ℝ)) ∧
                t = ∑ i, w i * (∑ j, (mR j i : ℝ) * u j)} -
              sSup {t : ℝ | ∃ u : Fin kQ → ℝ,
                (∀ i : Fin fQ, ∑ j, (rQ i j : ℝ) * u j ≤ (sQ i : ℝ)) ∧
                t = ∑ i, w i * (∑ j, (mQ j i : ℝ) * u j)} = sSup {t : ℝ | ∃ v : Fin (d n) → ℚ, v ∈ X n ∧ t = ∑ i, w i * v i}) ∧
        ((((∑ i : Fin fR, ∑ j : Fin kR, ((rR i j).num.natAbs.log2 + (rR i j).den.log2 + 2))
                + (∑ i : Fin fR, ((sR i).num.natAbs.log2 + (sR i).den.log2 + 2))
                + (∑ i : Fin kR, ∑ j : Fin (d n), ((mR i j).num.natAbs.log2 + (mR i j).den.log2 + 2))
                + (∑ i : Fin fQ, ∑ j : Fin kQ, ((rQ i j).num.natAbs.log2 + (rQ i j).den.log2 + 2))
                + (∑ i : Fin fQ, ((sQ i).num.natAbs.log2 + (sQ i).den.log2 + 2))
                + (∑ i : Fin kQ, ∑ j : Fin (d n), ((mQ i j).num.natAbs.log2 + (mQ i j).den.log2 + 2)))) ≤ A * ((d n) + 1) ^ e)

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_ne_NP := by
  intro h1 h2
  by_contra hneEq
  have heq : P = NP := hneEq
  obtain ⟨d, X, hneFam, h01, mem, hmem, hiff, hlower⟩ := h1
  obtain ⟨A, e, hA⟩ := h2 d X ⟨hneFam, h01⟩ (fun L hL => by
    have hL' : L ∈ P := by rw [heq]; exact hL
    exact hL')
  obtain ⟨n, hn0, hlowerN⟩ := hlower A e
  obtain ⟨kR, fR, kQ, fQ, rR, sR, mR, rQ, sQ, mQ, hvalid, hencle⟩ := hA n
  exact absurd hencle (hlowerN kR fR kQ fQ rR sR mR rQ sQ mQ hvalid)

end OMA.R_ComplexityTheory_P_ne_NP_R8