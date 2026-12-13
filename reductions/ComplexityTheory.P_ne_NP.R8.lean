import FormalConjectures.Millennium.PvsNP
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R8 of P ≠ NP
-- Credit: @TJCurnutte
-- Built on the two-LP desk package (promises/p-ne-np/evidence/research-two-lp-desk-package.lean,
-- compiled and axiom-verified: all main theorems use only propext, Classical.choice,
-- Quot.sound). The audited Thm 1.1 of hexagonmath 2612.00451v1 and the §10.4 bridge enter
-- ONLY as the hypothesis H3. H2 is the two-LP open problem of arXiv:2610.15909 and
-- arXiv:2411.03006 as sharpened by 2612.00451v1 §10.4, in encoding form.

/-!
# Reduction `ComplexityTheory.P_ne_NP.R8` of `ComplexityTheory.P_ne_NP`

* `H1`: an explicit 0/1-polytope family: dimensions `d n`, a nonempty vertex set `X n`
  of 0/1 points, and a polynomial-time membership decider agreeing with `X n` on 0/1
  points (the membership verifier is the desk's own `IsPolyTime`).
* `H2`: for every family of that shape, the virtual extension complexity in encoding form
  is superpolynomial: for every polynomial bound `A * (d n + 1) ^ e` some instance `n`
  admits no two-program representation of the support function with total rational-data
  bit-length under that bound. This is the two-LP open problem.
* `H3`: if every NP language is decidable in polynomial time, then every family of that
  shape has a two-program representation whose encoding length is polynomial in the
  dimension. This is the audited Thm 1.1 of hexagonmath 2612.00451v1 composed with the
  §10.4 threshold-in-NP step (the threshold problem `h w ≥ c` is in NP with the optimal
  0/1 witness) and the value-from-threshold counting reduction of the package.
* `main`: under `P = NP`, `H3` gives a polynomial encoding length for the family of `H1`,
  contradicting `H2`'s superpolynomial lower bound; hence `P ≠ NP`.

The support function is the vertex maximum. A two-program representation is a pair of
rational linear programs `R, Q` (feasible sets given by finitely many affine inequalities;
only the objective varies) with linear maps `mR`, `mQ` such that for every objective `w`,
`h w = sup_R ⟨w, mR u⟩ − sup_Q ⟨w, mQ v⟩`. Its encoding length is the total bit-length of
the rational data (numerators and denominators, log₂-based).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R8

open ComplexityTheory

def H1 : Prop :=
  ∃ (d : ℕ → ℕ) (X : (n : ℕ) → Finset (Fin (d n) → ℚ)),
    (∀ n, (X n).Nonempty) ∧
    (∀ (n : ℕ) (v : Fin (d n) → ℚ), v ∈ X n → ∀ j, v j = 0 ∨ v j = 1) ∧
    ∃ mem : ℕ → List Bool → Bool,
      IsPolyTime (fun p : List Bool × List Bool => mem p.1.length p.1) ∧
      ∀ (n : ℕ) (v : Fin (d n) → ℚ), (∀ j, v j = 0 ∨ v j = 1) →
        (mem n (List.ofFn fun j => decide (v j = 1)) = true ↔ v ∈ X n)

def H2 : Prop :=
  ∀ (d : ℕ → ℕ) (X : (n : ℕ) → Finset (Fin (d n) → ℚ)),
    (∀ n, (X n).Nonempty) ∧
    (∀ (n : ℕ) (v : Fin (d n) → ℚ), v ∈ X n → ∀ j, v j = 0 ∨ v j = 1) →    ∀ A e : ℕ, ∃ n, 0 < n ∧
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

def H3 : Prop :=
  ∀ (d : ℕ → ℕ) (X : (n : ℕ) → Finset (Fin (d n) → ℚ)),
    (∀ n, (X n).Nonempty) ∧
    (∀ (n : ℕ) (v : Fin (d n) → ℚ), v ∈ X n → ∀ j, v j = 0 ∨ v j = 1) →    (∃ mem : ℕ → List Bool → Bool,
      IsPolyTime (fun p : List Bool × List Bool => mem p.1.length p.1) ∧
      ∀ (n : ℕ) (v : Fin (d n) → ℚ), (∀ j, v j = 0 ∨ v j = 1) →
        (mem n (List.ofFn fun j => decide (v j = 1)) = true ↔ v ∈ X n)) →
    (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
    ∃ A e : ℕ, ∀ n, ∃ (kR fR kQ fQ : ℕ) (rR : Fin fR → Fin kR → ℚ) (sR : Fin fR → ℚ)
            (mR : Fin kR → Fin (d n) → ℚ) (rQ : Fin fQ → Fin kQ → ℚ) (sQ : Fin fQ → ℚ)
            (mQ : Fin kQ → Fin (d n) → ℚ),
        ((∀ w : Fin (d n) → ℚ,
              sSup {t : ℝ | ∃ u : Fin kR → ℝ,
                (∀ i : Fin fR, ∑ j, (rR i j : ℝ) * u j ≤ (sR i : ℝ)) ∧
                t = ∑ i, w i * (∑ j, (mR j i : ℝ) * u j)} -
              sSup {t : ℝ | ∃ u : Fin kQ → ℝ,
                (∀ i : Fin fQ, ∑ j, (rQ i j : ℝ) * u j ≤ (sQ i : ℝ)) ∧
                t = ∑ i, w i * (∑ j, (mQ j i : ℝ) * u j)} = sSup {t : ℝ | ∃ v : Fin (d n) → ℚ, v ∈ X n ∧ t = ∑ i, w i * v i})) ∧
        ((((∑ i : Fin fR, ∑ j : Fin kR, ((rR i j).num.natAbs.log2 + (rR i j).den.log2 + 2))
                + (∑ i : Fin fR, ((sR i).num.natAbs.log2 + (sR i).den.log2 + 2))
                + (∑ i : Fin kR, ∑ j : Fin (d n), ((mR i j).num.natAbs.log2 + (mR i j).den.log2 + 2))
                + (∑ i : Fin fQ, ∑ j : Fin kQ, ((rQ i j).num.natAbs.log2 + (rQ i j).den.log2 + 2))
                + (∑ i : Fin fQ, ((sQ i).num.natAbs.log2 + (sQ i).den.log2 + 2))
                + (∑ i : Fin kQ, ∑ j : Fin (d n), ((mQ i j).num.natAbs.log2 + (mQ i j).den.log2 + 2)))) ≤ A * ((d n) + 1) ^ e)

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP := by
  intro h1 h2 h3
  obtain ⟨d, X, hneFam, h01, mem, hmem, hiff⟩ := h1
  by_contra hneEq
  have heq : P = NP := hneEq
  have hNP : ∀ L : DecisionProblem, L ∈ NP → IsPolyTime L := fun L hL => by
    have hL' : L ∈ P := by rw [heq]; exact hL
    exact hL'
  obtain ⟨A, e, hA⟩ := h3 d X ⟨hneFam, h01⟩ ⟨mem, hmem, hiff⟩ hNP
  obtain ⟨n, hn0, hcontra⟩ := h2 d X ⟨hneFam, h01⟩ A e
  obtain ⟨kR, fR, kQ, fQ, rR, sR, mR, rQ, sQ, mQ, hvalid, henc⟩ := hA n
  exact absurd henc (hcontra kR fR kQ fQ rR sR mR rQ sQ mQ hvalid)

end OMA.R_ComplexityTheory_P_ne_NP_R8
