import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Distinct odd counts from overlapping blocks of 306

H1 is the orbit product estimate. H2 bounds the ratio of even to odd counts using integer powers.
H3 handles bounded minima. H4 is the remaining long-cycle exclusion.
No primitive period is assumed for the return time in the parent.
-/
open Function Finset CollatzConjecture
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2

def H1 : Prop :=
  ∀ x k : ℕ, 0 < k → collatzStep^[k] x = x →
    (∀ i < k, 3149150839155122112940 ≤ collatzStep^[i] x) →
    let S := (range k).image (fun i => collatzStep^[i] x)
    let O := (S.filter (fun z => z%2=1)).card
    let E := (S.filter (fun z => ¬z%2=1)).card
    3^O < 2^E ∧ 2^E * 3149150839155122112940000000^O ≤ 9447452517465366338820722533^O

def H2 : Prop :=
  ∀ O E : ℕ, 3^O < 2^E → 2^E * 3149150839155122112940000000^O ≤ 9447452517465366338820722533^O →
    103768467013*O < 65470613321*E ∧ 72057431991*E < 114208327604*O

def H3 : Prop :=
  ∀ n : ℕ, 600000 ≤ n → n < 3149150839155122112940 → ∃ i : ℕ, collatzStep^[i] n < n

def H4 : Prop :=
  ∀ n k : ℕ, 3149150839155122112940 ≤ n → 355504839929 ≤ k → collatzStep^[k] n = n →
    let S := (range k).image (fun i => collatzStep^[i] n)
    let O := (S.filter (fun z => z%2=1)).card
    let E := (S.filter (fun z => ¬z%2=1)).card
    137528045312 ≤ O → 217976794617 ≤ E →
    103768467013*O < 65470613321*E → 72057431991*E < 114208327604*O →
    2^E * 3149150839155122112940000000^O ≤ 9447452517465366338820722533^O → ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1.H3 := by
  intro orbit cmp bounded large n k o e hn _ _ _ _ hk _ _ _ _ _ hr
  by_cases hc : n < 3149150839155122112940
  · exact bounded n hn hc
  by_contra bad
  have hn' : 3149150839155122112940 ≤ n := by omega
  let S := (range k).image (fun i => collatzStep^[i] n)
  let O := S.filter (fun z => z%2=1)
  let E := S.filter (fun z => ¬z%2=1)
  have hall : ∀ i < k, 3149150839155122112940 ≤ collatzStep^[i] n :=
    fun i _ => hn'.trans (le_of_not_gt (fun hi => bad ⟨i,hi⟩))
  obtain ⟨hl,hu⟩ := orbit n k (by omega) hr hall
  change 3^O.card < 2^E.card at hl
  change 2^E.card*3149150839155122112940000000^O.card ≤ 9447452517465366338820722533^O.card at hu
  obtain ⟨h1,h2⟩ := cmp O.card E.card hl hu
  have hsum : O.card + E.card = S.card := card_filter_add_card_filter_not (fun z => z%2=1)
  have hle : S.card ≤ k := card_image_le.trans (card_range k).le
  have hO : 137528045312 ≤ O.card := by omega
  have hE : 217976794617 ≤ E.card := by omega
  exact bad (large n k hn' (by omega) hr hO hE h1 h2 hu)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2
