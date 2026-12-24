import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1` (mixed blocks, `14 ≤ n`, `|L₃| ≤ n`):
Splits off the `Δ ≤ 4` Hajnal-Szemeredi (`q ≤ 5`, `dg < q`) equitable-coloring Opt-MCVC regime
closed by the clean-room Kierstead-Kostochka (2008) formalization (`E19KK2008.hajnal_szemeredi_le4`),
using the exact linearity-weighted block-sum identity `wx(b)`.
The residual `H2` keeps both `2 * dg ≤ q` and `q ≤ 5 ∧ dg < q` in one unified quantifier. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-- H1: Mixed-block `Δ ≤ 4` regime closed by linearity-weighted Hajnal-Szemeredi `q`-coloring. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  let L3 := L.filter (3 ≤ ·.card)
  let dg b := ((L3.erase b).filter (fun a => (b ∩ a).Nonempty)).card
  let wx b := b.card * (b.card - 2) + ∑ a ∈ (L3.erase b).filter (fun a => (b ∩ a).Nonempty), (a.card - 2)
  14 ≤ n →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∃ q r W : ℕ, 1 ≤ q ∧ q ≤ 5 ∧ (∀ b ∈ L3, b.card ≤ r ∧ dg b < q ∧ wx b ≤ W) ∧
    2 * q + r * ((L3.card + q - 1) / q) + 1 ≤ n ∧
    q + W * ((L3.card + q - 1) / q) ≤ ∑ b ∈ L3, b.card * (b.card - 2)) →
  (¬ ∃ (q : ℕ) (c3 : ↑L3 → Fin q), 1 ≤ q ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c, 2 * q + ((L3.attach.filter (c3 · = c)).biUnion (·.1)).card + 1 ≤ n) ∧
    (∀ c, q ≤ ∑ v ∈ univ \ (L3.attach.filter (c3 · = c)).biUnion (·.1),
      ∑ b ∈ L3.filter (v ∈ ·), (b.card - 2))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Mixed-block `14 ≤ n`, `|L₃| ≤ n` residual outside `2Δ ≤ q` and `Δ ≤ 4` Hajnal-Szemeredi. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  let L3 := L.filter (3 ≤ ·.card)
  let mt (a b : Finset (Fin n)) := (a ∩ b).Nonempty
  let dg (T : Finset (Finset (Fin n))) x := ((T.erase x).filter (mt x)).card
  let N2 (T : Finset (Finset (Fin n))) v := T.filter fun e => e.card = 2 ∧ v ∈ e
  let wx b := b.card * (b.card - 2) + ∑ a ∈ (L3.erase b).filter (mt b), (a.card - 2)
  14 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, n ≤ dg M a) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin n))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + (N2 M v \ univ.biUnion N).card ≤ n) ∧
      ∀ B, B ⊆ univ.filter (fun v => k + (N2 M v \ univ.biUnion N).card = n) → B.Nonempty →
        ∃ x ∈ B, (((M.filter (·.card = 2)) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  2 ≤ L3.card → L3.card ≤ n → (∀ b ∈ L, 2 * b.card < n) → (∃ b ∈ L, 4 ≤ b.card) →
  (∃ b ∈ L3, n ≤ 2 * L3.card + b.card) →
  (∃ v, n ≤ L3.card + (N2 L v).card) →
  (∃ b ∈ L3, n < ((univ.filter fun v => n ≤ L3.card + (N2 L v).card) ∪ b).card + L3.card) →
  (¬ ∃ (q : ℕ) (c3 : ↑L3 → Fin q), 1 ≤ q ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c, 2 * q + ((L3.attach.filter (c3 · = c)).biUnion (·.1)).card + 1 ≤ n) ∧
    (∀ c, q ≤ ∑ v ∈ univ \ (L3.attach.filter (c3 · = c)).biUnion (·.1),
      ∑ b ∈ L3.filter (v ∈ ·), (b.card - 2))) →
  (¬ ∃ q r W : ℕ, 1 ≤ q ∧ (∀ b ∈ L3, b.card ≤ r ∧ wx b ≤ W) ∧
    ((∀ b ∈ L3, 2 * dg L3 b ≤ q) ∨ q ≤ 5 ∧ ∀ b ∈ L3, dg L3 b < q) ∧
    2 * q + r * ((L3.card + q - 1) / q) + 1 ≤ n ∧
    q + W * ((L3.card + q - 1) / q) ≤ ∑ b ∈ L3, b.card * (b.card - 2)) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  intro hn hsize hlin hcov hcore hL3lo hL3hi hsmall hge4 hhalf hvex hbex hopt hne2
  by_cases hhs : ∃ q r W : ℕ, 1 ≤ q ∧ q ≤ 5 ∧
      (∀ b ∈ L.filter (3 ≤ ·.card),
        b.card ≤ r ∧
        (((L.filter (3 ≤ ·.card)).erase b).filter fun a => (b ∩ a).Nonempty).card < q ∧
        b.card * (b.card - 2) +
          ∑ a ∈ ((L.filter (3 ≤ ·.card)).erase b).filter (fun a => (b ∩ a).Nonempty), (a.card - 2) ≤ W) ∧
      2 * q + r * (((L.filter (3 ≤ ·.card)).card + q - 1) / q) + 1 ≤ n ∧
      q + W * (((L.filter (3 ≤ ·.card)).card + q - 1) / q) ≤
        ∑ b ∈ L.filter (3 ≤ ·.card), b.card * (b.card - 2)
  · exact h1 n L hn hlin (by convert hhs) (by convert hopt)
  · refine h2 n L hn hsize hlin hcov (by convert hcore) hL3lo hL3hi hsmall hge4 hhalf
      hvex hbex (by convert hopt) ?_
    rintro ⟨q, r, W, hq1, hbw, hdg_or, hcap, hsum⟩
    rcases hdg_or with h2d | ⟨hq5, hdlt⟩
    · apply hne2
      refine ⟨q, r, W, hq1, fun b hb => (hbw b hb).1, ?_, fun b hb => (hbw b hb).2, hcap, hsum⟩
      intro b hb; convert h2d b hb
    · apply hhs
      exact ⟨q, r, W, hq1, hq5, fun b hb => ⟨(hbw b hb).1, hdlt b hb, (hbw b hb).2⟩, hcap, hsum⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
