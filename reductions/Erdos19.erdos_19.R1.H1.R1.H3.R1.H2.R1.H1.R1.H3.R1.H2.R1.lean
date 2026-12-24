import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1` (mixed blocks, `14 ≤ n`, `|L₃| ≤ n`):
Replaces the vertex-excess bound `r * d` with the exact linearity-weighted block-sum identity
`wx(b) = ∑_{v ∈ b} ex(v) = |b| * (|b| - 2) + ∑_{a ∈ L₃.erase b, (b ∩ a).Nonempty} (|a| - 2)`,
eliminating the vertex-excess quantifier `d` completely (generalizing `H2.R1.H2.R1`). -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-- H1: Mixed-block `L₃` regime closed by linearity-weighted equitable `2Δ`-coloring. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let dg (b : Finset (Fin n)) := ((L3.erase b).filter fun a => (b ∩ a).Nonempty).card
  let wx (b : Finset (Fin n)) :=
    b.card * (b.card - 2) + ∑ a ∈ (L3.erase b).filter (fun a => (b ∩ a).Nonempty), (a.card - 2)
  14 ≤ n →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∃ q r W : ℕ, 1 ≤ q ∧ (∀ b ∈ L3, b.card ≤ r) ∧ (∀ b ∈ L3, 2 * dg b ≤ q) ∧
    (∀ b ∈ L3, wx b ≤ W) ∧
    2 * q + r * ((L3.card + q - 1) / q) + 1 ≤ n ∧
    q + W * ((L3.card + q - 1) / q) ≤ ∑ b ∈ L3, b.card * (b.card - 2)) →
  (¬ ∃ (q : ℕ) (c3 : ↑L3 → Fin q), 1 ≤ q ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c, 2 * q + ((L3.attach.filter fun B => c3 B = c).biUnion fun B => B.1).card + 1 ≤ n) ∧
    (∀ c, q ≤ ∑ v ∈ Finset.univ \ ((L3.attach.filter fun B => c3 B = c).biUnion fun B => B.1),
      ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Mixed-block `14 ≤ n`, `|L₃| ≤ n` residual outside the linearity-weighted `2Δ` bound. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let dg (T : Finset (Finset (Fin n))) x := ((T.erase x).filter fun b => (x ∩ b).Nonempty).card
  let N2 (T : Finset (Finset (Fin n))) v := T.filter fun e => e.card = 2 ∧ v ∈ e
  let wx b := b.card * (b.card - 2) + ∑ a ∈ (L3.erase b).filter fun a => (b ∩ a).Nonempty, (a.card - 2)
  14 ≤ n → (∀ a ∈ L, 2 ≤ a.card) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, n ≤ dg M a) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin n))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + (N2 M v \ univ.biUnion N).card ≤ n) ∧
      ∀ B, B ⊆ univ.filter (fun v => k + (N2 M v \ univ.biUnion N).card = n) → B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  2 ≤ L3.card → L3.card ≤ n → (∀ b ∈ L, 2 * b.card < n) → (∃ b ∈ L, 4 ≤ b.card) →
  (∃ b ∈ L3, n ≤ 2 * L3.card + b.card) →
  (∃ v, n ≤ L3.card + (N2 L v).card) →
  (∃ b ∈ L3, n < ((univ.filter fun v => n ≤ L3.card + (N2 L v).card) ∪ b).card + L3.card) →
  (¬ ∃ (q : ℕ) (c3 : ↑L3 → Fin q), 1 ≤ q ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c, 2 * q + ((L3.attach.filter fun B => c3 B = c).biUnion fun B => B.1).card + 1 ≤ n) ∧
    (∀ c, q ≤ ∑ v ∈ univ \ ((L3.attach.filter fun B => c3 B = c).biUnion fun B => B.1),
      ∑ b ∈ L3.filter (v ∈ ·), (b.card - 2))) →
  (¬ ∃ q r W : ℕ, 1 ≤ q ∧ (∀ b ∈ L3, b.card ≤ r) ∧ (∀ b ∈ L3, 2 * dg L3 b ≤ q) ∧ (∀ b ∈ L3, wx b ≤ W) ∧
    2 * q + r * ((L3.card + q - 1) / q) + 1 ≤ n ∧
    q + W * ((L3.card + q - 1) / q) ≤ ∑ b ∈ L3, b.card * (b.card - 2)) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  intro hn hsize hlin hcov hcore hL3lo hL3hi hsmall hge4 hhalf hvex hbex hopt _
  by_cases heq2 : ∃ q r W : ℕ, 1 ≤ q ∧
      (∀ b ∈ L.filter (fun b => 3 ≤ b.card), b.card ≤ r) ∧
      (∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        2 * (((L.filter (fun b => 3 ≤ b.card)).erase b).filter fun a => (b ∩ a).Nonempty).card ≤ q) ∧
      (∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        b.card * (b.card - 2) +
          ∑ a ∈ ((L.filter (fun b => 3 ≤ b.card)).erase b).filter (fun a => (b ∩ a).Nonempty), (a.card - 2) ≤ W) ∧
      2 * q + r * (((L.filter (fun b => 3 ≤ b.card)).card + q - 1) / q) + 1 ≤ n ∧
      q + W * (((L.filter (fun b => 3 ≤ b.card)).card + q - 1) / q) ≤
        ∑ b ∈ L.filter (fun b => 3 ≤ b.card), b.card * (b.card - 2)
  · exact h1 n L hn hlin heq2 hopt
  · exact h2 n L hn hsize hlin hcov (by convert hcore) hL3lo hL3hi hsmall hge4 hhalf
      hvex hbex (by convert hopt) (by convert heq2)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
