import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1` (`r ≤ 3`, `14 ≤ n`, `|L₃| ≤ n`):
Splits off the `Δ ≤ 4` equitable `(Δ + 1)`-coloring Opt-MCVC regime closed by the clean-room
Kierstead-Kostochka (2008) Hajnal-Szemeredi theorem (`hajnal_szemeredi_le4`), using `q = Δ + 1`
and the linearity identity `∑_{v ∈ b} dv(v) = 3 + dg(b)`.
This closes 58 new `(n, m, Δ)` slices beyond `2Δ ≤ q`, starting at `n = 14` (`Δ = 2, q = 3, m = 6`). -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- H1: Low-intersection-degree `Δ ≤ 4` regime closed by Hajnal-Szemeredi `(Δ + 1)`-coloring. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let dg (b : Finset (Fin n)) := ((L3.erase b).filter fun a => (b ∩ a).Nonempty).card
  14 ≤ n →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ Δ : ℕ, Δ ≤ 4 ∧ (∀ b ∈ L3, dg b ≤ Δ) ∧
    2 * (Δ + 1) + 3 * ((L3.card + Δ) / (Δ + 1)) + 1 ≤ n ∧
    (Δ + 1) + (3 + Δ) * ((L3.card + Δ) / (Δ + 1)) ≤ 3 * L3.card) →
  (¬ ∃ (q : ℕ) (c3 : ↑L3 → Fin q), 1 ≤ q ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c, 2 * q + ((L3.attach.filter fun B => c3 B = c).biUnion fun B => B.1).card + 1 ≤ n) ∧
    (∀ c, q ≤ ∑ v ∈ Finset.univ \ ((L3.attach.filter fun B => c3 B = c).biUnion fun B => B.1),
      ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: All-triples `14 ≤ n`, `|L₃| ≤ n` residual outside `2Δ ≤ q` and `Δ ≤ 4` Hajnal-Szemeredi. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let dg (T : Finset (Finset (Fin n))) x := ((T.erase x).filter fun b => (x ∩ b).Nonempty).card
  let N2 (T : Finset (Finset (Fin n))) v := T.filter fun e => e.card = 2 ∧ v ∈ e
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
  2 ≤ L3.card → L3.card ≤ n → (∀ b ∈ L, b.card ≤ 3) → n ≤ 2 * L3.card + 3 →
  (∃ v, n ≤ L3.card + (N2 L v).card) →
  (∃ b ∈ L3, n < ((univ.filter fun v => n ≤ L3.card + (N2 L v).card) ∪ b).card + L3.card) →
  (¬ ∃ (q : ℕ) (c3 : ↑L3 → Fin q), 1 ≤ q ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c, 2 * q + ((L3.attach.filter fun B => c3 B = c).biUnion fun B => B.1).card + 1 ≤ n) ∧
    (∀ c, q ≤ ∑ v ∈ univ \ ((L3.attach.filter fun B => c3 B = c).biUnion fun B => B.1),
      ∑ b ∈ L3.filter (v ∈ ·), (b.card - 2))) →
  (¬ ∃ q Δ : ℕ, 1 ≤ q ∧ 2 * Δ ≤ q ∧ (∀ b ∈ L3, dg L3 b ≤ Δ) ∧
    2 * q + 3 * ((L3.card + q - 1) / q) + 1 ≤ n ∧
    q + (3 + Δ) * ((L3.card + q - 1) / q) ≤ 3 * L3.card) →
  (¬ ∃ Δ : ℕ, Δ ≤ 4 ∧ (∀ b ∈ L3, dg L3 b ≤ Δ) ∧
    2 * (Δ + 1) + 3 * ((L3.card + Δ) / (Δ + 1)) + 1 ≤ n ∧
    (Δ + 1) + (3 + Δ) * ((L3.card + Δ) / (Δ + 1)) ≤ 3 * L3.card) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  intro hn hsize hlin hcov hcore hL3lo hL3hi htri hhalf hvex hbex hopt hne2
  by_cases hhs : ∃ Δ : ℕ, Δ ≤ 4 ∧
      (∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        (((L.filter (fun b => 3 ≤ b.card)).erase b).filter fun a => (b ∩ a).Nonempty).card ≤ Δ) ∧
      2 * (Δ + 1) + 3 * (((L.filter (fun b => 3 ≤ b.card)).card + Δ) / (Δ + 1)) + 1 ≤ n ∧
      (Δ + 1) + (3 + Δ) * (((L.filter (fun b => 3 ≤ b.card)).card + Δ) / (Δ + 1)) ≤
        3 * (L.filter (fun b => 3 ≤ b.card)).card
  · exact h1 n L hn hlin htri hhs hopt
  · exact h2 n L hn hsize hlin hcov (by convert hcore) hL3lo hL3hi htri hhalf hvex hbex
      (by convert hopt) (by convert hne2) (by convert hhs)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
