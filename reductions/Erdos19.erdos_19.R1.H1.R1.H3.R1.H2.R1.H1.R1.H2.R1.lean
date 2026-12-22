import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1` (`r ≤ 3`, `14 ≤ n`, `|L₃| ≤ n`):
Splits off the regime where the intersection graph of `L₃` satisfies the equitable `2Δ`-coloring
bound for Opt-MCVC (`∃ q d, 1 ≤ q ∧ (∀ b ∈ L₃, 2 * dg L₃ b ≤ q) ∧ (∀ v, dv L₃ v ≤ d) ∧
2 * q + 3 * ⌈|L₃|/q⌉ + 1 ≤ n ∧ q + 3 * d * ⌈|L₃|/q⌉ ≤ 3 * |L₃|`).
This closes `Δ₃ = 2` for all `n ≥ 22`, `Δ₃ ≤ 3` for all `n ≥ 34`, `Δ₃ ≤ 4` for all `n ≥ 50`,
and asymptotically all `Δ₃ ≤ n / 12 - O(1)`. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-- H1: Low-degree `L₃` regime closed by equitable `2Δ`-coloring contradicting `¬Opt-MCVC`. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let dg (b : Finset (Fin n)) := ((L3.erase b).filter fun a => (b ∩ a).Nonempty).card
  let dv (v : Fin n) := (L3.filter fun b => v ∈ b).card
  14 ≤ n →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ q d : ℕ, 1 ≤ q ∧ (∀ b ∈ L3, 2 * dg b ≤ q) ∧ (∀ v, dv v ≤ d) ∧
    2 * q + 3 * ((L3.card + q - 1) / q) + 1 ≤ n ∧
    q + 3 * d * ((L3.card + q - 1) / q) ≤ 3 * L3.card) →
  (¬ ∃ (q : ℕ) (c3 : ↑L3 → Fin q), 1 ≤ q ∧
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c, 2 * q + ((L3.attach.filter fun B => c3 B = c).biUnion fun B => B.1).card + 1 ≤ n) ∧
    (∀ c, q ≤ ∑ v ∈ Finset.univ \ ((L3.attach.filter fun B => c3 B = c).biUnion fun B => B.1),
      ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: All-triples `14 ≤ n`, `|L₃| ≤ n` residual outside the equitable `2Δ`-coloring bound. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let fc {α} (T : Finset α) p := (T.filter p).card
  let dg (T : Finset (Finset (Fin n))) x := fc (T.erase x) fun b => (x ∩ b).Nonempty
  let dv (T : Finset (Finset (Fin n))) v := fc T (v ∈ ·)
  let N2 (T : Finset (Finset (Fin n))) v := (T.filter fun e => e.card = 2 ∧ v ∈ e)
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
      ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2))) →
  (¬ ∃ q d : ℕ, 1 ≤ q ∧ (∀ b ∈ L3, 2 * dg L3 b ≤ q) ∧ (∀ v, dv L3 v ≤ d) ∧
    2 * q + 3 * ((L3.card + q - 1) / q) + 1 ≤ n ∧
    q + 3 * d * ((L3.card + q - 1) / q) ≤ 3 * L3.card) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  intro hn hsize hlin hcov hcore hL3lo hL3hi htri hhalf hvex hbex hopt
  by_cases heq : ∃ q d : ℕ, 1 ≤ q ∧
      (∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        2 * (((L.filter (fun b => 3 ≤ b.card)).erase b).filter fun a => (b ∩ a).Nonempty).card ≤ q) ∧
      (∀ v : Fin n, ((L.filter (fun b => 3 ≤ b.card)).filter fun b => v ∈ b).card ≤ d) ∧
      2 * q + 3 * (((L.filter (fun b => 3 ≤ b.card)).card + q - 1) / q) + 1 ≤ n ∧
      q + 3 * d * (((L.filter (fun b => 3 ≤ b.card)).card + q - 1) / q) ≤
        3 * (L.filter (fun b => 3 ≤ b.card)).card
  · exact h1 n L hn htri heq hopt
  · exact h2 n L hn hsize hlin hcov (by convert hcore) hL3lo hL3hi htri hhalf hvex hbex hopt (by convert heq)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
