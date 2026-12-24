import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1

/-! Reduction `OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1`:
Splits `R2.H3.R1.H4.R1.H2` (`6 ≤ D_b`, `24 ≤ n`, `12 ≤ u`) cleanly into:
- `H1`: `q_CL(u, D_b) ≤ n - 1` with Two-Stage Arbitrary-Subset König-Galvin Split OR Exact-Row `B_{≥3}`-Peeling V3.
- `H2`: `q_CL(u, D_b) ≤ n - 1` narrowed open leaf excluding `H1`.
- `H3`: Ultra-tight `n ≤ q_CL(u, D_b)` corner (`6 ≤ D_b`, `|D₀| + 2 * D_b ≤ u`, `b + u ≤ q_CL`). -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1

open Finset
open scoped Classical

/-- H1: Uniform `6 ≤ D_b` Two-Stage König-Galvin Split OR Exact-Row `B_{≥3}`-Peeling V3 when `q_CL ≤ n - 1`. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    24 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ b ∈ L, ∃ Db : ℕ,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let deg (v : Fin n) := (LU.filter (fun e => v ∈ e)).card
      let nonhit (x y : Fin n) := ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a
      let rG (x : Fin n) := (U.filter (nonhit x)).card
      let cG (S : Finset (Fin n)) (y : Fin n) := (S.filter (fun x => nonhit x y)).card
      let kgOk (S : Finset (Fin n)) (K : ℕ) := (∀ x ∈ S, rG x ≤ K) ∧ (∀ y ∈ U, cG S y ≤ K) ∧
        (∀ x ∈ S, ∀ y ∈ U, nonhit x y → K + deg x + deg y ≤ n - 1)
      let Bhigh := b.filter (fun x => 3 ≤ deg x)
      let Blow := b \ Bhigh
      let B0 := b.filter (fun x => deg x = 0)
      let B1 := b.filter (fun x => deg x = 1)
      let C0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0 ∧ deg y = U.card - 1)
      let qCL := (3 * U.card - 5 + 3 * min (Db - 1) ((U.card - 2) / 2)) / 2 + 1
      n ≤ 2 * b.card ∧ 12 ≤ U.card ∧ 6 ≤ Db ∧ qCL ≤ n - 1 ∧
      (∀ x ∈ b, deg x ≤ Db) ∧ (∃ x ∈ b, deg x = Db) ∧
      ((∃ BH ⊆ b, ∃ KH KL : ℕ, kgOk BH KH ∧
          (∀ x ∈ b \ BH, rG x ≤ KL) ∧ (∀ y ∈ U, cG (b \ BH) y ≤ KL) ∧
          (∀ x ∈ b \ BH, ∀ y ∈ U, nonhit x y → KL + deg x + deg y + cG BH y ≤ n - 1)) ∨
       (3 ≤ Blow.card ∧ C0.card ≤ B0.card + B1.card ∧
          (∀ x ∈ B0, rG x ≤ Blow.card) ∧ (∀ x ∈ B1, rG x ≤ Blow.card - 1) ∧
          (∀ x ∈ Blow \ (B0 ∪ B1), rG x ≤ Blow.card - 2) ∧ ∃ KH : ℕ, kgOk Bhigh KH))) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: Uniform `6 ≤ D_b`, `q_CL ≤ n - 1` open leaf excluding Two-Stage König-Galvin Split and Exact-Row `B_{≥3}`-Peeling V3. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    24 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∃ b ∈ L, ∃ Db : ℕ,
      let U := univ \ b
      let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
      let deg v := (LU.filter fun e => v ∈ e).card
      let nh x y := ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a
      let rG x := (U.filter (nh x)).card
      let cG (S : Finset (Fin n)) y := (S.filter fun x => nh x y).card
      let kgOk (S : Finset (Fin n)) K := (∀ x ∈ S, rG x ≤ K) ∧ (∀ y ∈ U, cG S y ≤ K) ∧
        (∀ x ∈ S, ∀ y ∈ U, nh x y → K + deg x + deg y ≤ n - 1)
      let Bhigh := b.filter fun x => 3 ≤ deg x
      let Blow := b \ Bhigh
      let B0 := b.filter fun x => deg x = 0
      let B1 := b.filter fun x => deg x = 1
      let D0 := U.filter fun y => (LU.filter fun e => y ∈ e ∧ (e ∩ b).Nonempty).card = 0
      let C0 := D0.filter fun y => deg y = U.card - 1
      let qCL := (3 * U.card - 5 + 3 * min (Db - 1) ((U.card - 2) / 2)) / 2 + 1
      n ≤ 2 * b.card ∧ 12 ≤ U.card ∧ 6 ≤ Db ∧ D0.card + 2 * Db ≤ U.card ∧ qCL ≤ n - 1 ∧
      (∀ x ∈ b, deg x ≤ Db) ∧ (∃ x ∈ b, deg x = Db) ∧
      b.card + 1 < qCL ∧ (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧ b.card + 1 ≤ LU.card ∧
      ¬ (∃ BH ⊆ b, ∃ KH KL : ℕ, kgOk BH KH ∧
          (∀ x ∈ b \ BH, rG x ≤ KL) ∧ (∀ y ∈ U, cG (b \ BH) y ≤ KL) ∧
          (∀ x ∈ b \ BH, ∀ y ∈ U, nh x y → KL + deg x + deg y + cG BH y ≤ n - 1)) ∧
      ¬ (3 ≤ Blow.card ∧ C0.card ≤ B0.card + B1.card ∧
          (∀ x ∈ B0, rG x ≤ Blow.card) ∧ (∀ x ∈ B1, rG x ≤ Blow.card - 1) ∧
          (∀ x ∈ Blow \ (B0 ∪ B1), rG x ≤ Blow.card - 2) ∧ ∃ KH : ℕ, kgOk Bhigh KH)) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: Ultra-tight `n ≤ q_CL(u, D_b)` corner (`6 ≤ D_b`, `12 ≤ u`, `|D₀| + 2 * D_b ≤ u`, `b ≈ u`). -/
def H3 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    24 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∃ b ∈ L, ∃ Db : ℕ,
      let U := Finset.univ \ b
      let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
      let D0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0)
      let qCL := (3 * U.card - 5 + 3 * min (Db - 1) ((U.card - 2) / 2)) / 2 + 1
      n ≤ 2 * b.card ∧ 12 ≤ U.card ∧ 6 ≤ Db ∧ D0.card + 2 * Db ≤ U.card ∧ n ≤ qCL ∧
      (∀ x ∈ b, (LU.filter (fun e => x ∈ e)).card ≤ Db) ∧
      (∃ x ∈ b, (LU.filter (fun e => x ∈ e)).card = Db) ∧
      (∀ a ∈ LU, (a ∩ U).card + 3 ≤ U.card) ∧ b.card + 1 ≤ LU.card) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 n L hn24 hsize hlin hcov hcore hnoNear
    ⟨b, hb, Db, h2b, hu12, hDb6, hD0, hdeg, ⟨xD, hxDb, hxDeq⟩, hbq, hcap, hLU, _⟩
  let U := Finset.univ \ b
  let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
  let deg (v : Fin n) := (LU.filter (fun e => v ∈ e)).card
  let nonhit (x y : Fin n) := ¬ ∃ a ∈ LU, x ∈ a ∧ y ∈ a
  let rG (x : Fin n) := (U.filter (nonhit x)).card
  let cG (S : Finset (Fin n)) (y : Fin n) := (S.filter (fun x => nonhit x y)).card
  let kgOk (S : Finset (Fin n)) (K : ℕ) := (∀ x ∈ S, rG x ≤ K) ∧ (∀ y ∈ U, cG S y ≤ K) ∧
    (∀ x ∈ S, ∀ y ∈ U, nonhit x y → K + deg x + deg y ≤ n - 1)
  let Bhigh := b.filter (fun x => 3 ≤ deg x)
  let Blow := b \ Bhigh
  let B0 := b.filter (fun x => deg x = 0)
  let B1 := b.filter (fun x => deg x = 1)
  let D0 := U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0)
  let C0 := D0.filter (fun y => deg y = U.card - 1)
  have hC0_eq : C0 = U.filter (fun y => (LU.filter (fun e => y ∈ e ∧ (e ∩ b).Nonempty)).card = 0 ∧ deg y = U.card - 1) := by
    ext y; simp only [C0, D0, Finset.mem_filter, and_assoc]
  let qCL := (3 * U.card - 5 + 3 * min (Db - 1) ((U.card - 2) / 2)) / 2 + 1
  by_cases hq : qCL ≤ n - 1
  · by_cases hA : ∃ BH ⊆ b, ∃ KH KL : ℕ, kgOk BH KH ∧
        (∀ x ∈ b \ BH, rG x ≤ KL) ∧ (∀ y ∈ U, cG (b \ BH) y ≤ KL) ∧
        (∀ x ∈ b \ BH, ∀ y ∈ U, nonhit x y → KL + deg x + deg y + cG BH y ≤ n - 1)
    · exact h1 n L hn24 hsize hlin hcov ⟨b, hb, Db, h2b, hu12, hDb6, hq, hdeg, ⟨xD, hxDb, hxDeq⟩, Or.inl hA⟩
    · by_cases hB : 3 ≤ Blow.card ∧ C0.card ≤ B0.card + B1.card ∧
          (∀ x ∈ B0, rG x ≤ Blow.card) ∧ (∀ x ∈ B1, rG x ≤ Blow.card - 1) ∧
          (∀ x ∈ Blow \ (B0 ∪ B1), rG x ≤ Blow.card - 2) ∧ ∃ KH : ℕ, kgOk Bhigh KH
      · rw [hC0_eq] at hB
        exact h1 n L hn24 hsize hlin hcov ⟨b, hb, Db, h2b, hu12, hDb6, hq, hdeg, ⟨xD, hxDb, hxDeq⟩, Or.inr hB⟩
      · exact h2 n L hn24 hsize hlin hcov hcore hnoNear
          ⟨b, hb, Db, h2b, hu12, hDb6, hD0, hq, hdeg, ⟨xD, hxDb, hxDeq⟩, hbq, hcap, hLU, hA, hB⟩
  · have hq_ge : n ≤ qCL := by omega
    exact h3 n L hn24 hsize hlin hcov hcore hnoNear
      ⟨b, hb, Db, h2b, hu12, hDb6, hD0, hq_ge, hdeg, ⟨xD, hxDb, hxDeq⟩, hcap, hLU⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1
