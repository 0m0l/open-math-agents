import OMAReductions.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1

namespace OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1_H4_R1

def H1 : Prop := ∀ (P : Type) [PartialOrder P] [Fintype P],
    (¬ ∀ x y : P, x ≤ y ∨ y ≤ x) →
    (¬ ∃ L : Set P, L.Nonempty ∧ (∃ y, y ∉ L) ∧
      ∀ x ∈ L, ∀ y ∉ L, x < y) →
    (∀ (e : P ≃o P) (x : P), e x = x) →
    (∃ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) ∧ s.card = 3 ∧
      ∀ t : Finset P, (t : Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card ≤ 3) →
    (∀ x : P, ({y : P | ¬ x ≤ y ∧ ¬ y ≤ x} : Set P).ncard ≤ 6) →
    (let veryGood (r : P → P → Prop) := ∃ x y : P, x ≠ y ∧ (∀ k, r k x ↔ r k y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b, r p.1 a → ¬ r p.2 a → r p.1 b → ¬ r p.2 b →
        r a b ∨ a = b ∨ r b a
     ¬ veryGood (· < ·) ∧ ¬ veryGood (· > ·)) →
    (let count (extra : List (P × P)) :=
      Nat.card {σ : P ≃ Fin (Fintype.card P) //
        (∀ a b : P, a < b → σ a < σ b) ∧ ∀ c ∈ extra, σ c.1 < σ c.2}
     ¬ (∃ x y u v : P, x ≠ y ∧ u ≠ v ∧
      ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
        count [p] + count [p, q] ≤ count [])) →
    (let M0 : Set P := {x : P | ∀ z : P, ¬ z < x}
     let M1 : Set P := {y : P | y ∉ M0 ∧ ∀ z : P, z ∉ M0 → ¬ z < y}
     M0.ncard = 2 ∧ M1.ncard = 3 ∧ (∃ y ∈ M1, ∀ x ∈ M0, x < y) ∧
     (∀ x ∈ M0, ({z : P | ¬ x ≤ z ∧ ¬ z ≤ x} : Set P).ncard ≤ 3)) →
    let ext : Finset (P ≃ Fin (Fintype.card P)) := by
      classical
      exact Finset.univ.filter (fun rank => StrictMono rank)
    ∃ x y : P, x ≠ y ∧
      let p := ((ext.filter (fun r => r x < r y)).card : ℚ) / ext.card
      1 / 3 ≤ p ∧ p ≤ 2 / 3

def H2 : Prop := ∀ (P : Type) [PartialOrder P] [Fintype P],
    (¬ ∀ x y : P, x ≤ y ∨ y ≤ x) →
    (¬ ∃ L : Set P, L.Nonempty ∧ (∃ y, y ∉ L) ∧
      ∀ x ∈ L, ∀ y ∉ L, x < y) →
    (∀ (e : P ≃o P) (x : P), e x = x) →
    (∃ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) ∧ s.card = 3 ∧
      ∀ t : Finset P, (t : Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card ≤ 3) →
    (∀ x : P, ({y : P | ¬ x ≤ y ∧ ¬ y ≤ x} : Set P).ncard ≤ 6) →
    (let veryGood (r : P → P → Prop) := ∃ x y : P, x ≠ y ∧ (∀ k, r k x ↔ r k y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b, r p.1 a → ¬ r p.2 a → r p.1 b → ¬ r p.2 b →
        r a b ∨ a = b ∨ r b a
     ¬ veryGood (· < ·) ∧ ¬ veryGood (· > ·)) →
    (let count (extra : List (P × P)) :=
      Nat.card {σ : P ≃ Fin (Fintype.card P) //
        (∀ a b : P, a < b → σ a < σ b) ∧ ∀ c ∈ extra, σ c.1 < σ c.2}
     ¬ (∃ x y u v : P, x ≠ y ∧ u ≠ v ∧
      ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
        count [p] + count [p, q] ≤ count [])) →
    (let M0 : Set P := {x : P | ∀ z : P, ¬ z < x}
     let M1 : Set P := {y : P | y ∉ M0 ∧ ∀ z : P, z ∉ M0 → ¬ z < y}
     M0.ncard = 2 ∧ M1.ncard = 3 ∧ (∃ y ∈ M1, ∀ x ∈ M0, x < y) ∧
     (∀ x ∈ M0, ({z : P | ¬ x ≤ z ∧ ¬ z ≤ x} : Set P).ncard ≤ 4) ∧
     (∃ x ∈ M0, 4 ≤ ({z : P | ¬ x ≤ z ∧ ¬ z ≤ x} : Set P).ncard)) →
    let ext : Finset (P ≃ Fin (Fintype.card P)) := by
      classical
      exact Finset.univ.filter (fun rank => StrictMono rank)
    ∃ x y : P, x ≠ y ∧
      let p := ((ext.filter (fun r => r x < r y)).card : ℚ) / ext.card
      1 / 3 ≤ p ∧ p ≤ 2 / 3

def H3 : Prop := ∀ (P : Type) [PartialOrder P] [Fintype P],
    (¬ ∀ x y : P, x ≤ y ∨ y ≤ x) →
    (¬ ∃ L : Set P, L.Nonempty ∧ (∃ y, y ∉ L) ∧
      ∀ x ∈ L, ∀ y ∉ L, x < y) →
    (∀ (e : P ≃o P) (x : P), e x = x) →
    (∃ s : Finset P, (s : Set P).Pairwise (fun a b => ¬ a ≤ b) ∧ s.card = 3 ∧
      ∀ t : Finset P, (t : Set P).Pairwise (fun a b => ¬ a ≤ b) → t.card ≤ 3) →
    (∀ x : P, ({y : P | ¬ x ≤ y ∧ ¬ y ≤ x} : Set P).ncard ≤ 6) →
    (let veryGood (r : P → P → Prop) := ∃ x y : P, x ≠ y ∧ (∀ k, r k x ↔ r k y) ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ a b, r p.1 a → ¬ r p.2 a → r p.1 b → ¬ r p.2 b →
        r a b ∨ a = b ∨ r b a
     ¬ veryGood (· < ·) ∧ ¬ veryGood (· > ·)) →
    (let count (extra : List (P × P)) :=
      Nat.card {σ : P ≃ Fin (Fintype.card P) //
        (∀ a b : P, a < b → σ a < σ b) ∧ ∀ c ∈ extra, σ c.1 < σ c.2}
     ¬ (∃ x y u v : P, x ≠ y ∧ u ≠ v ∧
      ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
        count [p] + count [p, q] ≤ count [])) →
    (let M0 : Set P := {x : P | ∀ z : P, ¬ z < x}
     let M1 : Set P := {y : P | y ∉ M0 ∧ ∀ z : P, z ∉ M0 → ¬ z < y}
     M0.ncard = 2 ∧ M1.ncard = 3 ∧ (∃ y ∈ M1, ∀ x ∈ M0, x < y) ∧
     (∃ x ∈ M0, 5 ≤ ({z : P | ¬ x ≤ z ∧ ¬ z ≤ x} : Set P).ncard)) →
    let ext : Finset (P ≃ Fin (Fintype.card P)) := by
      classical
      exact Finset.univ.filter (fun rank => StrictMono rank)
    ∃ x y : P, x ≠ y ∧
      let p := ((ext.filter (fun r => r x < r y)).card : ℚ) / ext.card
      1 / 3 ≤ p ∧ p ≤ 2 / 3

theorem main : H1 → H2 → H3 → OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 P _ _ nonchain indecomp rigid width3 thin noVG noGold hM
  obtain ⟨hM0, hM1, hcov⟩ := hM
  let M0 : Set P := {x : P | ∀ z : P, ¬ z < x}
  by_cases h5 : ∃ x ∈ M0, 5 ≤ ({z : P | ¬ x ≤ z ∧ ¬ z ≤ x} : Set P).ncard
  · exact h3 P nonchain indecomp rigid width3 thin noVG noGold ⟨hM0, hM1, hcov, h5⟩
  · have hle4 : ∀ x ∈ M0, ({z : P | ¬ x ≤ z ∧ ¬ z ≤ x} : Set P).ncard ≤ 4 := by
      intro x hx
      by_contra! hgt4
      exact h5 ⟨x, hx, by omega⟩
    by_cases h4 : ∃ x ∈ M0, 4 ≤ ({z : P | ¬ x ≤ z ∧ ¬ z ≤ x} : Set P).ncard
    · exact h2 P nonchain indecomp rigid width3 thin noVG noGold ⟨hM0, hM1, hcov, hle4, h4⟩
    · have hle3 : ∀ x ∈ M0, ({z : P | ¬ x ≤ z ∧ ¬ z ≤ x} : Set P).ncard ≤ 3 := by
        intro x hx
        by_contra! hgt3
        exact h4 ⟨x, hx, by omega⟩
      exact h1 P nonchain indecomp rigid width3 thin noVG noGold ⟨hM0, hM1, hcov, hle3⟩

end OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1_H1_R1_H4_R1
