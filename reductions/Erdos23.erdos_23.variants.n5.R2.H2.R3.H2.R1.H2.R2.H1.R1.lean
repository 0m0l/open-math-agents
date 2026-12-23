import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2

-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R2.H1.R1 of step Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R2.H1
-- Credit: @danwahl

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1

open Finset
open scoped Classical BigOperators

private lemma mem_X_of_mem_t {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ) {i j : Fin 22} (h : j ∈ t i) : j ∈ (P ∪ Q)ᶜ :=
  htX i h

private lemma coloring_avg (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hdisj : Disjoint P Q) (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    (htsym : ∀ i ∈ (P ∪ Q)ᶜ, ∀ j ∈ (P ∪ Q)ᶜ, j ∈ t i ↔ i ∈ t j)
    (f : Fin 22 → Bool)
    (hbound : (∑ i ∈ (P ∪ Q)ᶜ, ∑ j ∈ (P ∪ Q)ᶜ, if j ∈ t i ∧ f i = f j then (1 : ℕ) else 0) +
      (∑ i ∈ P, (t i).card) + (∑ j ∈ Q, (t j).card) ≤ 33) :
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34 := by
  intro A
  let X := (P ∪ Q)ᶜ
  let c0 (i : Fin 22) : Bool := if i ∈ P then false else if i ∈ Q then true else f i
  let c1 (i : Fin 22) : Bool := if i ∈ P then false else if i ∈ Q then true else !(f i)
  let S0 := ∑ i : Fin 22, ∑ j : Fin 22, if A i j ∧ c0 i = c0 j then (1 : ℕ) else 0
  let S1 := ∑ i : Fin 22, ∑ j : Fin 22, if A i j ∧ c1 i = c1 j then (1 : ℕ) else 0
  have hsum : S0 + S1 =
      2 * (∑ i ∈ X, ∑ j ∈ X, if j ∈ t i ∧ f i = f j then (1 : ℕ) else 0) +
      2 * (∑ i ∈ P, (t i).card) + 2 * (∑ j ∈ Q, (t j).card) := by
    have hpair : ∀ i j : Fin 22,
        (if A i j ∧ c0 i = c0 j then (1 : ℕ) else 0) +
        (if A i j ∧ c1 i = c1 j then (1 : ℕ) else 0) =
        (if i ∈ X ∧ j ∈ X ∧ j ∈ t i ∧ f i = f j then 2 else 0) +
        (if i ∈ P ∧ j ∈ t i then 1 else 0) +
        (if j ∈ P ∧ i ∈ t j then 1 else 0) +
        (if i ∈ Q ∧ j ∈ t i then 1 else 0) +
        (if j ∈ Q ∧ i ∈ t j then 1 else 0) := by
      intro i j
      by_cases hiP : i ∈ P <;> by_cases hiQ : i ∈ Q
      · exact (Finset.disjoint_left.mp hdisj hiP hiQ).elim
      · by_cases hjP : j ∈ P <;> by_cases hjQ : j ∈ Q
        · exact (Finset.disjoint_left.mp hdisj hjP hjQ).elim
        · have hiX : i ∉ X := by simp [X, hiP]
          have hjX : j ∉ X := by simp [X, hjP]
          have h1 : i ∉ t j := fun h => hiX (htX j h)
          have h2 : j ∉ t i := fun h => hjX (htX i h)
          simp [A, hiP, hiQ, hjP, hjQ, hiX, hjX, h1, h2]
        · have hiX : i ∉ X := by simp [X, hiP]
          have hjX : j ∉ X := by simp [X, hjQ]
          have h1 : i ∉ t j := fun h => hiX (htX j h)
          have h2 : j ∉ t i := fun h => hjX (htX i h)
          simp [A, c0, c1, hiP, hiQ, hjP, hjQ, hiX, hjX, h1, h2]
        · have hiX : i ∉ X := by simp [X, hiP]
          have hjX : j ∈ X := by simp [X, hjP, hjQ]
          have h1 : i ∉ t j := fun h => hiX (htX j h)
          cases hfj : f j <;> by_cases hjt : j ∈ t i <;>
            simp [A, c0, c1, hiP, hiQ, hjP, hjQ, hiX, hjX, h1, hjt, hfj]
      · by_cases hjP : j ∈ P <;> by_cases hjQ : j ∈ Q
        · exact (Finset.disjoint_left.mp hdisj hjP hjQ).elim
        · have hiX : i ∉ X := by simp [X, hiQ]
          have hjX : j ∉ X := by simp [X, hjP]
          have h1 : i ∉ t j := fun h => hiX (htX j h)
          have h2 : j ∉ t i := fun h => hjX (htX i h)
          simp [A, c0, c1, hiP, hiQ, hjP, hjQ, hiX, hjX, h1, h2]
        · have hiX : i ∉ X := by simp [X, hiQ]
          have hjX : j ∉ X := by simp [X, hjQ]
          have h1 : i ∉ t j := fun h => hiX (htX j h)
          have h2 : j ∉ t i := fun h => hjX (htX i h)
          simp [A, hiP, hiQ, hjP, hjQ, hiX, hjX, h1, h2]
        · have hiX : i ∉ X := by simp [X, hiQ]
          have hjX : j ∈ X := by simp [X, hjP, hjQ]
          have h1 : i ∉ t j := fun h => hiX (htX j h)
          cases hfj : f j <;> by_cases hjt : j ∈ t i <;>
            simp [A, c0, c1, hiP, hiQ, hjP, hjQ, hiX, hjX, h1, hjt, hfj]
      · have hiX : i ∈ X := by simp [X, hiP, hiQ]
        by_cases hjP : j ∈ P <;> by_cases hjQ : j ∈ Q
        · exact (Finset.disjoint_left.mp hdisj hjP hjQ).elim
        · have hjX : j ∉ X := by simp [X, hjP]
          have h2 : j ∉ t i := fun h => hjX (htX i h)
          cases hfi : f i <;> by_cases hit : i ∈ t j <;>
            simp [A, c0, c1, hiP, hiQ, hjP, hjQ, hiX, hjX, h2, hit, hfi]
        · have hjX : j ∉ X := by simp [X, hjQ]
          have h2 : j ∉ t i := fun h => hjX (htX i h)
          cases hfi : f i <;> by_cases hit : i ∈ t j <;>
            simp [A, c0, c1, hiP, hiQ, hjP, hjQ, hiX, hjX, h2, hit, hfi]
        · have hjX : j ∈ X := by simp [X, hjP, hjQ]
          have hsym' : i ∈ t j ↔ j ∈ t i := (htsym i hiX j hjX).symm
          cases hfi : f i <;> cases hfj : f j <;> by_cases hjt : j ∈ t i <;>
            simp [A, c0, c1, hiP, hiQ, hjP, hjQ, hiX, hjX, hsym', hjt, hfi, hfj]
    have hadd : S0 + S1 =
        (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ X ∧ j ∈ X ∧ j ∈ t i ∧ f i = f j then (2 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ t i then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ P ∧ i ∈ t j then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ Q ∧ j ∈ t i then (1 : ℕ) else 0) +
        (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ Q ∧ i ∈ t j then (1 : ℕ) else 0) := by
      simp only [S0, S1, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => hpair i j
    have hXX : (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ X ∧ j ∈ X ∧ j ∈ t i ∧ f i = f j then (2 : ℕ) else 0) =
        2 * (∑ i ∈ X, ∑ j ∈ X, if j ∈ t i ∧ f i = f j then (1 : ℕ) else 0) := by
      rw [mul_sum]
      calc
        _ = ∑ i ∈ X, ∑ j ∈ X, if j ∈ t i ∧ f i = f j then (2 : ℕ) else 0 := by
          have h1 : ∀ i : Fin 22, (∑ j : Fin 22, if i ∈ X ∧ j ∈ X ∧ j ∈ t i ∧ f i = f j then (2 : ℕ) else 0) =
              if i ∈ X then (∑ j ∈ X, if j ∈ t i ∧ f i = f j then (2 : ℕ) else 0) else 0 := by
            intro i
            by_cases hi : i ∈ X
            · simp only [hi, true_and, ite_true]
              have h2 : ∀ j : Fin 22, (if j ∈ X ∧ j ∈ t i ∧ f i = f j then (2 : ℕ) else 0) =
                  if j ∈ X then (if j ∈ t i ∧ f i = f j then (2 : ℕ) else 0) else 0 := by
                intro j; by_cases hj : j ∈ X <;> simp [hj]
              simp_rw [h2, ← sum_filter, filter_mem_eq_inter, univ_inter]
            · simp [hi]
          simp_rw [h1, ← sum_filter, filter_mem_eq_inter, univ_inter]
        _ = ∑ i ∈ X, 2 * ∑ j ∈ X, if j ∈ t i ∧ f i = f j then (1 : ℕ) else 0 := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => by split_ifs <;> rfl
    have hP1 : (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ t i then (1 : ℕ) else 0) =
        ∑ i ∈ P, (t i).card := by
      calc
        _ = ∑ i ∈ P, ∑ j : Fin 22, if j ∈ t i then (1 : ℕ) else 0 := by
          have : ∀ i : Fin 22, (∑ j : Fin 22, if i ∈ P ∧ j ∈ t i then (1 : ℕ) else 0) =
              if i ∈ P then (∑ j : Fin 22, if j ∈ t i then 1 else 0) else 0 := by
            intro i; by_cases hi : i ∈ P <;> simp [hi]
          simp_rw [this, ← sum_filter, filter_mem_eq_inter, univ_inter]
        _ = ∑ i ∈ P, (t i).card := by
          refine sum_congr rfl fun i _ => by simp [card_filter]
    have hP2 : (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ P ∧ i ∈ t j then (1 : ℕ) else 0) =
        ∑ j ∈ P, (t j).card := by
      rw [sum_comm]; exact hP1
    have hQ1 : (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ Q ∧ j ∈ t i then (1 : ℕ) else 0) =
        ∑ i ∈ Q, (t i).card := by
      calc
        _ = ∑ i ∈ Q, ∑ j : Fin 22, if j ∈ t i then (1 : ℕ) else 0 := by
          have : ∀ i : Fin 22, (∑ j : Fin 22, if i ∈ Q ∧ j ∈ t i then (1 : ℕ) else 0) =
              if i ∈ Q then (∑ j : Fin 22, if j ∈ t i then 1 else 0) else 0 := by
            intro i; by_cases hi : i ∈ Q <;> simp [hi]
          simp_rw [this, ← sum_filter, filter_mem_eq_inter, univ_inter]
        _ = ∑ i ∈ Q, (t i).card := by
          refine sum_congr rfl fun i _ => by simp [card_filter]
    have hQ2 : (∑ i : Fin 22, ∑ j : Fin 22, if j ∈ Q ∧ i ∈ t j then (1 : ℕ) else 0) =
        ∑ j ∈ Q, (t j).card := by
      rw [sum_comm]; exact hQ1
    rw [hadd, hXX, hP1, hP2, hQ1, hQ2]
    omega
  by_cases h0 : S0 < 34
  · exact ⟨c0, h0⟩
  · exact ⟨c1, by dsimp only [X] at hsum; omega⟩

private lemma indep_t {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    (htri : ∀ i j,
      (i ∈ t j ∨ j ∈ t i ∨ ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))) →
      Disjoint (univ.filter (fun k => i ∈ t k ∨ k ∈ t i ∨ ((i ∈ P ∧ k ∈ Q ∨ i ∈ Q ∧ k ∈ P) ∧ Disjoint (t i) (t k))))
               (univ.filter (fun k => j ∈ t k ∨ k ∈ t j ∨ ((j ∈ P ∧ k ∈ Q ∨ j ∈ Q ∧ k ∈ P) ∧ Disjoint (t j) (t k)))))
    (i : Fin 22) {x y : Fin 22} (hx : x ∈ t i) (hy : y ∈ t i) : y ∉ t x := by
  intro hxy
  have hd := htri x y (Or.inr (Or.inl hxy))
  have hi1 : i ∈ univ.filter (fun k => x ∈ t k ∨ k ∈ t x ∨ ((x ∈ P ∧ k ∈ Q ∨ x ∈ Q ∧ k ∈ P) ∧ Disjoint (t x) (t k))) := by
    simp [hx]
  have hi2 : i ∈ univ.filter (fun k => y ∈ t k ∨ k ∈ t y ∨ ((y ∈ P ∧ k ∈ Q ∨ y ∈ Q ∧ k ∈ P) ∧ Disjoint (t y) (t k))) := by
    simp [hy]
  exact Finset.disjoint_left.mp hd hi1 hi2

private lemma deg_bound_P {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (hdisj : Disjoint P Q) (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    (hdeg : ∀ i, 7 ≤ (univ.filter (fun j => i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j)))).card)
    {i : Fin 22} (hi : i ∈ P) :
    7 ≤ (t i).card + (Q.filter (fun j => (t j).card ≤ (P ∪ Q)ᶜ.card - (t i).card)).card := by
  have hsub : univ.filter (fun j => i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))) ⊆
      t i ∪ Q.filter (fun j => (t j).card ≤ (P ∪ Q)ᶜ.card - (t i).card) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    have hiX : i ∉ (P ∪ Q)ᶜ := by simp [hi]
    have hiQ : i ∉ Q := Finset.disjoint_left.mp hdisj hi
    have h1 : i ∉ t j := fun h => hiX (htX j h)
    rcases hj with h | h | ⟨⟨_, hjQ⟩ | ⟨h', _⟩, hdj⟩
    · exact (h1 h).elim
    · exact mem_union_left _ h
    · refine mem_union_right _ (mem_filter.mpr ⟨hjQ, ?_⟩)
      have hu : (t i ∪ t j).card ≤ (P ∪ Q)ᶜ.card := card_le_card (union_subset (htX i) (htX j))
      rw [card_union_of_disjoint hdj] at hu
      omega
    · exact (hiQ h').elim
  have hle := card_le_card hsub
  have hu := card_union_le (t i) (Q.filter (fun j => (t j).card ≤ (P ∪ Q)ᶜ.card - (t i).card))
  have hd := hdeg i
  omega

private lemma deg_bound_Q {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (hdisj : Disjoint P Q) (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    (hdeg : ∀ i, 7 ≤ (univ.filter (fun j => i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j)))).card)
    {j : Fin 22} (hj : j ∈ Q) :
    7 ≤ (t j).card + (P.filter (fun i => (t i).card ≤ (P ∪ Q)ᶜ.card - (t j).card)).card := by
  have hsub : univ.filter (fun i => j ∈ t i ∨ i ∈ t j ∨
      ((j ∈ P ∧ i ∈ Q ∨ j ∈ Q ∧ i ∈ P) ∧ Disjoint (t j) (t i))) ⊆
      t j ∪ P.filter (fun i => (t i).card ≤ (P ∪ Q)ᶜ.card - (t j).card) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    have hjX : j ∉ (P ∪ Q)ᶜ := by simp [hj]
    have hjP : j ∉ P := Finset.disjoint_right.mp hdisj hj
    have h1 : j ∉ t i := fun h => hjX (htX i h)
    rcases hi with h | h | ⟨⟨h', _⟩ | ⟨_, hiP⟩, hdj⟩
    · exact (h1 h).elim
    · exact mem_union_left _ h
    · exact (hjP h').elim
    · refine mem_union_right _ (mem_filter.mpr ⟨hiP, ?_⟩)
      have hu : (t j ∪ t i).card ≤ (P ∪ Q)ᶜ.card := card_le_card (union_subset (htX j) (htX i))
      rw [card_union_of_disjoint hdj] at hu
      omega
  have hle := card_le_card hsub
  have hu := card_union_le (t j) (P.filter (fun i => (t i).card ≤ (P ∪ Q)ᶜ.card - (t j).card))
  have hd := hdeg j
  omega

private lemma sum_card_le_33_of_X_le_3 {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (hdisj : Disjoint P Q) (hP : 8 ≤ P.card) (hQ : 8 ≤ Q.card) (hX : (P ∪ Q)ᶜ.card ≤ 3)
    (htX : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    (hp0 : ∃ i ∈ P, t i = ∅) (hq0 : ∃ i ∈ Q, t i = ∅)
    (hdeg : ∀ i, 7 ≤ (univ.filter (fun j => i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j)))).card) :
    (∑ i ∈ P, (t i).card) + (∑ j ∈ Q, (t j).card) ≤ 33 := by
  have hPQ : P.card + Q.card + (P ∪ Q)ᶜ.card = 22 := by
    have h1 : (P ∪ Q).card + (P ∪ Q)ᶜ.card = 22 := by
      simpa [Fintype.card_fin] using card_add_card_compl (P ∪ Q)
    rw [card_union_of_disjoint hdisj] at h1
    exact h1
  have hleX : ∀ i, (t i).card ≤ (P ∪ Q)ᶜ.card := fun i => card_le_card (htX i)
  have hbound_side : ∀ (S : Finset (Fin 22)) (a b c : ℕ),
      (∀ i ∈ S, (t i).card ≤ a) →
      b ≤ (S.filter (fun i => (t i).card ≤ c)).card →
      c ≤ a →
      ∑ i ∈ S, (t i).card ≤ a * S.card - (a - c) * b := by
    intro S a b c ha hb hca
    let S1 := S.filter (fun i => (t i).card ≤ c)
    let S2 := S.filter (fun i => ¬ (t i).card ≤ c)
    have hsplit : ∑ i ∈ S, (t i).card = (∑ i ∈ S1, (t i).card) + (∑ i ∈ S2, (t i).card) :=
      (sum_filter_add_sum_filter_not S (fun i => (t i).card ≤ c) (fun i => (t i).card)).symm
    have hc1 : S1.card + S2.card = S.card :=
      card_filter_add_card_filter_not (s := S) (p := fun i => (t i).card ≤ c)
    have hs1 : ∑ i ∈ S1, (t i).card ≤ c * S1.card := by
      calc ∑ i ∈ S1, (t i).card ≤ ∑ _i ∈ S1, c := sum_le_sum fun i hi => (mem_filter.mp hi).2
        _ = c * S1.card := by simp [mul_comm]
    have hs2 : ∑ i ∈ S2, (t i).card ≤ a * S2.card := by
      calc ∑ i ∈ S2, (t i).card ≤ ∑ _i ∈ S2, a := sum_le_sum fun i hi => ha i (mem_filter.mp hi).1
        _ = a * S2.card := by simp [mul_comm]
    have h1 : c * S1.card + a * S2.card + (a - c) * S1.card = a * S.card := by
      have : (c + (a - c)) * S1.card + a * S2.card = a * (S1.card + S2.card) := by
        rw [Nat.add_sub_cancel' hca, mul_add]
      rw [hc1] at this
      linarith
    have h2 : (a - c) * b ≤ (a - c) * S1.card := Nat.mul_le_mul_left (a - c) hb
    omega
  have hp0_card : 1 ≤ (P.filter (fun i => (t i).card ≤ 0)).card := by
    obtain ⟨p0, hp0P, hp0e⟩ := hp0
    exact card_pos.mpr ⟨p0, mem_filter.mpr ⟨hp0P, by simp [hp0e]⟩⟩
  have hq0_card : 1 ≤ (Q.filter (fun j => (t j).card ≤ 0)).card := by
    obtain ⟨q0, hq0Q, hq0e⟩ := hq0
    exact card_pos.mpr ⟨q0, mem_filter.mpr ⟨hq0Q, by simp [hq0e]⟩⟩
  by_cases hX1 : (P ∪ Q)ᶜ.card ≤ 1
  · have h1 := hbound_side P 1 1 0 (fun i _ => le_trans (hleX i) hX1) hp0_card (by omega)
    have h2 := hbound_side Q 1 1 0 (fun j _ => le_trans (hleX j) hX1) hq0_card (by omega)
    omega
  · by_cases hX2 : (P ∪ Q)ᶜ.card = 2
    · by_cases hp2 : ∃ i ∈ P, (t i).card = 2
      · obtain ⟨i, hiP, hi2⟩ := hp2
        have hd := deg_bound_P hdisj htX hdeg hiP
        rw [hX2, hi2] at hd; simp only [Nat.sub_self] at hd
        have hq05 : 5 ≤ (Q.filter (fun j => (t j).card ≤ 0)).card := by omega
        have h1 := hbound_side P 2 1 0 (fun x _ => by have := hleX x; omega) hp0_card (by omega)
        have h2 := hbound_side Q 2 5 0 (fun x _ => by have := hleX x; omega) hq05 (by omega)
        omega
      · push Not at hp2
        by_cases hq2 : ∃ j ∈ Q, (t j).card = 2
        · obtain ⟨j, hjQ, hj2⟩ := hq2
          have hd := deg_bound_Q hdisj htX hdeg hjQ
          rw [hX2, hj2] at hd; simp only [Nat.sub_self] at hd
          have hp05 : 5 ≤ (P.filter (fun i => (t i).card ≤ 0)).card := by omega
          have h1 := hbound_side P 1 5 0 (fun x hx => by have := hleX x; have := hp2 x hx; omega) hp05 (by omega)
          have h2 := hbound_side Q 2 1 0 (fun x _ => by have := hleX x; omega) hq0_card (by omega)
          omega
        · push Not at hq2
          have h1 := hbound_side P 1 1 0 (fun x hx => by have := hleX x; have := hp2 x hx; omega) hp0_card (by omega)
          have h2 := hbound_side Q 1 1 0 (fun x hx => by have := hleX x; have := hq2 x hx; omega) hq0_card (by omega)
          omega
    · have hX3 : (P ∪ Q)ᶜ.card = 3 := by omega
      by_cases hp3 : ∃ i ∈ P, (t i).card = 3
      · obtain ⟨i, hiP, hi3⟩ := hp3
        have hd := deg_bound_P hdisj htX hdeg hiP
        rw [hX3, hi3] at hd; simp only [Nat.sub_self] at hd
        have hq04 : 4 ≤ (Q.filter (fun j => (t j).card ≤ 0)).card := by omega
        by_cases hq3 : ∃ j ∈ Q, (t j).card = 3
        · obtain ⟨j, hjQ, hj3⟩ := hq3
          have hdq := deg_bound_Q hdisj htX hdeg hjQ
          rw [hX3, hj3] at hdq; simp only [Nat.sub_self] at hdq
          have hp04 : 4 ≤ (P.filter (fun i => (t i).card ≤ 0)).card := by omega
          have h1 := hbound_side P 3 4 0 (fun x _ => by have := hleX x; omega) hp04 (by omega)
          have h2 := hbound_side Q 3 4 0 (fun x _ => by have := hleX x; omega) hq04 (by omega)
          omega
        · push Not at hq3
          by_cases hq2 : ∃ j ∈ Q, (t j).card = 2
          · obtain ⟨j, hjQ, hj2⟩ := hq2
            have hdq := deg_bound_Q hdisj htX hdeg hjQ
            rw [hX3, hj2] at hdq; simp only [show 3 - 2 = 1 from rfl] at hdq
            have hp15 : 5 ≤ (P.filter (fun i => (t i).card ≤ 1)).card := by omega
            have h1 := hbound_side P 3 5 1 (fun x _ => by have := hleX x; omega) hp15 (by omega)
            have h2 := hbound_side Q 2 4 0 (fun x hx => by have := hleX x; have := hq3 x hx; omega) hq04 (by omega)
            omega
          · push Not at hq2
            by_cases hq1 : ∃ j ∈ Q, (t j).card = 1
            · obtain ⟨j, hjQ, hj1⟩ := hq1
              have hdq := deg_bound_Q hdisj htX hdeg hjQ
              rw [hX3, hj1] at hdq; simp only [show 3 - 1 = 2 from rfl] at hdq
              have hp26 : 6 ≤ (P.filter (fun i => (t i).card ≤ 2)).card := by omega
              have h1 := hbound_side P 3 6 2 (fun x _ => by have := hleX x; omega) hp26 (by omega)
              have h2 := hbound_side Q 1 4 0 (fun x hx => by have := hleX x; have := hq3 x hx; have := hq2 x hx; omega) hq04 (by omega)
              omega
            · push Not at hq1
              have hq_zero : ∑ j ∈ Q, (t j).card = 0 :=
                sum_eq_zero fun x hx => by have := hleX x; have := hq3 x hx; have := hq2 x hx; have := hq1 x hx; omega
              have h1 := hbound_side P 3 1 0 (fun x _ => by have := hleX x; omega) hp0_card (by omega)
              omega
      · push Not at hp3
        by_cases hq3 : ∃ j ∈ Q, (t j).card = 3
        · obtain ⟨j, hjQ, hj3⟩ := hq3
          have hdq := deg_bound_Q hdisj htX hdeg hjQ
          rw [hX3, hj3] at hdq; simp only [Nat.sub_self] at hdq
          have hp04 : 4 ≤ (P.filter (fun i => (t i).card ≤ 0)).card := by omega
          by_cases hp2 : ∃ i ∈ P, (t i).card = 2
          · obtain ⟨i, hiP, hi2⟩ := hp2
            have hdp := deg_bound_P hdisj htX hdeg hiP
            rw [hX3, hi2] at hdp; simp only [show 3 - 2 = 1 from rfl] at hdp
            have hq15 : 5 ≤ (Q.filter (fun j => (t j).card ≤ 1)).card := by omega
            have h1 := hbound_side P 2 4 0 (fun x hx => by have := hleX x; have := hp3 x hx; omega) hp04 (by omega)
            have h2 := hbound_side Q 3 5 1 (fun x _ => by have := hleX x; omega) hq15 (by omega)
            omega
          · push Not at hp2
            by_cases hp1 : ∃ i ∈ P, (t i).card = 1
            · obtain ⟨i, hiP, hi1⟩ := hp1
              have hdp := deg_bound_P hdisj htX hdeg hiP
              rw [hX3, hi1] at hdp; simp only [show 3 - 1 = 2 from rfl] at hdp
              have hq26 : 6 ≤ (Q.filter (fun j => (t j).card ≤ 2)).card := by omega
              have h1 := hbound_side P 1 4 0 (fun x hx => by have := hleX x; have := hp3 x hx; have := hp2 x hx; omega) hp04 (by omega)
              have h2 := hbound_side Q 3 6 2 (fun x _ => by have := hleX x; omega) hq26 (by omega)
              omega
            · push Not at hp1
              have hp_zero : ∑ i ∈ P, (t i).card = 0 :=
                sum_eq_zero fun x hx => by have := hleX x; have := hp3 x hx; have := hp2 x hx; have := hp1 x hx; omega
              have h2 := hbound_side Q 3 1 0 (fun x _ => by have := hleX x; omega) hq0_card (by omega)
              omega
        · push Not at hq3
          by_cases hp2 : ∃ i ∈ P, (t i).card = 2
          · obtain ⟨i, hiP, hi2⟩ := hp2
            have hdp := deg_bound_P hdisj htX hdeg hiP
            rw [hX3, hi2] at hdp; simp only [show 3 - 2 = 1 from rfl] at hdp
            have hq15 : 5 ≤ (Q.filter (fun j => (t j).card ≤ 1)).card := by omega
            have h1 := hbound_side P 2 1 0 (fun x hx => by have := hleX x; have := hp3 x hx; omega) hp0_card (by omega)
            have h2 := hbound_side Q 2 5 1 (fun x hx => by have := hleX x; have := hq3 x hx; omega) hq15 (by omega)
            omega
          · push Not at hp2
            have h1 := hbound_side P 1 1 0 (fun x hx => by have := hleX x; have := hp3 x hx; have := hp2 x hx; omega) hp0_card (by omega)
            have h2 := hbound_side Q 2 1 0 (fun x hx => by have := hleX x; have := hq3 x hx; omega) hq0_card (by omega)
            omega

set_option maxHeartbeats 800000 in
private lemma tri_free_le_5_structure (X : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hX : X.card ≤ 5) (htX : ∀ x ∈ X, t x ⊆ X) (htirrefl : ∀ x ∈ X, x ∉ t x)
    (htsym : ∀ x ∈ X, ∀ y ∈ X, y ∈ t x ↔ x ∈ t y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, y ∈ t x → z ∈ t x → z ∉ t y) :
    (∃ f : Fin 22 → Bool, ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → f x ≠ f y) ∨
    (X.card = 5 ∧
      (∀ S : Finset (Fin 22), S ⊆ X → (∀ u ∈ S, ∀ v ∈ S, v ∉ t u) → S.card ≤ 2) ∧
      ∃ f : Fin 22 → Bool,
        (∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ f x = f y then (1 : ℕ) else 0) ≤ 2) := by
  by_cases hdeg1 : ∀ x ∈ X, (t x).card ≤ 1
  · left
    refine ⟨fun x => decide (∃ y ∈ t x, x < y), fun x hx y hy hyx => ?_⟩
    have hxy : x ∈ t y := (htsym x hx y hy).mp hyx
    have hne : x ≠ y := fun h => htirrefl x hx (h ▸ hyx)
    have htx_eq : t x = {y} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hyx, fun z hz => ?_⟩
      by_contra hzy
      have := hdeg1 x hx
      have h2 : ({y, z} : Finset (Fin 22)).card ≤ (t x).card :=
        card_le_card (insert_subset hyx (singleton_subset_iff.mpr hz))
      rw [card_pair (Ne.symm hzy)] at h2
      omega
    have hty_eq : t y = {x} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hxy, fun z hz => ?_⟩
      by_contra hzx
      have := hdeg1 y hy
      have h2 : ({x, z} : Finset (Fin 22)).card ≤ (t y).card :=
        card_le_card (insert_subset hxy (singleton_subset_iff.mpr hz))
      rw [card_pair (Ne.symm hzx)] at h2
      omega
    simp only [htx_eq, hty_eq, mem_singleton, exists_eq_left]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  · push_neg at hdeg1
    by_cases hdeg3 : ∃ x ∈ X, X.card ≤ (t x).card + 2
    · left
      obtain ⟨x, hxX, hxdeg⟩ := hdeg3
      refine ⟨fun u => decide (u ∈ t x), fun u hu v hv hvu => ?_⟩
      by_cases hu' : u ∈ t x <;> by_cases hv' : v ∈ t x
      · exact (htri x hxX u hu v hv hu' hv' hvu).elim
      · simp [hu', hv']
      · simp [hu', hv']
      · exfalso
        have hne_uv : u ≠ v := fun h => htirrefl u hu (h ▸ hvu)
        have hne_ux : u ≠ x := fun h => hv' (h ▸ hvu)
        have hne_vx : v ≠ x := fun h => hu' ((htsym u hu v hv).mp hvu |> fun h' => h ▸ h')
        have hsub : insert x (insert u {v}) ⊆ X \ t x := by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact mem_sdiff.mpr ⟨hxX, htirrefl _ hxX⟩
          · exact mem_sdiff.mpr ⟨hu, hu'⟩
          · exact mem_sdiff.mpr ⟨hv, hv'⟩
        have hc3 : (insert x (insert u {v}) : Finset (Fin 22)).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hne_uv]
          · simp [hne_ux.symm, hne_vx.symm]
        have hle := card_le_card hsub
        rw [hc3, card_sdiff_of_subset (htX x hxX)] at hle
        omega
    · push Not at hdeg3
      obtain ⟨x, hxX, hx2⟩ := hdeg1
      have hx_le : (t x).card < X.card - 2 := by have := hdeg3 x hxX; omega
      have hX5 : X.card = 5 := by omega
      have htx2 : (t x).card = 2 := by omega
      obtain ⟨y1, y2, hy12, htx_eq⟩ := card_eq_two.mp htx2
      have hy1X : y1 ∈ X := htX x hxX (by simp [htx_eq])
      have hy2X : y2 ∈ X := htX x hxX (by simp [htx_eq])
      have hrem_card : (X \ insert x (t x)).card = 2 := by
        have hsub : insert x (t x) ⊆ X := insert_subset hxX (htX x hxX)
        rw [card_sdiff_of_subset hsub, card_insert_of_notMem (htirrefl x hxX), htx2, hX5]
      obtain ⟨z1, z2, hz12, hrem_eq⟩ := card_eq_two.mp hrem_card
      have hz1_mem : z1 ∈ X \ insert x (t x) := by simp [hrem_eq]
      have hz2_mem : z2 ∈ X \ insert x (t x) := by simp [hrem_eq]
      have hz1X : z1 ∈ X := (mem_sdiff.mp hz1_mem).1
      have hz2X : z2 ∈ X := (mem_sdiff.mp hz2_mem).1
      have hX_mem : ∀ w ∈ X, w = x ∨ w = y1 ∨ w = y2 ∨ w = z1 ∨ w = z2 := by
        intro w hw
        by_cases h1 : w ∈ insert x (t x)
        · simp only [mem_insert, htx_eq, mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl <;> tauto
        · have : w ∈ X \ insert x (t x) := mem_sdiff.mpr ⟨hw, h1⟩
          rw [hrem_eq] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl <;> tauto
      have hxy1 : y1 ∈ t x := by simp [htx_eq]
      have hxy2 : y2 ∈ t x := by simp [htx_eq]
      have hy1y2 : y2 ∉ t y1 := htri x hxX y1 hy1X y2 hy2X hxy1 hxy2
      have hy2y1 : y1 ∉ t y2 := fun h => hy1y2 ((htsym y2 hy2X y1 hy1X).mp h)
      have hxz1 : z1 ∉ t x := fun h => (mem_sdiff.mp hz1_mem).2 (mem_insert_of_mem h)
      have hxz2 : z2 ∉ t x := fun h => (mem_sdiff.mp hz2_mem).2 (mem_insert_of_mem h)
      have hz1x : x ∉ t z1 := fun h => hxz1 ((htsym z1 hz1X x hxX).mp h)
      have hz2x : x ∉ t z2 := fun h => hxz2 ((htsym z2 hz2X x hxX).mp h)
      have hxne_y1 : x ≠ y1 := fun h => htirrefl x hxX (h ▸ hxy1)
      have hxne_y2 : x ≠ y2 := fun h => htirrefl x hxX (h ▸ hxy2)
      have hxne_z1 : x ≠ z1 := fun h => (mem_sdiff.mp hz1_mem).2 (h ▸ mem_insert_self ..)
      have hxne_z2 : x ≠ z2 := fun h => (mem_sdiff.mp hz2_mem).2 (h ▸ mem_insert_self ..)
      have hy1ne_z1 : y1 ≠ z1 := fun h => hxz1 (h ▸ hxy1)
      have hy1ne_z2 : y1 ≠ z2 := fun h => hxz2 (h ▸ hxy1)
      have hy2ne_z1 : y2 ≠ z1 := fun h => hxz1 (h ▸ hxy2)
      have hy2ne_z2 : y2 ≠ z2 := fun h => hxz2 (h ▸ hxy2)
      by_cases hz1z2 : z2 ∉ t z1
      · left
        have hz2z1 : z1 ∉ t z2 := fun h => hz1z2 ((htsym z2 hz2X z1 hz1X).mp h)
        refine ⟨fun u => decide (u = y1 ∨ u = y2), fun u hu v hv hvu hcol => ?_⟩
        simp only [decide_eq_decide] at hcol
        by_cases huY : u = y1 ∨ u = y2
        · have hvY : v = y1 ∨ v = y2 := hcol.mp huY
          rcases huY with rfl | rfl <;> rcases hvY with rfl | rfl
          · exact htirrefl _ hu hvu
          · exact hy1y2 hvu
          · exact hy2y1 hvu
          · exact htirrefl _ hu hvu
        · have hvY : ¬ (v = y1 ∨ v = y2) := fun h => huY (hcol.mpr h)
          have huZ : u = x ∨ u = z1 ∨ u = z2 := by
            rcases hX_mem u hu with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact (huY (Or.inl rfl)).elim
            · exact (huY (Or.inr rfl)).elim
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          have hvZ : v = x ∨ v = z1 ∨ v = z2 := by
            rcases hX_mem v hv with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact (hvY (Or.inl rfl)).elim
            · exact (hvY (Or.inr rfl)).elim
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          rcases huZ with rfl | rfl | rfl <;> rcases hvZ with rfl | rfl | rfl
          · exact htirrefl _ hu hvu
          · exact hxz1 hvu
          · exact hxz2 hvu
          · exact hz1x hvu
          · exact htirrefl _ hu hvu
          · exact hz1z2 hvu
          · exact hz2x hvu
          · exact hz2z1 hvu
          · exact htirrefl _ hu hvu
      · push Not at hz1z2
        have hz2z1 : z1 ∈ t z2 := (htsym z1 hz1X z2 hz2X).mp hz1z2
        have hy1_not_both : ¬ (z1 ∈ t y1 ∧ z2 ∈ t y1) :=
          fun ⟨h1, h2⟩ => htri y1 hy1X z1 hz1X z2 hz2X h1 h2 hz1z2
        have hy2_not_both : ¬ (z1 ∈ t y2 ∧ z2 ∈ t y2) :=
          fun ⟨h1, h2⟩ => htri y2 hy2X z1 hz1X z2 hz2X h1 h2 hz1z2
        have hc5_mono : (∑ u ∈ X, ∑ v ∈ X,
            if v ∈ t u ∧ decide (u = y1 ∨ u = y2) = decide (v = y1 ∨ v = y2) then (1 : ℕ) else 0) ≤ 2 := by
          rw [← sum_product', ← card_filter]
          have hsub : (X ×ˢ X).filter (fun p => p.2 ∈ t p.1 ∧ decide (p.1 = y1 ∨ p.1 = y2) = decide (p.2 = y1 ∨ p.2 = y2)) ⊆
              {(z1, z2), (z2, z1)} := by
            intro ⟨u, v⟩ hp
            simp only [mem_filter, mem_product, decide_eq_decide] at hp
            rcases hp with ⟨⟨hu, hv⟩, hvu, hcol⟩
            by_cases huY : u = y1 ∨ u = y2
            · have hvY : v = y1 ∨ v = y2 := hcol.mp huY
              rcases huY with rfl | rfl <;> rcases hvY with rfl | rfl
              · exact (htirrefl _ hu hvu).elim
              · exact (hy1y2 hvu).elim
              · exact (hy2y1 hvu).elim
              · exact (htirrefl _ hu hvu).elim
            · have hvY : ¬ (v = y1 ∨ v = y2) := fun h => huY (hcol.mpr h)
              have huZ : u = x ∨ u = z1 ∨ u = z2 := by
                rcases hX_mem u hu with rfl | rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact (huY (Or.inl rfl)).elim
                · exact (huY (Or.inr rfl)).elim
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              have hvZ : v = x ∨ v = z1 ∨ v = z2 := by
                rcases hX_mem v hv with rfl | rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact (hvY (Or.inl rfl)).elim
                · exact (hvY (Or.inr rfl)).elim
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              rcases huZ with rfl | rfl | rfl <;> rcases hvZ with rfl | rfl | rfl
              · exact (htirrefl _ hu hvu).elim
              · exact (hxz1 hvu).elim
              · exact (hxz2 hvu).elim
              · exact (hz1x hvu).elim
              · exact (htirrefl _ hu hvu).elim
              · simp
              · exact (hz2x hvu).elim
              · simp
              · exact (htirrefl _ hu hvu).elim
          exact le_trans (card_le_card hsub) (le_trans (card_insert_le _ _) (by simp))
        have hpair_le : ∀ (S : Finset (Fin 22)) (a b : Fin 22), ¬ (a ∈ S ∧ b ∈ S) → (S ∩ {a, b}).card ≤ 1 := by
          intro S a b hab
          by_cases ha : a ∈ S
          · have hb : b ∉ S := fun hb => hab ⟨ha, hb⟩
            have hsub : S ∩ {a, b} ⊆ {a} := by
              intro w hw
              simp only [mem_inter, mem_insert, mem_singleton] at hw ⊢
              rcases hw.2 with rfl | rfl
              · rfl
              · exact (hb hw.1).elim
            exact le_trans (card_le_card hsub) (by simp)
          · have hsub : S ∩ {a, b} ⊆ {b} := by
              intro w hw
              simp only [mem_inter, mem_insert, mem_singleton] at hw ⊢
              rcases hw.2 with rfl | rfl
              · exact (ha hw.1).elim
              · rfl
            exact le_trans (card_le_card hsub) (by simp)
        by_cases hc5a : z1 ∈ t y1 ∧ z2 ∈ t y2
        · right
          refine ⟨hX5, ?_, fun u => decide (u = y1 ∨ u = y2), hc5_mono⟩
          intro S hSX hSind
          by_cases hy2S : y2 ∈ S
          · have hxS : x ∉ S := fun hx => hSind x hx y2 hy2S hxy2
            have hz2S : z2 ∉ S := fun hz2 => hSind y2 hy2S z2 hz2 hc5a.2
            have hsub : S ⊆ {y2} ∪ (S ∩ {y1, z1}) := by
              intro w hw
              rcases hX_mem w (hSX hw) with rfl | rfl | rfl | rfl | rfl
              · exact (hxS hw).elim
              · simp [hw]
              · simp
              · simp [hw]
              · exact (hz2S hw).elim
            have h1 := hpair_le S y1 z1 (fun ⟨h1, h2⟩ => hSind y1 h1 z1 h2 hc5a.1)
            have hle := card_le_card hsub
            have hu := card_union_le {y2} (S ∩ {y1, z1})
            simp only [card_singleton] at hu
            omega
          · have hsub : S ⊆ (S ∩ {x, y1}) ∪ (S ∩ {z1, z2}) := by
              intro w hw
              rcases hX_mem w (hSX hw) with rfl | rfl | rfl | rfl | rfl
              · simp [hw]
              · simp [hw]
              · exact (hy2S hw).elim
              · simp [hw]
              · simp [hw]
            have h1 := hpair_le S x y1 (fun ⟨h1, h2⟩ => hSind x h1 y1 h2 hxy1)
            have h2 := hpair_le S z1 z2 (fun ⟨h1, h2⟩ => hSind z1 h1 z2 h2 hz1z2)
            have hle := card_le_card hsub
            have hu := card_union_le (S ∩ {x, y1}) (S ∩ {z1, z2})
            omega
        · by_cases hc5b : z2 ∈ t y1 ∧ z1 ∈ t y2
          · right
            refine ⟨hX5, ?_, fun u => decide (u = y1 ∨ u = y2), hc5_mono⟩
            intro S hSX hSind
            by_cases hy2S : y2 ∈ S
            · have hxS : x ∉ S := fun hx => hSind x hx y2 hy2S hxy2
              have hz1S : z1 ∉ S := fun hz1 => hSind y2 hy2S z1 hz1 hc5b.2
              have hsub : S ⊆ {y2} ∪ (S ∩ {y1, z2}) := by
                intro w hw
                rcases hX_mem w (hSX hw) with rfl | rfl | rfl | rfl | rfl
                · exact (hxS hw).elim
                · simp [hw]
                · simp
                · exact (hz1S hw).elim
                · simp [hw]
              have h1 := hpair_le S y1 z2 (fun ⟨h1, h2⟩ => hSind y1 h1 z2 h2 hc5b.1)
              have hle := card_le_card hsub
              have hu := card_union_le {y2} (S ∩ {y1, z2})
              simp only [card_singleton] at hu
              omega
            · have hsub : S ⊆ (S ∩ {x, y1}) ∪ (S ∩ {z1, z2}) := by
                intro w hw
                rcases hX_mem w (hSX hw) with rfl | rfl | rfl | rfl | rfl
                · simp [hw]
                · simp [hw]
                · exact (hy2S hw).elim
                · simp [hw]
                · simp [hw]
              have h1 := hpair_le S x y1 (fun ⟨h1, h2⟩ => hSind x h1 y1 h2 hxy1)
              have h2 := hpair_le S z1 z2 (fun ⟨h1, h2⟩ => hSind z1 h1 z2 h2 hz1z2)
              have hle := card_le_card hsub
              have hu := card_union_le (S ∩ {x, y1}) (S ∩ {z1, z2})
              omega
          · left
            by_cases hz1y : z1 ∉ t y1 ∧ z1 ∉ t y2
            · refine ⟨fun u => decide (u = y1 ∨ u = y2 ∨ u = z1), fun u hu v hv hvu hcol => ?_⟩
              simp only [decide_eq_decide] at hcol
              have hy1z1 : y1 ∉ t z1 := fun h => hz1y.1 ((htsym z1 hz1X y1 hy1X).mp h)
              have hy2z1 : y2 ∉ t z1 := fun h => hz1y.2 ((htsym z1 hz1X y2 hy2X).mp h)
              by_cases huY : u = y1 ∨ u = y2 ∨ u = z1
              · have hvY : v = y1 ∨ v = y2 ∨ v = z1 := hcol.mp huY
                rcases huY with rfl | rfl | rfl <;> rcases hvY with rfl | rfl | rfl
                · exact htirrefl _ hu hvu
                · exact hy1y2 hvu
                · exact hz1y.1 hvu
                · exact hy2y1 hvu
                · exact htirrefl _ hu hvu
                · exact hz1y.2 hvu
                · exact hy1z1 hvu
                · exact hy2z1 hvu
                · exact htirrefl _ hu hvu
              · have hvY : ¬ (v = y1 ∨ v = y2 ∨ v = z1) := fun h => huY (hcol.mpr h)
                have huZ : u = x ∨ u = z2 := by
                  rcases hX_mem u hu with rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact (huY (Or.inl rfl)).elim
                  · exact (huY (Or.inr (Or.inl rfl))).elim
                  · exact (huY (Or.inr (Or.inr rfl))).elim
                  · exact Or.inr rfl
                have hvZ : v = x ∨ v = z2 := by
                  rcases hX_mem v hv with rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact (hvY (Or.inl rfl)).elim
                  · exact (hvY (Or.inr (Or.inl rfl))).elim
                  · exact (hvY (Or.inr (Or.inr rfl))).elim
                  · exact Or.inr rfl
                rcases huZ with rfl | rfl <;> rcases hvZ with rfl | rfl
                · exact htirrefl _ hu hvu
                · exact hxz2 hvu
                · exact hz2x hvu
                · exact htirrefl _ hu hvu
            · have hz2y : z2 ∉ t y1 ∧ z2 ∉ t y2 :=
                ⟨fun h1 => hz1y ⟨fun h => hy1_not_both ⟨h, h1⟩, fun h => hc5b ⟨h1, h⟩⟩,
                 fun h2 => hz1y ⟨fun h => hc5a ⟨h, h2⟩, fun h => hy2_not_both ⟨h, h2⟩⟩⟩
              refine ⟨fun u => decide (u = y1 ∨ u = y2 ∨ u = z2), fun u hu v hv hvu hcol => ?_⟩
              simp only [decide_eq_decide] at hcol
              have hy1z2 : y1 ∉ t z2 := fun h => hz2y.1 ((htsym z2 hz2X y1 hy1X).mp h)
              have hy2z2 : y2 ∉ t z2 := fun h => hz2y.2 ((htsym z2 hz2X y2 hy2X).mp h)
              by_cases huY : u = y1 ∨ u = y2 ∨ u = z2
              · have hvY : v = y1 ∨ v = y2 ∨ v = z2 := hcol.mp huY
                rcases huY with rfl | rfl | rfl <;> rcases hvY with rfl | rfl | rfl
                · exact htirrefl _ hu hvu
                · exact hy1y2 hvu
                · exact hz2y.1 hvu
                · exact hy2y1 hvu
                · exact htirrefl _ hu hvu
                · exact hz2y.2 hvu
                · exact hy1z2 hvu
                · exact hy2z2 hvu
                · exact htirrefl _ hu hvu
              · have hvY : ¬ (v = y1 ∨ v = y2 ∨ v = z2) := fun h => huY (hcol.mpr h)
                have huZ : u = x ∨ u = z1 := by
                  rcases hX_mem u hu with rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact (huY (Or.inl rfl)).elim
                  · exact (huY (Or.inr (Or.inl rfl))).elim
                  · exact Or.inr rfl
                  · exact (huY (Or.inr (Or.inr rfl))).elim
                have hvZ : v = x ∨ v = z1 := by
                  rcases hX_mem v hv with rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact (hvY (Or.inl rfl)).elim
                  · exact (hvY (Or.inr (Or.inl rfl))).elim
                  · exact Or.inr rfl
                  · exact (hvY (Or.inr (Or.inr rfl))).elim
                rcases huZ with rfl | rfl <;> rcases hvZ with rfl | rfl
                · exact htirrefl _ hu hvu
                · exact hxz1 hvu
                · exact hz1x hvu
                · exact htirrefl _ hu hvu

private lemma sum_le_two_mul_sub_one {S : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (h2 : ∀ i ∈ S, (t i).card ≤ 2) (h0 : ∃ i ∈ S, t i = ∅) :
    ∑ i ∈ S, (t i).card ≤ 2 * (S.card - 1) := by
  obtain ⟨s0, hs0S, hs0e⟩ := h0
  rw [← add_sum_erase _ _ hs0S, hs0e, card_empty, zero_add]
  calc ∑ i ∈ S.erase s0, (t i).card
      ≤ ∑ _i ∈ S.erase s0, 2 := sum_le_sum fun i hi => h2 i (mem_of_mem_erase hi)
    _ = 2 * (S.erase s0).card := by simp [mul_comm]
    _ = 2 * (S.card - 1) := by rw [card_erase_of_mem hs0S]

def H1 : Prop :=
  ∀ (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22)),
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let N (i : Fin 22) := univ.filter (A i)
    Disjoint P Q → 8 ≤ P.card → 8 ≤ Q.card → X.card = 4 →
    (∀ i, t i ⊆ X) → (∀ i, i ∉ t i) →
    (∃ i ∈ P, t i = ∅) → (∃ i ∈ Q, t i = ∅) →
    (∀ i ∈ X, ∀ j ∈ X, j ∈ t i ↔ i ∈ t j) →
    (∀ i j, A i j → Disjoint (N i) (N j)) →
    (∀ i j, i ≠ j → ¬ A i j → ¬ Disjoint (N i) (N j)) →
    (∀ i, 7 ≤ (N i).card) → (univ.filter (fun i => (N i).card ≤ 7)).card ≤ 9 →
    (∀ i, 2 * ((∑ j ∈ N i, (N j).card) + 17) ≤ ∑ j, (N j).card) →
    (∃ f : Fin 22 → Bool, ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → f x ≠ f y) →
    (∃ i ∈ P ∪ Q, 3 ≤ (t i).card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34

def H2 : Prop :=
  ∀ (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22)),
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let N (i : Fin 22) := univ.filter (A i)
    Disjoint P Q → 8 ≤ P.card → 8 ≤ Q.card → X.card = 5 →
    (∀ i, t i ⊆ X) → (∀ i, i ∉ t i) →
    (∃ i ∈ P, t i = ∅) → (∃ i ∈ Q, t i = ∅) →
    (∀ i ∈ X, ∀ j ∈ X, j ∈ t i ↔ i ∈ t j) →
    (∀ i j, A i j → Disjoint (N i) (N j)) →
    (∀ i j, i ≠ j → ¬ A i j → ¬ Disjoint (N i) (N j)) →
    (∀ i, 7 ≤ (N i).card) → (univ.filter (fun i => (N i).card ≤ 7)).card ≤ 9 →
    (∀ i, 2 * ((∑ j ∈ N i, (N j).card) + 17) ≤ ∑ j, (N j).card) →
    (∃ f : Fin 22 → Bool, ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → f x ≠ f y) →
    (∃ i ∈ P ∪ Q, 3 ≤ (t i).card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2.H1 := by
  intro hH1 hH2 P Q t X A N hdisj hP hQ hX htX htirrefl hp0 hq0 htsym htri hmax hdeg hdeg7 hcut
  have hPQ : P.card + Q.card + X.card = 22 := by
    have h1 : (P ∪ Q).card + (P ∪ Q)ᶜ.card = 22 := by
      simpa [Fintype.card_fin] using card_add_card_compl (P ∪ Q)
    rw [card_union_of_disjoint hdisj] at h1
    exact h1
  have htriX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, y ∈ t x → z ∈ t x → z ∉ t y :=
    fun x _ y _ z _ hy hz => indep_t htX htri x hy hz
  rcases tri_free_le_5_structure X t hX (fun x _ => htX x) (fun x _ => htirrefl x) htsym htriX with
    ⟨f, hf⟩ | ⟨hX5, hα2, f, hfX⟩
  · have hmonoX : (∑ i ∈ X, ∑ j ∈ X, if j ∈ t i ∧ f i = f j then (1 : ℕ) else 0) = 0 := by
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      intro hji
      exact hf i hi j hj hji
    by_cases hX3 : X.card ≤ 3
    · have hs := sum_card_le_33_of_X_le_3 hdisj hP hQ hX3 htX hp0 hq0 hdeg
      exact coloring_avg P Q t hdisj htX htsym f (by dsimp only [X] at hmonoX; omega)
    · by_cases hbig : ∃ i ∈ P ∪ Q, 3 ≤ (t i).card
      · by_cases hX4 : X.card = 4
        · exact hH1 P Q t hdisj hP hQ hX4 htX htirrefl hp0 hq0 htsym htri hmax hdeg hdeg7 hcut ⟨f, hf⟩ hbig
        · have hX5' : X.card = 5 := by omega
          exact hH2 P Q t hdisj hP hQ hX5' htX htirrefl hp0 hq0 htsym htri hmax hdeg hdeg7 hcut ⟨f, hf⟩ hbig
      · push_neg at hbig
        have hP2 : ∀ i ∈ P, (t i).card ≤ 2 := fun i hi => by
          have := hbig i (mem_union_left Q hi); omega
        have hQ2 : ∀ j ∈ Q, (t j).card ≤ 2 := fun j hj => by
          have := hbig j (mem_union_right P hj); omega
        have hsP := sum_le_two_mul_sub_one hP2 hp0
        have hsQ := sum_le_two_mul_sub_one hQ2 hq0
        exact coloring_avg P Q t hdisj htX htsym f (by dsimp only [X] at hmonoX; omega)
  · have hP2 : ∀ i ∈ P, (t i).card ≤ 2 := fun i _ =>
      hα2 (t i) (htX i) (fun u hu v hv => indep_t htX htri i hu hv)
    have hQ2 : ∀ j ∈ Q, (t j).card ≤ 2 := fun j _ =>
      hα2 (t j) (htX j) (fun u hu v hv => indep_t htX htri j hu hv)
    have hsP := sum_le_two_mul_sub_one hP2 hp0
    have hsQ := sum_le_two_mul_sub_one hQ2 hq0
    exact coloring_avg P Q t hdisj htX htsym f (by dsimp only [X] at hfX; omega)

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1
