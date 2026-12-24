import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-! At a point of degree five, the incident large blocks cover twelve points if they
include the four-set, and eleven points if they are all triples. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 12 ≤ (L3.biUnion id).card →
  ∀ b ∈ L, b.card = 4 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
  ∀ v : Fin 13, let S := L3.filter fun a => v ∈ a
  S.card = 5 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  v ∈ b → (S.biUnion id).card = 12 →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 12 ≤ (L3.biUnion id).card →
  ∀ b ∈ L, b.card = 4 → (∀ a ∈ L, a ≠ b → a.card ≤ 3) →
  ∀ v : Fin 13, let S := L3.filter fun a => v ∈ a
  S.card = 5 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  v ∉ b → (S.biUnion id).card = 11 →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hge11 hle13 _ _ hW12 hex4 hfive hd
  obtain ⟨b, hbL, hb4, hbother⟩ := hex4
  obtain ⟨v, hv⟩ := hfive
  let S := L3.filter fun a => v ∈ a
  have hsL (a : Finset (Fin 13)) (ha : a ∈ S) : a ∈ L :=
    (mem_filter.mp (mem_filter.mp ha).1).1
  have hsv (a : Finset (Fin 13)) (ha : a ∈ S) : v ∈ a := (mem_filter.mp ha).2
  have htriple (a : Finset (Fin 13)) (ha : a ∈ S) (hne : a ≠ b) :
      (a.erase v).card = 2 := by
    have hlo := (mem_filter.mp (mem_filter.mp ha).1).2
    have hhi := hbother a (hsL a ha) hne
    rw [card_erase_of_mem (hsv a ha)]
    omega
  have hpw : (S : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.erase v) := by
    intro a ha e he hne
    refine disjoint_left.mpr fun x hxa hxe => ?_
    have hsub : ({v, x} : Finset (Fin 13)) ⊆ a ∩ e :=
      insert_subset (mem_inter.mpr ⟨hsv a ha, hsv e he⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxe).2⟩))
    have hc := (card_le_card hsub).trans (hlin a (hsL a ha) e (hsL e he) hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hc
    omega
  have hs5 : S.card = 5 := hv
  have hvU : v ∈ S.biUnion id := by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
    exact mem_biUnion.mpr ⟨a, ha, hsv a ha⟩
  have herase : (S.biUnion id).erase v = S.biUnion (fun a => a.erase v) := by
    ext x
    simp only [mem_erase, mem_biUnion, id_eq]
    constructor
    · rintro ⟨hne, a, ha, hxa⟩
      exact ⟨a, ha, hne, hxa⟩
    · rintro ⟨a, ha, hne, hxa⟩
      exact ⟨hne, a, ha, hxa⟩
  have hsum : (S.biUnion id).card = (∑ a ∈ S, (a.erase v).card) + 1 := by
    have he := congrArg card herase
    rw [card_erase_of_mem hvU, card_biUnion hpw] at he
    have := card_pos.mpr ⟨v, hvU⟩
    omega
  by_cases hvb : v ∈ b
  · have hbS : b ∈ S := mem_filter.mpr ⟨mem_filter.mpr ⟨hbL, by omega⟩, hvb⟩
    have hrest : (∑ a ∈ S.erase b, (a.erase v).card) = 8 := by
      rw [sum_congr rfl (fun a ha => htriple a (mem_erase.mp ha).2 (mem_erase.mp ha).1)]
      rw [sum_const, smul_eq_mul, card_erase_of_mem hbS, hs5]
    rw [← sum_erase_add _ _ hbS, hrest, card_erase_of_mem hvb, hb4] at hsum
    exact h1 L hsize hlin hcov hMcore hge11 hle13 hW12 b hbL hb4 hbother v hs5 hd hvb (show (S.biUnion id).card = 12 by omega)
  · have hrest : (∑ a ∈ S, (a.erase v).card) = 10 := by
      rw [sum_congr rfl (fun a ha => htriple a ha (fun he => hvb (he ▸ hsv a ha)))]
      rw [sum_const, smul_eq_mul, hs5]
    rw [hrest] at hsum
    exact h2 L hsize hlin hcov hMcore hge11 hle13 hW12 b hbL hb4 hbother v hs5 hd hvb (show (S.biUnion id).card = 11 by omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
