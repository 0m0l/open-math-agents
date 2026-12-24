import OMAReductions.R_arxiv_2310_05248_R2_H4_R1
import Mathlib
open Finset OMA.S_arxiv_2310_05248

theorem OMA.solution : OMA.R_arxiv_2310_05248_R2_H4_R1.H2 := by
  classical
  intro m n G N hn S
  let D := fun y : Fin n => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
    G.Adj (Sum.inl a) (Sum.inr y) ∧ G.Adj (Sum.inl b) (Sum.inr y)
  have size : Nat.card {y // D y} = (univ.filter fun y => 2 ≤ (N y ∩ S).card).card := by
    have eq : (univ.filter D) = (univ.filter fun y => 2 ≤ (N y ∩ S).card) := by
      apply filter_congr
      intro y _
      change D y ↔ 1 < (N y ∩ S).card
      rw [one_lt_card]
      constructor
      · rintro ⟨a,ha,b,hb,ab,ea,eb⟩
        exact ⟨a,mem_inter.mpr ⟨(hn y a).2 ea,ha⟩,b,
          mem_inter.mpr ⟨(hn y b).2 eb,hb⟩,ab⟩
      · rintro ⟨a,ha,b,hb,ab⟩
        obtain ⟨ea,ha⟩ := mem_inter.mp ha
        obtain ⟨eb,hb⟩ := mem_inter.mp hb
        exact ⟨a,ha,b,hb,ab,(hn y a).1 ea,(hn y b).1 eb⟩
    rw [← eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← size, ← Nat.sub_le_iff_le_add]
  exact le_sup (f := fun S : Finset (Fin m) =>
    S.card - Nat.card {y : Fin n // ∃ a ∈ S, ∃ b ∈ S,
      a ≠ b ∧ G.Adj (Sum.inl a) (Sum.inr y) ∧ G.Adj (Sum.inl b) (Sum.inr y)}) (mem_univ S)
