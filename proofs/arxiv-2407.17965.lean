import OMAStatements.S_arxiv_2407_17965
import Mathlib

open OMA.S_arxiv_2407_17965

lemma hull_sub_aux {P : Type*} [PartialOrder P] (S : Set P) : S ⊆ hull S :=
  fun _ hx => Set.mem_sInter.2 fun _ hT => hT.1 hx

lemma hull_le_aux {P : Type*} [PartialOrder P] (S : Set P) :
    hull S ⊆ {x | ∃ b ∈ S, x ≤ b} := by
  intro x hx
  apply Set.mem_sInter.1 hx
  refine ⟨fun y hy => ⟨y, hy, le_rfl⟩, ?_⟩
  have : IsLowerSet {x | ∃ b ∈ S, x ≤ b} := fun a b hba ⟨c, hc, hac⟩ => ⟨c, hc, hba.trans hac⟩
  exact this.ordConnected

lemma hull_ge_aux {P : Type*} [PartialOrder P] (S : Set P) :
    hull S ⊆ {x | ∃ b ∈ S, b ≤ x} := by
  intro x hx
  apply Set.mem_sInter.1 hx
  refine ⟨fun y hy => ⟨y, hy, le_rfl⟩, ?_⟩
  have : IsUpperSet {x | ∃ b ∈ S, b ≤ x} := fun a b hab ⟨c, hc, hca⟩ => ⟨c, hc, hca.trans hab⟩
  exact this.ordConnected

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_17965.main := by
  intro P _ _ S
  constructor
  · rintro ⟨m, hm, huniq⟩
    have hle : ∀ b ∈ S, b ≤ m := by
      intro b hb
      obtain ⟨c, hbc, hc⟩ := (Set.toFinite S).exists_le_maximal hb
      rw [huniq c hc] at hbc
      exact hbc
    refine ⟨m, ⟨hull_sub_aux S hm.1, fun y hy _ => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨b, hb, hyb⟩ := hull_le_aux S hy
      exact hyb.trans (hle b hb)
    · obtain ⟨b, hb, hxb⟩ := hull_le_aux S hx.1
      have hxm : x ≤ m := hxb.trans (hle b hb)
      exact le_antisymm hxm (hx.2 (hull_sub_aux S hm.1) hxm)
  · rintro ⟨m, hm, huniq⟩
    have hge : ∀ b ∈ S, m ≤ b := by
      intro b hb
      obtain ⟨c, hcb, hc⟩ := (Set.toFinite S).exists_le_minimal hb
      rw [huniq c hc] at hcb
      exact hcb
    refine ⟨m, ⟨hull_sub_aux S hm.1, fun y hy _ => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨b, hb, hby⟩ := hull_ge_aux S hy
      exact (hge b hb).trans hby
    · obtain ⟨b, hb, hbx⟩ := hull_ge_aux S hx.1
      have hmx : m ≤ x := (hge b hb).trans hbx
      exact le_antisymm (hx.2 (hull_sub_aux S hm.1) hmx) hmx
