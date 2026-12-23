import OMAStatements.S_mo_336592
import Mathlib

open Subgroup

private lemma core_step {G : Type} [Group G] [IsSimpleGroup G] (A B D : Subgroup G)
    (hb : B ≠ ⊤) (hd : D ≤ B) (ha : A ≤ normalizer (D : Set G))
    (hf : ∀ g : G, ∃ b ∈ B, ∃ a ∈ A, b*a=g) : D = ⊥ := by
  have hc : D ≤ B.normalCore := by
    intro x hx
    change ∀ g : G, g*x*g⁻¹ ∈ B
    intro g
    obtain ⟨b,hb',a,ha',rfl⟩ := hf g
    have h := (Subgroup.mem_normalizer_iff.mp (ha ha') x).mp hx
    simpa [mul_assoc] using B.mul_mem (B.mul_mem hb' (hd h)) (B.inv_mem hb')
  rcases Subgroup.Normal.eq_bot_or_eq_top (inferInstance : B.normalCore.Normal) with h|h
  · exact le_bot_iff.mp (h ▸ hc)
  · exact False.elim (hb (top_le_iff.mp (h ▸ B.normalCore_le)))

private lemma reverse_step {G : Type} [Group G] (A B : Subgroup G)
    (hf : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a*b=g) : ∀ g : G, ∃ b ∈ B, ∃ a ∈ A, b*a=g := by
  intro g
  obtain ⟨a,ha,b,hb,h⟩ := hf g⁻¹
  exact ⟨b⁻¹,B.inv_mem hb,a⁻¹,A.inv_mem ha, by simpa using congrArg Inv.inv h⟩

theorem OMA.solution : type_of% @OMA.S_mo_336592.main := by
  intro G _ _ _ A B hA hB hf hh
  let D : Subgroup G := A ⊓ B
  have hn : normalizer (D : Set G) = D := by
    by_contra h
    have hlt : D < normalizer (D : Set G) := lt_of_le_of_ne D.le_normalizer (Ne.symm h)
    have hd : D = ⊥ := by
      by_cases ht : normalizer (D : Set G) = ⊤
      · exact core_step A B D hB.1 inf_le_right (by rw [ht]; exact le_top) (reverse_step A B hf)
      rcases hh _ hlt (lt_top_iff_ne_top.mpr ht) with he|he
      · exact core_step A B D hB.1 inf_le_right he.ge (reverse_step A B hf)
      · exact core_step B A D hA.1 inf_le_left he.ge hf
    have hnle : ¬ A ≤ B := by
      intro hab
      apply hB.1
      apply top_le_iff.mp
      intro z _
      obtain ⟨u,hu,v,hv,rfl⟩ := hf z
      exact B.mul_mem (hab hu) hv
    have hAb : A ≠ ⊥ := fun he => hnle (he ▸ bot_le)
    have hAn : A.Normal := by
      constructor
      intro x hx g
      let e := (MulAut.conj g).mapSubgroup
      let C := e A
      have ht : C ≠ ⊤ := fun hc => hA.1 (e.injective (hc.trans e.map_top.symm))
      have hne : C ≠ ⊥ := fun hc => hAb (e.injective (hc.trans e.map_bot.symm))
      have hltC : D < C := hd ▸ bot_lt_iff_ne_bot.mpr hne
      rcases hh C hltC (lt_top_iff_ne_top.mpr ht) with he|he
      · have hz : (MulAut.conj g) x ∈ C := Subgroup.mem_map_of_mem _ hx
        rwa [he] at hz
      · exfalso
        apply hnle
        intro y hy
        obtain ⟨b,hb,a,ha,eg⟩ := reverse_step A B hf g
        have hy' := A.mul_mem (A.mul_mem (A.inv_mem ha) hy) ha
        have hz : (MulAut.conj g) (a⁻¹*y*a) ∈ C := Subgroup.mem_map_of_mem _ hy'
        rw [he, ← eg] at hz
        simp [MulAut.conj_apply, mul_assoc] at hz
        simpa [mul_assoc] using B.mul_mem (B.mul_mem (B.inv_mem hb) hz) hb
    exact hAn.eq_bot_or_eq_top.elim hAb hA.1
  refine ⟨hn, ?_⟩
  intro p hp hD
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP⟩ := hD.exists_le_sylow
  refine ⟨P, le_antisymm ?_ hP⟩
  by_contra h
  haveI := P.isPGroup'.isNilpotent
  have ht : D.subgroupOf P < ⊤ := lt_top_iff_ne_top.mpr (fun he => h (Subgroup.subgroupOf_eq_top.mp he))
  have hh' := Group.normalizerCondition_of_isNilpotent (D.subgroupOf P) ht
  rw [← Subgroup.subgroupOf_normalizer_eq hP, hn] at hh'
  exact lt_irrefl _ hh'
