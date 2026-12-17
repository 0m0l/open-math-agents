import OMAStatements.S_arxiv_1809_00023
import Mathlib

open OMA.S_arxiv_1809_00023 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_00023.main := by
  intro G _ f
  refine ⟨⟨Subtype.val_injective, ?_⟩, ?_⟩
  · intro a
    refine ⟨⟨a, ?_⟩, rfl⟩
    refine ⟨⟨fun i => Subgroup.zpowers (a.val i), fun i => ?_, ?_⟩, ?_⟩
    · exact ⟨{a.val i}, by simp [Subgroup.zpowers_eq_closure]⟩
    · intro i g hg
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      rw [map_zpow, a.property i]
      exact Subgroup.zpow_mem_zpowers _ _
    · intro i
      exact Subgroup.mem_zpowers _
  · intro H J a b ha hb ⟨x, hx⟩
    have fgz : ∀ i, (Subgroup.zpowers (x i)).FG := fun i =>
      ⟨{x i}, by simp [Subgroup.zpowers_eq_closure]⟩
    refine ⟨⟨fun i => H.sub i ⊔ J.sub i ⊔ Subgroup.zpowers (x i),
      fun i => ((H.fg i).sup (J.fg i)).sup (fgz i), ?_⟩, ?_, ?_, x, ?_, hx⟩
    · intro i g hg
      have key : H.sub (i+1) ⊔ J.sub (i+1) ⊔ Subgroup.zpowers (x (i+1)) ≤
          (H.sub i ⊔ J.sub i ⊔ Subgroup.zpowers (x i)).comap (f i) := by
        refine sup_le (sup_le ?_ ?_) ?_
        · intro g hg
          exact (le_sup_left : H.sub i ≤ H.sub i ⊔ J.sub i).trans le_sup_left (H.map_mem i hg)
        · intro g hg
          exact (le_sup_right : J.sub i ≤ H.sub i ⊔ J.sub i).trans le_sup_left (J.map_mem i hg)
        · rw [Subgroup.zpowers_le, Subgroup.mem_comap]
          have e : f i (x (i+1)) = (b i)⁻¹ * x i * a i := by
            rw [hx i]; group
          rw [e]
          refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ ?_) ?_) ?_
          · exact (le_sup_right : J.sub i ≤ H.sub i ⊔ J.sub i).trans le_sup_left (hb i)
          · exact (le_sup_right : Subgroup.zpowers (x i) ≤ _) (Subgroup.mem_zpowers _)
          · exact (le_sup_left : H.sub i ≤ H.sub i ⊔ J.sub i).trans le_sup_left (ha i)
      exact key hg
    · intro i
      exact (le_sup_left : H.sub i ≤ H.sub i ⊔ J.sub i).trans le_sup_left
    · intro i
      exact (le_sup_right : J.sub i ≤ H.sub i ⊔ J.sub i).trans le_sup_left
    · intro i
      exact (le_sup_right : Subgroup.zpowers (x i) ≤ _) (Subgroup.mem_zpowers _)
