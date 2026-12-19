import OMAStatements.S_oeis_a098530
import Mathlib

open OMA.S_oeis_a098530 Finset

lemma sI {n} {S : Finset (ℕ × ℕ × ℕ × ℕ)} :
    IsSolidPartition n S ↔ #S = n ∧ ∀ x ∈ S, ∀ y ≤ x, y ∈ S :=
  and_congr_right fun _ => ⟨fun h ⟨_,_,_,_⟩ hx ⟨_,_,_,_⟩ ⟨a,b,c,d⟩ => h _ _ _ _ _ _ _ _ hx a b c d,
    fun h _ _ _ _ _ _ _ _ hx a b c d => h _ hx (_,_,_,_) ⟨a,b,c,d⟩⟩

lemma eS {n S m} (hS : IsSolidPartition (n+1) S) (hm : m ∈ S)
    (h : ∀ w ∈ S, m ≤ w → w = m) : IsSolidPartition n (S.erase m) ∧ S.erase m ⊆ S := by
  rw [sI] at *
  refine ⟨⟨by simp [hm, hS.1], fun x hx y hy => ?_⟩, erase_subset ..⟩
  rw [mem_erase] at *
  exact ⟨fun e => hx.1 (h x hx.2 (e ▸ hy)), hS.2 x hx.2 y hy⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a098530.main := by
  intro n _
  refine (congrArg Set.ncard ?_).trans (Set.InjOn.ncard_image (f := fun t => Iic (t - 1)) ?_)
  · ext S; constructor
    · rintro ⟨hS, h1⟩
      obtain ⟨T0, hT0⟩ := Set.ncard_eq_one.1 h1
      have hc := sI.1 hS
      obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #S)
      obtain ⟨m, -, hm⟩ := S.exists_le_maximal hx
      have E : ∀ m, Maximal (· ∈ S) m → S.erase m = T0 := fun m h =>
        (hT0 ▸ eS hS h.prop fun w hw hmw => le_antisymm (h.le_of_ge hw hmw) hmw : _ ∈ ({T0} : Set _))
      have hb : Iic m = S := by
        ext y; rw [mem_Iic]
        refine ⟨hc.2 m hm.prop y, fun h => ?_⟩
        obtain ⟨m', h', hm'⟩ := S.exists_le_maximal h
        exact (S.erase_inj hm.prop).1 ((E m hm).trans (E m' hm').symm) ▸ h'
      subst hb
      refine ⟨m + 1, ?_, by simp⟩
      simp [card_Iic_prod, mul_assoc] at hc ⊢
      exact hc.1
    · rintro ⟨t, ⟨a1, a2, a3, a4, hp⟩, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by ext <;> simp <;> omega⟩
      simp only [add_tsub_cancel_right]
      have hs : IsSolidPartition (n+1) (Iic m) :=
        sI.2 ⟨by simp [card_Iic_prod, ← hp, mul_assoc], fun x hx y hy => mem_Iic.2 (hy.trans (mem_Iic.1 hx))⟩
      refine ⟨hs, Set.ncard_eq_one.2 ⟨_, Set.eq_singleton_iff_unique_mem.2 ⟨eS hs (mem_Iic.2 le_rfl)
        fun w hw h => le_antisymm (mem_Iic.1 hw) h, fun T ⟨hT, hsub⟩ => ?_⟩⟩⟩
      rw [sI] at hT hs
      have : m ∉ T := fun h => by
        have := card_le_card fun y hy => hT.2 m h y (mem_Iic.1 hy); omega
      exact eq_of_subset_of_card_le (fun y hy => mem_erase.2 ⟨fun e => this (e ▸ hy), hsub hy⟩)
        (by rw [card_erase_of_mem (mem_Iic.2 le_rfl)]; omega)
  · rintro t ⟨a1, a2, a3, a4, -⟩ s ⟨b1, b2, b3, b4, -⟩ h
    have := le_antisymm (Iic_subset_Iic.1 h.le) (Iic_subset_Iic.1 h.ge)
    simp [Prod.ext_iff] at this ⊢
    omega
