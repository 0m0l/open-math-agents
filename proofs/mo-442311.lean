import OMAStatements.S_mo_442311
import Mathlib.SetTheory.Cardinal.Order

open OMA.S_mo_442311

namespace OMA.S_mo_442311_Sol

universe u

private lemma wop_holds : WOP.{u} := fun α =>
  ⟨WellOrderingRel,
    { irrefl := fun a => irrefl_of WellOrderingRel a
      trans := fun _ _ _ => trans_of WellOrderingRel
      trichot := fun a b => trichotomous_of WellOrderingRel a b
      wf := WellOrderingRel.isWellOrder.wf }⟩

private lemma of_embedding {A B : Type u} (f : A ↪ B) :
    CardLe A B ∧ DualCardLe A B := by
  constructor
  · exact ⟨fun a b => b = f a,
      fun a => ⟨f a, rfl, fun _ hb => hb⟩,
      fun _ _ _ h₁ h₂ => f.injective (h₁.symm.trans h₂)⟩
  · by_cases h : Nonempty A
    · letI : Nonempty A := h
      refine Or.inr ⟨fun b a => Function.invFun f b = a, ?_,
        Function.invFun_surjective f.injective⟩
      exact fun b => ⟨Function.invFun f b, rfl, fun _ ha => ha.symm⟩
    · exact Or.inl (fun a => h ⟨a⟩)

private lemma comparable (A B : Type u) : CardComp A B ∧ DualCardComp A B := by
  rcases Function.Embedding.total A B with hf | hf
  · obtain ⟨h, hd⟩ := of_embedding (Classical.choice hf)
    exact ⟨Or.inl h, Or.inl hd⟩
  · obtain ⟨h, hd⟩ := of_embedding (Classical.choice hf)
    exact ⟨Or.inr h, Or.inr hd⟩

private lemma both {κ : Type u} (hne : ∃ i j : κ, i ≠ j) :
    GenTrichotomy κ ∧ DualGenTrichotomy κ := by
  obtain ⟨i, j, hij⟩ := hne
  exact ⟨fun F => ⟨i, j, hij, (comparable (F i) (F j)).1⟩,
    fun F => ⟨i, j, hij, (comparable (F i) (F j)).2⟩⟩

private lemma transfer {κ₁ κ₂ : Type u} (h : CardLe κ₁ κ₂)
    {i j : κ₁} (hij : i ≠ j) : GenTrichotomy κ₂ ∧ DualGenTrichotomy κ₂ := by
  obtain ⟨R, hfun, hinj⟩ := h
  obtain ⟨a, ha, _⟩ := hfun i
  obtain ⟨b, hb, _⟩ := hfun j
  apply both
  refine ⟨a, b, fun e => hij ?_⟩
  subst b
  exact hinj i j a ha hb

private lemma pair_of_not_le {κ ι : Type u} (c : ι) (h : ¬ CardLe κ ι) :
    ∃ i j : κ, i ≠ j := by
  by_contra hn
  apply h
  refine ⟨fun _ b => b = c, fun _ => ⟨c, rfl, fun _ hb => hb⟩, ?_⟩
  intro i j _ _ _
  exact Classical.byContradiction fun hij => hn ⟨i, j, hij⟩

end OMA.S_mo_442311_Sol

open OMA.S_mo_442311_Sol

theorem OMA.solution : type_of% @OMA.S_mo_442311.main := by
  intro _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ A B => (comparable A B).1, fun _ => wop_holds⟩
  · exact ⟨fun _ A B => (comparable A B).2, fun _ => wop_holds⟩
  · intro n hn
    refine ⟨fun _ => wop_holds, fun _ F => ?_⟩
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, (comparable _ _).1⟩
  · intro n hn
    refine ⟨fun _ => wop_holds, fun _ F => ?_⟩
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, (comparable _ _).2⟩
  · intro κ₁ κ₂ h
    constructor
    · intro ht
      obtain ⟨i, j, hij, _⟩ := ht (fun _ => κ₁)
      exact (transfer h hij).1
    · intro ht
      obtain ⟨i, j, hij, _⟩ := ht (fun _ => κ₁)
      exact (transfer h hij).2
  · intro ι B h
    obtain ⟨c, _⟩ := h.2 ι
    refine ⟨fun κ hn => both (pair_of_not_le c hn), both ?_⟩
    refine ⟨fun _ => True, fun _ => False, fun he => ?_⟩
    exact Eq.mp (congrFun he c) True.intro
