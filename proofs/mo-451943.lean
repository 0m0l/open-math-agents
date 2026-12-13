import OMAStatements.S_mo_451943
import Mathlib

namespace OMA.P_mo_451943

open OMA.S_mo_451943
open scoped Cardinal

private lemma big_infinite {α : Type} {A : Set α} (hA : A.Infinite) :
    ℵ₀ ≤ Cardinal.mk (Big A) := by
  classical
  have : Infinite A := hA.to_subtype
  let f : ℕ ↪ A := Infinite.natEmbedding A
  have hmem : ∀ n : ℕ, A \ {(f n).1} ∈ Big A := by
    intro n
    refine ⟨Set.sdiff_subset, ?_⟩
    let e0 : (A \ {(f n).1} : Set α) ≃ {x : A // x ≠ f n} :=
      { toFun := fun ⟨a, haA, hane⟩ => ⟨⟨a, haA⟩, fun heq => hane (congrArg Subtype.val heq)⟩
        invFun := fun ⟨⟨a, haA⟩, hne⟩ => ⟨a, haA, fun heq => hne (Subtype.ext heq)⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hcard : Cardinal.mk {x : A // x ≠ f n} = Cardinal.mk A := by
      have hsum : Cardinal.mk {x : A // x = f n} + Cardinal.mk {x : A // x ≠ f n} =
          Cardinal.mk A := by
        have h := Cardinal.mk_congr (Equiv.sumCompl (· = f n))
        simpa [Cardinal.mk_sum, Cardinal.lift_id] using h
      have h1 : Cardinal.mk {x : A // x = f n} = 1 := by
        rw [Cardinal.mk_congr (Equiv.equivPUnit {x : A // x = f n}), Cardinal.mk_punit]
      have hinfA : ℵ₀ ≤ Cardinal.mk A := Cardinal.aleph0_le_mk A
      have hinf_c : ℵ₀ ≤ Cardinal.mk {x : A // x ≠ f n} := by
        by_contra hnot
        have hlt : Cardinal.mk {x : A // x ≠ f n} < ℵ₀ := lt_of_not_ge hnot
        have hadd : Cardinal.mk {x : A // x = f n} + Cardinal.mk {x : A // x ≠ f n} < ℵ₀ := by
          rw [h1]
          exact Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0 hlt
        rw [hsum] at hadd
        exact not_le_of_gt hadd hinfA
      rw [← hsum, h1, Cardinal.add_eq_right hinf_c (le_trans (le_of_lt Cardinal.one_lt_aleph0) hinf_c)]
    obtain ⟨g⟩ := Cardinal.eq.mp hcard
    exact ⟨e0.trans g⟩
  have hinj : Function.Injective (fun n : ℕ => (⟨A \ {(f n).1}, hmem n⟩ : Big A)) := by
    intro m n hmn
    have hset : A \ {(f m).1} = A \ {(f n).1} := congrArg Subtype.val hmn
    by_contra hne
    have hmem_l : (f n).1 ∈ A \ {(f m).1} :=
      ⟨(f n).2, fun h => hne (f.injective (Subtype.ext h.symm))⟩
    rw [hset] at hmem_l
    exact hmem_l.2 rfl
  rw [← Cardinal.mk_nat]
  exact Cardinal.mk_le_of_injective hinj

private lemma card_big_subset {α : Type} {A B : Set α} (hB : B ∈ Big A) :
    Cardinal.mk {C : Big A // C.1 ⊆ B} = Cardinal.mk (Big A) := by
  obtain ⟨hBA, ⟨e⟩⟩ := hB
  let toSub : Big A → {C : Big A // C.1 ⊆ B} := fun C =>
    ⟨⟨Subtype.val '' (e.symm '' {x : A | x.1 ∈ C.1}), by
      refine ⟨?_, ⟨?_⟩⟩
      · rintro _ ⟨b, _, rfl⟩; exact hBA b.2
      · let e1 : ({x : A | x.1 ∈ C.1} : Set A) ≃ C.1 :=
          { toFun := fun ⟨x, hx⟩ => ⟨x.1, hx⟩
            invFun := fun ⟨a, ha⟩ => ⟨⟨a, C.2.1 ha⟩, ha⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        let e2 : (e.symm '' {x : A | x.1 ∈ C.1} : Set B) ≃ ({x : A | x.1 ∈ C.1} : Set A) :=
          (Equiv.Set.imageOfInjOn e.symm _ e.symm.injective.injOn).symm
        let e3 : (Subtype.val '' (e.symm '' {x : A | x.1 ∈ C.1}) : Set α) ≃
            (e.symm '' {x : A | x.1 ∈ C.1} : Set B) :=
          (Equiv.Set.imageOfInjOn Subtype.val _ Subtype.val_injective.injOn).symm
        exact (e3.trans (e2.trans e1)).trans (Classical.choice C.2.2)⟩, by
      rintro _ ⟨b, _, rfl⟩; exact b.2⟩
  have hinj : Function.Injective toSub := by
    intro C₁ C₂ h12
    have hset : Subtype.val '' (e.symm '' {x : A | x.1 ∈ C₁.1}) =
        Subtype.val '' (e.symm '' {x : A | x.1 ∈ C₂.1}) :=
      congrArg (fun x => x.1.1) h12
    apply Subtype.ext
    ext a
    constructor <;> intro ha
    · have haA : a ∈ A := C₁.2.1 ha
      have hmem : (e.symm ⟨a, haA⟩).1 ∈ Subtype.val '' (e.symm '' {x : A | x.1 ∈ C₁.1}) :=
        ⟨e.symm ⟨a, haA⟩, ⟨⟨a, haA⟩, ha, rfl⟩, rfl⟩
      rw [hset] at hmem
      rcases hmem with ⟨b, ⟨x, hx, hbx⟩, hba⟩
      have hb_eq : b = e.symm ⟨a, haA⟩ := Subtype.ext hba
      have hx_eq : x = ⟨a, haA⟩ := e.symm.injective (hbx.trans hb_eq)
      simpa [hx_eq] using hx
    · have haA : a ∈ A := C₂.2.1 ha
      have hmem : (e.symm ⟨a, haA⟩).1 ∈ Subtype.val '' (e.symm '' {x : A | x.1 ∈ C₂.1}) :=
        ⟨e.symm ⟨a, haA⟩, ⟨⟨a, haA⟩, ha, rfl⟩, rfl⟩
      rw [← hset] at hmem
      rcases hmem with ⟨b, ⟨x, hx, hbx⟩, hba⟩
      have hb_eq : b = e.symm ⟨a, haA⟩ := Subtype.ext hba
      have hx_eq : x = ⟨a, haA⟩ := e.symm.injective (hbx.trans hb_eq)
      simpa [hx_eq] using hx
  exact le_antisymm (Cardinal.mk_le_of_injective Subtype.val_injective)
    (Cardinal.mk_le_of_injective hinj)

private lemma exists_mem_diff_of_card_lt {β : Type} {S T : Set β}
    (hlt : Cardinal.mk T < Cardinal.mk S) :
    ∃ x ∈ S, x ∉ T := by
  by_contra h
  have hsub : S ⊆ T := fun x hx => not_not.mp fun hT => h ⟨x, hx, hT⟩
  exact not_le_of_gt hlt (Cardinal.mk_le_mk_of_subset hsub)

end OMA.P_mo_451943

theorem OMA.solution : type_of% @OMA.S_mo_451943.main := by
  intro α A hA
  classical
  set κ : Cardinal := Cardinal.mk (OMA.S_mo_451943.Big A)
  have hκ_inf : Cardinal.aleph0 ≤ κ := OMA.P_mo_451943.big_infinite hA
  obtain ⟨r, hr_wo, hr_type⟩ := Cardinal.exists_ord_eq (OMA.S_mo_451943.Big A)
  have : IsWellOrder (OMA.S_mo_451943.Big A) r := hr_wo
  have hseg_lt : ∀ b : OMA.S_mo_451943.Big A,
      Cardinal.mk {a : OMA.S_mo_451943.Big A // r a b} < κ := by
    intro b
    have hlt : Ordinal.typein r b < κ.ord := by
      rw [hr_type]
      exact Ordinal.typein_lt_type r b
    rw [Cardinal.lt_ord] at hlt
    have hcard : (Ordinal.typein r b).card = Cardinal.mk {a : OMA.S_mo_451943.Big A // r a b} := by
      rw [Ordinal.card_typein]
    rwa [← hcard]
  have hstep : ∀ (b : OMA.S_mo_451943.Big A)
      (prev : (a : OMA.S_mo_451943.Big A) → r a b → OMA.S_mo_451943.Big A × OMA.S_mo_451943.Big A),
      ∃ p : OMA.S_mo_451943.Big A × OMA.S_mo_451943.Big A,
        p.1.1 ⊆ b.1 ∧ p.2.1 ⊆ b.1 ∧ p.1 ≠ p.2 ∧
        (∀ a (hab : r a b), p.1 ≠ (prev a hab).1 ∧ p.1 ≠ (prev a hab).2 ∧
          p.2 ≠ (prev a hab).1 ∧ p.2 ≠ (prev a hab).2) := by
    intro b prev
    set GoodB : Set (OMA.S_mo_451943.Big A) := {C | C.1 ⊆ b.1}
    set Used : Set (OMA.S_mo_451943.Big A) :=
      {C | ∃ a, ∃ hab : r a b, C = (prev a hab).1 ∨ C = (prev a hab).2}
    have hGoodB_card : Cardinal.mk GoodB = κ := OMA.P_mo_451943.card_big_subset b.2
    have hUsed_le : Cardinal.mk Used ≤
        Cardinal.mk {a : OMA.S_mo_451943.Big A // r a b} +
        Cardinal.mk {a : OMA.S_mo_451943.Big A // r a b} := by
      set g : ({a : OMA.S_mo_451943.Big A // r a b} ⊕ {a : OMA.S_mo_451943.Big A // r a b}) →
          OMA.S_mo_451943.Big A :=
        Sum.elim (fun a => (prev a.1 a.2).1) (fun a => (prev a.1 a.2).2)
      have hsub : Used ⊆ Set.range g := by
        rintro C ⟨a, hab, rfl | rfl⟩
        · exact ⟨Sum.inl ⟨a, hab⟩, rfl⟩
        · exact ⟨Sum.inr ⟨a, hab⟩, rfl⟩
      calc Cardinal.mk Used
          ≤ Cardinal.mk (Set.range g) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ Cardinal.mk ({a : OMA.S_mo_451943.Big A // r a b} ⊕
              {a : OMA.S_mo_451943.Big A // r a b}) := Cardinal.mk_range_le
        _ = _ := by simp [Cardinal.mk_sum, Cardinal.lift_id]
    have hUsed_lt : Cardinal.mk Used < κ :=
      lt_of_le_of_lt hUsed_le (Cardinal.add_lt_of_lt hκ_inf (hseg_lt b) (hseg_lt b))
    obtain ⟨c1, hc1G, hc1U⟩ := OMA.P_mo_451943.exists_mem_diff_of_card_lt
      (S := GoodB) (T := Used) (by rw [hGoodB_card]; exact hUsed_lt)
    set Used1 : Set (OMA.S_mo_451943.Big A) := insert c1 Used
    have hUsed1_lt : Cardinal.mk Used1 < κ := by
      have hle : Cardinal.mk Used1 ≤ 1 + Cardinal.mk Used := by
        calc Cardinal.mk Used1
            = Cardinal.mk ({c1} ∪ Used : Set _) := by rfl
          _ ≤ Cardinal.mk ({c1} : Set _) + Cardinal.mk Used := Cardinal.mk_union_le _ _
          _ = 1 + Cardinal.mk Used := by simp
      exact lt_of_le_of_lt hle
        (Cardinal.add_lt_of_lt hκ_inf (lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ_inf) hUsed_lt)
    obtain ⟨c2, hc2G, hc2U1⟩ := OMA.P_mo_451943.exists_mem_diff_of_card_lt
      (S := GoodB) (T := Used1) (by rw [hGoodB_card]; exact hUsed1_lt)
    have hc12 : c1 ≠ c2 := fun h => hc2U1 (by rw [← h]; exact Set.mem_insert c1 Used)
    have hc2U : c2 ∉ Used := fun h => hc2U1 (Set.mem_insert_of_mem c1 h)
    refine ⟨(c1, c2), hc1G, hc2G, hc12, fun a hab => ?_⟩
    exact ⟨fun h => hc1U ⟨a, hab, Or.inl h⟩, fun h => hc1U ⟨a, hab, Or.inr h⟩,
      fun h => hc2U ⟨a, hab, Or.inl h⟩, fun h => hc2U ⟨a, hab, Or.inr h⟩⟩
  let pair : OMA.S_mo_451943.Big A → OMA.S_mo_451943.Big A × OMA.S_mo_451943.Big A :=
    WellFounded.fix hr_wo.wf fun b rec => Classical.choose (hstep b rec)
  have hpair_spec : ∀ b : OMA.S_mo_451943.Big A,
      (pair b).1.1 ⊆ b.1 ∧ (pair b).2.1 ⊆ b.1 ∧ (pair b).1 ≠ (pair b).2 ∧
      (∀ a, r a b → (pair b).1 ≠ (pair a).1 ∧ (pair b).1 ≠ (pair a).2 ∧
        (pair b).2 ≠ (pair a).1 ∧ (pair b).2 ≠ (pair a).2) := by
    intro b
    have heq : pair b = Classical.choose (hstep b (fun a _ => pair a)) :=
      WellFounded.fix_eq hr_wo.wf _ b
    rw [heq]
    exact Classical.choose_spec (hstep b (fun a _ => pair a))
  set S : Set (Set α) := {C | ∃ b : OMA.S_mo_451943.Big A, C = (pair b).1.1}
  refine ⟨S, ?_, ?_⟩
  · rintro C ⟨b, rfl⟩
    exact (pair b).1.2
  · intro B hB hmono
    set b : OMA.S_mo_451943.Big A := ⟨B, hB⟩
    rcases hmono with hnone | hall
    · exact hnone (pair b).1.1 (hpair_spec b).1 ⟨b, rfl⟩
    · have hmem : (pair b).2.1 ∈ S := hall (pair b).2.1 (hpair_spec b).2.1 (pair b).2.2
      rcases hmem with ⟨a, ha⟩
      have heq_sub : (pair b).2 = (pair a).1 := Subtype.ext ha
      rcases trichotomous_of r a b with hab | rfl | hba
      · exact ((hpair_spec b).2.2.2 a hab).2.2.1 heq_sub
      · exact (hpair_spec b).2.2.1 heq_sub.symm
      · exact ((hpair_spec a).2.2.2 b hba).2.1 heq_sub.symm
