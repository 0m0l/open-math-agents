import OMAStatements.S_mo_501555
import Mathlib

namespace OMA.W234.P501
open Cardinal Set Order

theorem card_Iio (o : Ordinal.{0}) : Cardinal.mk (Iio o) = Cardinal.lift.{1} o.card := by
  rw [Cardinal.mk_Iio_ordinal]

theorem key :
    ∃ α : Ordinal.{0},
      IsLeast {γ : Ordinal.{0} | Order.IsSuccLimit γ ∧
        OMA.S_mo_501555.HasAlmostDisjointCofinal γ} α ∧
      Cardinal.aleph0 < α.cof := by
  set κ := OMA.S_mo_501555.cSucc with hκdef
  have hc : ℵ₀ ≤ (2 : Cardinal.{0}) ^ ℵ₀ := (cantor ℵ₀).le
  have hκ1 : (2 : Cardinal.{0}) ^ ℵ₀ < κ := Order.lt_succ _
  have hκ0 : ℵ₀ < κ := lt_of_le_of_lt hc hκ1
  have hreg : κ.ord.cof = κ := (isRegular_succ hc).cof_ord
  -- κ.ord belongs to the set
  have hmem : κ.ord ∈ {γ : Ordinal.{0} | Order.IsSuccLimit γ ∧
      OMA.S_mo_501555.HasAlmostDisjointCofinal γ} := by
    refine ⟨Cardinal.isSuccLimit_ord hκ0.le, ?_⟩
    set T := Iio κ.ord with hT
    have hTc : Cardinal.mk T = Cardinal.lift.{1} κ := by rw [hT, card_Iio, card_ord]
    have hTinf : ℵ₀ ≤ Cardinal.mk T := by
      rw [hTc, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le]; exact hκ0.le
    have hTT : Cardinal.mk (T × T) = Cardinal.mk T := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hTinf]
    obtain ⟨e⟩ := Cardinal.eq.1 hTT
    classical
    refine ⟨fun i => {x | ∃ (h : i < κ.ord) (β : T), ((e (⟨i, h⟩, β) : T) : Ordinal.{0}) = x},
      ?_, ?_⟩
    · intro i hi
      refine ⟨?_, ?_⟩
      · rintro _ ⟨_, β, rfl⟩; exact (e _).2
      · intro β hβ
        by_contra hcon
        push Not at hcon
        have hinj : Function.Injective (fun β' : T =>
            (⟨((e (⟨i, hi⟩, β') : T) : Ordinal.{0}), hcon _ ⟨hi, β', rfl⟩⟩ : Iio β)) := by
          intro a b hab
          have hab' := congrArg Subtype.val hab
          simp only at hab'
          have := e.injective (Subtype.ext hab')
          simpa using this
        have h1 := Cardinal.mk_le_of_injective hinj
        rw [hTc, card_Iio, Cardinal.lift_le] at h1
        have h2 : β.card < κ := Cardinal.lt_ord.1 hβ
        exact absurd h1 (not_le.2 h2)
    · intro i j hij hj
      have hi : i < κ.ord := hij.trans hj
      refine ⟨0, ?_, ?_⟩
      · exact (Cardinal.isSuccLimit_ord hκ0.le).bot_lt
      · intro x ⟨hxi, hxj⟩
        obtain ⟨_, β, rfl⟩ := hxi
        obtain ⟨_, β', hβ'⟩ := hxj
        have := e.injective (Subtype.ext hβ')
        simp only [Prod.mk.injEq] at this
        exact absurd this.1 (ne_of_gt hij)
  set S := {γ : Ordinal.{0} | Order.IsSuccLimit γ ∧ OMA.S_mo_501555.HasAlmostDisjointCofinal γ}
  have hne : S.Nonempty := ⟨_, hmem⟩
  refine ⟨sInf S, ⟨csInf_mem hne, fun γ hγ => csInf_le' hγ⟩, ?_⟩
  obtain ⟨hlim, X, hX1, hX2⟩ := csInf_mem hne
  set α := sInf S
  have hle : α ≤ κ.ord := csInf_le' hmem
  by_contra hcof
  push Not at hcof
  have hlt : α < κ.ord := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · rw [h, hreg] at hcof; exact absurd hcof (not_le.2 hκ0)
  have hαc : α.card ≤ 2 ^ ℵ₀ := Order.lt_succ_iff.1 (Cardinal.lt_ord.1 hlt)
  obtain ⟨s, hs, hsc⟩ := Order.exists_cof_eq (Iio α)
  have hsc' : Cardinal.mk s ≤ ℵ₀ := by
    rw [hsc, Ordinal.cof_Iio, ← Ordinal.lift_cof, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le]
    exact hcof
  have hpick : ∀ i : Iio κ.ord, ∀ t : s, ∃ x ∈ X i.1, (t.1.1 : Ordinal.{0}) ≤ x :=
    fun i t => (hX1 i.1 i.2).2 t.1.1 t.1.2
  choose φ hφ1 hφ2 using hpick
  let Φ : Iio κ.ord → (s → Iio α) := fun i t => ⟨φ i t, (hX1 i.1 i.2).1 (hφ1 i t)⟩
  have hinj : Function.Injective Φ := by
    intro i j hij
    by_contra hne'
    have key2 : ∀ a b : Iio κ.ord, a.1 < b.1 → Φ a = Φ b → False := by
      intro a b hab hΦ
      obtain ⟨δ, hδ, hδb⟩ := hX2 a.1 b.1 hab b.2
      obtain ⟨t, ht, hts⟩ := hs ⟨δ, hδ⟩
      have e1 : φ a ⟨t, ht⟩ = φ b ⟨t, ht⟩ := by
        have := congrFun hΦ ⟨t, ht⟩
        simpa [Φ] using congrArg Subtype.val this
      have hx : φ a ⟨t, ht⟩ ∈ X a.1 ∩ X b.1 := ⟨hφ1 a _, e1 ▸ hφ1 b _⟩
      have h1 := hδb _ hx
      have h2 := hφ2 a ⟨t, ht⟩
      have h3 : δ ≤ t.1 := hts
      exact absurd (h3.trans h2) (not_le.2 h1)
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact key2 i j h hij
    · exact hne' (Subtype.ext h)
    · exact key2 j i h hij.symm
  have h1 := Cardinal.mk_le_of_injective hinj
  rw [← Cardinal.power_def, card_Iio, card_Iio, card_ord] at h1
  have h2 : Cardinal.lift.{1} α.card ^ Cardinal.mk s ≤ Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ ℵ₀) := by
    calc Cardinal.lift.{1} α.card ^ Cardinal.mk s ≤ Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ ℵ₀) ^ Cardinal.mk s :=
          Cardinal.power_le_power_right (Cardinal.lift_le.2 hαc)
      _ ≤ Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ ℵ₀) ^ ℵ₀ := by
          apply Cardinal.power_le_power_left _ hsc'
          simp only [Cardinal.lift_two_power, Cardinal.lift_aleph0]
          exact (Cardinal.cantor _).ne_bot
      _ = Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ ℵ₀) := by
          simp only [Cardinal.lift_two_power, Cardinal.lift_aleph0]
          rw [← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  have h3 := (h1.trans h2)
  rw [Cardinal.lift_le] at h3
  exact absurd h3 (not_le.2 hκ1)

end OMA.W234.P501

theorem OMA.solution : type_of% @OMA.S_mo_501555.main := OMA.W234.P501.key
