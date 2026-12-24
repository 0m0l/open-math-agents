import OMAStatements.S_mo_30023

open OMA.S_mo_30023
open ZFSet Cardinal

namespace OMA.P_mo_30023

universe u

lemma equip_iff {z y : ZFSet} : Equipotent z y ↔ z.card = y.card := by
  rw [Equipotent, ← Cardinal.eq, ZFSet.cardinalMk_coe_sort,
    ZFSet.cardinalMk_coe_sort, Cardinal.lift_inj]

lemma upgrade (a b : Bool × Bool × Bool × Bool) (ha : Variant.{u} a) : Variant.{u} b := by
  classical
  rcases a with ⟨a₁,a₂,a₃,a₄⟩
  rcases b with ⟨b₁,b₂,b₃,b₄⟩
  intro x
  obtain ⟨o, hx⟩ := ZFSet.exists_mem_vonNeumann x
  let T := ZFSet.vonNeumann o
  have ht : T.IsTransitive := ZFSet.isTransitive_vonNeumann o
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ := ha T.powerset
  have hpbound : ∀ z ∈ y, ∃ w ∈ y, z.powerset ⊆ w := by
    cases a₃
    · exact h₃
    · intro z hz
      exact ⟨z.powerset, h₃ z hz, le_rfl⟩
  have hp : ∀ z ∈ y, z.powerset ⊆ y := by
    intro z hz
    cases a₂
    · obtain ⟨w, hw, hzw⟩ := hpbound z hz
      exact le_trans hzw (h₂ w hw)
    · intro t ht
      exact h₂ z hz t (ZFSet.mem_powerset.mp ht)
  have hT : T ⊆ y := by
    intro z hz
    have hzT := ht z hz
    have hTp : T ⊆ T.powerset := ht.subset_powerset
    cases a₁
    · exact h₁ (hTp hz)
    · exact hp T.powerset h₁ (ZFSet.mem_powerset.mpr (le_trans hzT hTp))
  have hsmall : ∀ z ∈ y, z.card < y.card := by
    intro z hz
    have hc := ZFSet.card_mono (hp z hz)
    rw [ZFSet.card_powerset] at hc
    exact (Cardinal.cantor _).trans_le hc
  have hpsmall : ∀ z ∈ y, z.powerset.card < y.card := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := hpbound z hz
    exact (ZFSet.card_mono hzw).trans_lt (hsmall w hw)
  have hclose : ∀ z ⊆ y, z.card < y.card → z ∈ y := by
    intro z hz hc
    cases a₄
    · apply h₄ z hz
      rintro ⟨t, ht, he⟩
      exact (not_le_of_gt hc) ((equip_iff.mp he).symm ▸ ZFSet.card_mono ht)
    · exact h₄ z hz (fun he => hc.ne (equip_iff.mp he))
  let v := y.sep (fun z => ∃ t : ZFSet, t.IsTransitive ∧ t ⊆ y ∧ z ∈ t)
  have hvsub : v ⊆ y := ZFSet.sep_subset
  have hvtrans : v.IsTransitive := by
    intro z hz s hs
    obtain ⟨_, t, ht, hty, hzt⟩ := ZFSet.mem_sep.mp hz
    have hst := ht z hzt hs
    exact ZFSet.mem_sep.mpr ⟨hty hst, t, ht, hty, hst⟩
  have hvclose : ∀ z ⊆ v, z.card < y.card → z ∈ v := by
    intro z hz hc
    have hzy := hclose z (le_trans hz hvsub) hc
    have htrans : (insert z v).IsTransitive := by
      intro t ht s hs
      rcases ZFSet.mem_insert_iff.mp ht with rfl | ht
      · exact ZFSet.mem_insert_of_mem _ (hz hs)
      · exact ZFSet.mem_insert_of_mem _ (hvtrans t ht hs)
    have hsub : insert z v ⊆ y := by
      intro t ht
      rcases ZFSet.mem_insert_iff.mp ht with rfl | ht
      · exact hzy
      · exact hvsub ht
    exact ZFSet.mem_sep.mpr ⟨hzy, insert z v, htrans, hsub, ZFSet.mem_insert _ _⟩
  have hcard : v.card = y.card := by
    apply le_antisymm (ZFSet.card_mono hvsub)
    by_contra! hc
    exact ZFSet.mem_irrefl v (hvclose v le_rfl hc)
  have hxv : x ∈ v := ZFSet.mem_sep.mpr ⟨hT hx, T, ht, hT, hx⟩
  have hsubclose : ∀ z ∈ v, ∀ t ⊆ z, t ∈ v := by
    intro z hz t ht
    exact hvclose t (le_trans ht (hvtrans z hz))
      ((ZFSet.card_mono ht).trans_lt (hsmall z (hvsub hz)))
  have hpclose : ∀ z ∈ v, z.powerset ∈ v := by
    intro z hz
    apply hvclose z.powerset _ (hpsmall z (hvsub hz))
    intro t ht
    exact hsubclose z hz t (ZFSet.mem_powerset.mp ht)
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · cases b₁
    · exact hvtrans x hxv
    · exact hxv
  · cases b₂
    · exact hvtrans
    · exact hsubclose
  · cases b₃
    · intro z hz
      exact ⟨z.powerset, hpclose z hz, le_rfl⟩
    · exact hpclose
  · cases b₄
    · intro z hz hn
      apply hvclose z hz
      rw [← hcard]
      exact lt_of_le_of_ne (ZFSet.card_mono hz)
        (fun he => hn ⟨z, le_rfl, equip_iff.mpr he⟩)
    · intro z hz hn
      apply hvclose z hz
      rw [← hcard]
      exact lt_of_le_of_ne (ZFSet.card_mono hz) (fun he => hn (equip_iff.mpr he))

end OMA.P_mo_30023

theorem OMA.solution : type_of% @OMA.S_mo_30023.main := by
  intro a b
  exact ⟨OMA.P_mo_30023.upgrade a b, OMA.P_mo_30023.upgrade b a⟩
