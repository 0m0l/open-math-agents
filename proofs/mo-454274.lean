import OMAStatements.S_mo_454274
import Mathlib.GroupTheory.OrderOfElement

theorem OMA.solution : type_of% @OMA.S_mo_454274.main := by
  intro H _ S D hfin hnt hSD hdiv
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨d, _, hd⟩ := hdiv s.val (hSD s.property) (Nat.card S) Nat.card_pos.ne'
  constructor
  · rintro ⟨r, hr⟩
    apply hs
    rw [← hr s, ← hd, map_nsmul, card_nsmul_eq_zero']
  · rintro ⟨K, hinf, hsup⟩
    have hm : d ∈ S ⊔ K := by rw [hsup]; exact AddSubgroup.mem_top d
    obtain ⟨a, b, hab⟩ := AddSubgroup.mem_sup'.mp hm
    have ha : Nat.card S • a.val = (0 : H) :=
      congrArg Subtype.val (show Nat.card S • a = 0 from card_nsmul_eq_zero')
    rw [← hab, smul_add, ha, zero_add] at hd
    have hk : s.val ∈ K := hd ▸ K.nsmul_mem b.property (Nat.card S)
    have hi : s.val ∈ S ⊓ K := ⟨s.property, hk⟩
    rw [hinf] at hi
    exact hs (Subtype.ext (AddSubgroup.mem_bot.mp hi))
