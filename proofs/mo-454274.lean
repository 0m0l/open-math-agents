import OMAStatements.S_mo_454274
import Mathlib.GroupTheory.OrderOfElement

open OMA.S_mo_454274

theorem OMA.solution : type_of% @OMA.S_mo_454274.main := by
  intro H _ S D hfinite hnontrivial hSD hdiv
  letI : Finite S := hfinite
  letI : Nontrivial S := hnontrivial
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  have hcard : Nat.card S ≠ 0 := Nat.ne_of_gt Nat.card_pos
  obtain ⟨d, _, hd⟩ := hdiv s.val (hSD s.property) (Nat.card S) hcard
  constructor
  · rintro ⟨r, hr⟩
    apply hs
    calc
      s = r s.val := (hr s).symm
      _ = r (Nat.card S • d) := congrArg r hd.symm
      _ = Nat.card S • r d := map_nsmul r _ d
      _ = 0 := card_nsmul_eq_zero'
  · rintro ⟨K, hinf, hsup⟩
    have hdmem : d ∈ S ⊔ K := by
      rw [hsup]
      exact AddSubgroup.mem_top d
    obtain ⟨a, b, hab⟩ := AddSubgroup.mem_sup'.mp hdmem
    have ha : Nat.card S • (a : H) = 0 :=
      congrArg S.subtype (card_nsmul_eq_zero' (x := a))
    have hk : s.val ∈ K := by
      rw [← hd, ← hab]
      simpa only [smul_add, ha, zero_add] using K.nsmul_mem b.property (Nat.card S)
    have hbot : s.val ∈ (⊥ : AddSubgroup H) := hinf ▸ ⟨s.property, hk⟩
    exact hs (Subtype.ext (AddSubgroup.mem_bot.mp hbot))
