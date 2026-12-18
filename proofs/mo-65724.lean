import OMAStatements.S_mo_65724
import Mathlib.GroupTheory.IndexNormal

open OMA.S_mo_65724

theorem OMA.solution : type_of% @OMA.S_mo_65724.main := by
  classical
  intro G _ H hH
  have hN : H.Normal := H.normal_of_index_eq_two hH
  refine ⟨hN, ?_⟩
  have hcard_nat : Nat.card (G ⧸ H) = 2 := hH
  have hfin : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hcard : Fintype.card (G ⧸ H) = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard_nat]
  have hmul_mem : ∀ a b : G, a ∉ H → b ∉ H → a * b ∈ H := by
    intro a b ha hb
    let q : G →* G ⧸ H := QuotientGroup.mk' H
    have hqa : q a ≠ 1 := by
      intro h
      exact ha ((QuotientGroup.eq_one_iff a).1 h)
    have hqb : q b ≠ 1 := by
      intro h
      exact hb ((QuotientGroup.eq_one_iff b).1 h)
    have hpair : ({1, q a} : Finset (G ⧸ H)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair (Ne.symm hqa), hcard]
    have hqba : q b = q a := by
      have hmem : q b ∈ ({1, q a} : Finset (G ⧸ H)) := hpair ▸ Finset.mem_univ (q b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hqb
    have hsq : q a * q a = 1 := by
      by_contra hne
      have hmem : q a * q a ∈ ({1, q a} : Finset (G ⧸ H)) := hpair ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have heq : q a * q a = q a := hmem.resolve_left hne
      exact hqa (mul_left_cancel (heq.trans (mul_one (q a)).symm))
    have hqab : q (a * b) = 1 := by
      rw [map_mul, hqba, hsq]
    exact (QuotientGroup.eq_one_iff (a * b)).1 hqab
  refine ⟨{ toFun := fun g => if g ∈ H then 1 else -1
            map_one' := by simp
            map_mul' := fun a b => by
              by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
              · simp [ha, hb, H.mul_mem ha hb]
              · have hab : a * b ∉ H := fun h => hb (by simpa using H.mul_mem (H.inv_mem ha) h)
                simp [ha, hb, hab]
              · have hab : a * b ∉ H := fun h => ha (by simpa using H.mul_mem h (H.inv_mem hb))
                simp [ha, hb, hab]
              · simp [ha, hb, hmul_mem a b ha hb] }, ?_⟩
  intro g
  constructor <;> intro hg <;> simp [hg]
