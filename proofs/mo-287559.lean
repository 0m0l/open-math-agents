import OMAStatements.S_mo_287559
import Mathlib

-- Problem: mo-287559
-- Upstream: https://mathoverflow.net/questions/287559
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_287559
open Subgroup Finset MulAction

lemma bound (G : Type) [Group G] [Finite G] (t : G) (ht : t * t = 1)
    (h : 2 * Nat.card (centralizer ({t} : Set G)) ≤ Nat.card G) :
    ∃ x : G, x ≠ 1 ∧ (centralizer ({x} : Set G)).index <
      2 * Nat.card (centralizer ({t} : Set G)) ^ 2 := by
  classical
  let _ := Fintype.ofFinite G
  let S := (orbit (ConjAct G) t).toFinset
  let n := Nat.card (centralizer ({t} : Set G))
  have hn : 0 < n := Nat.card_pos
  have hc : S.card * n = Nat.card G := by
    unfold S n
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card,
      nat_card_centralizer_nat_card_stabilizer,
      Nat.card_congr (orbitEquivQuotientStabilizer (ConjAct G) t)]
    exact (stabilizer (ConjAct G) t).index_mul_card
  have hs : 2 ≤ S.card := Nat.le_of_mul_le_mul_right (hc.symm ▸ h) hn
  have invs : ∀ a ∈ S, a⁻¹ = a := by
    intro a ha
    obtain ⟨g, rfl⟩ := Set.mem_toFinset.mp ha
    apply inv_eq_of_mul_eq_one_right
    rw [← smul_mul', ht, smul_one]
  let f := fun p : G × G => p.1 * p.2
  have maps : ∀ p ∈ S.offDiag, f p ∈ univ.erase 1 := by
    intro p hp
    obtain ⟨ha, _, hab⟩ := mem_offDiag.mp hp
    exact mem_erase.mpr ⟨fun e => hab ((invs _ ha).symm.trans
      (inv_eq_of_mul_eq_one_right e)), mem_univ _⟩
  have big : (univ.erase (1 : G)).card • Nat.card G <
      ∑ _p ∈ S.offDiag, 2 * n ^ 2 := by
    rw [smul_eq_mul, sum_const, smul_eq_mul, offDiag_card]
    have lt : (univ.erase (1 : G)).card < Nat.card G := by
      rw [Nat.card_eq_fintype_card, ← card_univ]
      exact card_erase_lt_of_mem (mem_univ _)
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt Nat.card_pos)
    rw [← hc, show S.card * n * (S.card * n) = S.card * S.card * n ^ 2 by ring,
      ← mul_assoc]
    apply Nat.mul_le_mul_right
    have := Nat.mul_le_mul_right S.card hs
    omega
  obtain ⟨x, hx, large⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum maps big
  rw [sum_const, smul_eq_mul] at large
  let F := S.offDiag.filter fun p => f p = x
  have pos : 0 < F.card := Nat.pos_of_ne_zero fun e => by
    change Nat.card G < F.card * _ at large
    rw [e, zero_mul] at large
    omega
  obtain ⟨q, hq⟩ := card_pos.mp pos
  have rev : ∀ p ∈ F, p.1 * x = x⁻¹ * p.1 := by
    intro p hp
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    obtain ⟨ha, hb, _⟩ := mem_offDiag.mp hp'
    rw [← he]
    unfold f
    rw [mul_inv_rev, invs _ ha, invs _ hb, mul_assoc p.2,
      ← mul_assoc p.1]
    have aa := inv_mul_cancel p.1
    rw [invs _ ha] at aa
    rw [aa, one_mul, mul_one]
  let C := centralizer ({x} : Set G)
  have small : F.card ≤ Nat.card C := by
    change F.card ≤ Nat.card ↥(C : Set G)
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (C : Set G)]
    apply card_le_card_of_injOn (fun p => q.1⁻¹ * p.1)
    · intro p hp
      change _ ∈ (C : Set G).toFinset
      rw [Set.mem_toFinset]
      apply mem_centralizer_singleton_iff.mpr
      rw [mul_assoc, rev p hp, ← mul_assoc, inv_mul_eq_iff_eq_mul.mpr
        (show x⁻¹ = q.1 * (x * q.1⁻¹) by rw [← mul_assoc, rev q hq, mul_assoc, mul_inv_cancel, mul_one]),
        mul_assoc]
    · intro a ha b hb e
      have eq : a.1 = b.1 := mul_left_cancel e
      have ab : a.1 * a.2 = b.1 * b.2 :=
        (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      rw [eq] at ab
      exact Prod.ext eq (mul_left_cancel ab)
  refine ⟨x, (mem_erase.mp hx).1, ?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := Nat.card C)
  rw [mul_comm (Nat.card C) C.index, C.index_mul_card]
  exact large.trans_le (Nat.mul_le_mul_right _ small)

end OMA.Aux_mo_287559

open Subgroup MulAction in
theorem OMA.solution : type_of% @OMA.S_mo_287559.main := by
  constructor
  · intro G _ _ t ht _ _ h
    exact OMA.Aux_mo_287559.bound G t ht h
  · intro G _ _ _ t ht _
    let n := Nat.card (centralizer ({t} : Set G))
    have hn : 0 < n := Nat.card_pos
    have easy : Nat.card G ≤ 2 * n → Nat.card G ≤ (2 * n ^ 2).factorial := by
      intro h
      exact h.trans (le_trans (by nlinarith : 2 * n ≤ 2 * n ^ 2) (Nat.self_le_factorial _))
    rcases le_total (Nat.card G) (2 * n) with h | h
    · exact easy h
    obtain ⟨x, hx, hi⟩ := OMA.Aux_mo_287559.bound G t ht h
    let H := centralizer ({x} : Set G)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore inferInstance with hb | hw
    · have hd : H.normalCore.index ∣ H.index.factorial := by
        rw [normalCore_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
        exact card_subgroup_dvd_card (toPermHom G (G ⧸ H)).range
      rw [hb, index_bot] at hd
      exact (Nat.le_of_dvd (Nat.factorial_pos _) hd).trans (Nat.factorial_le hi.le)
    · have hz : x ∈ center G := by
        apply mem_center_iff.mpr
        intro g
        exact mem_centralizer_singleton_iff.mp
          (H.normalCore_le (show g ∈ H.normalCore by rw [hw]; trivial))
      have hc : center G = ⊤ :=
        (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G) inferInstance).resolve_left
          (fun e => hx (mem_bot.mp (e ▸ hz)))
      have ht' : centralizer ({t} : Set G) = ⊤ := by
        apply top_unique
        intro g _
        exact mem_centralizer_singleton_iff.mpr
          ((mem_center_iff.mp (show t ∈ center G by rw [hc]; trivial)) g)
      apply easy
      unfold n
      rw [ht', card_top]
      omega
