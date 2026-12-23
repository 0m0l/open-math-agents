import OMAStatements.S_mo_328436
import Mathlib

-- Problem: mo-328436
-- Upstream: https://mathoverflow.net/questions/328436
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_328436
open OMA.S_mo_328436

variable {M : Type*} [AddCommGroup M] (I : IntersectionLattice M)

lemma residual (K L H A B : M) (h : L = (2 : ℤ) • H)
    (a : L = A + (2 : ℤ) • B) :
    4 * (twoPaMinusTwo I K H - twoPaMinusTwo I K B) =
      I.dot A (L + (2 : ℤ) • B + (2 : ℤ) • K) := by
  rw [← sub_eq_iff_eq_add.mpr a, h]
  simp only [twoPaMinusTwo, map_add, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, I.symm B H]
  ring

lemma decomp (K B D : M) :
    twoPaMinusTwo I K (B + D) - twoPaMinusTwo I K B =
      twoPaMinusTwo I K D + 2 * I.dot B D := by
  simp only [twoPaMinusTwo, map_add, LinearMap.add_apply, I.symm D B]
  ring

lemma positive (H B D : M) (hi : HasHodgeIndex I H) (h : H = B + D)
    (b : 0 < I.dot H B) (d : 0 < I.dot H D) (p : 0 ≤ I.dot B D) :
    1 ≤ I.dot B D := by
  by_contra! hn
  have z : I.dot B D = 0 := by omega
  have bb : 0 < I.dot B B := by
    simpa only [h, map_add, LinearMap.add_apply, I.symm D B, z, add_zero] using b
  have dd : 0 < I.dot D D := by
    simpa only [h, map_add, LinearMap.add_apply, z, zero_add] using d
  have q := hi.2 (I.dot H D • B - I.dot H B • D) (by
    simp only [map_sub, map_smul, smul_eq_mul]
    ring)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, I.symm D B, z, mul_zero, sub_zero, zero_sub, mul_neg, sub_neg_eq_add] at q
  exact (not_lt_of_ge q) (by positivity)

end OMA.Aux_mo_328436

open OMA.S_mo_328436 OMA.Aux_mo_328436

theorem OMA.solution : type_of% @OMA.S_mo_328436.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro M inst I K L H A B D
    dsimp only
    refine ⟨?_, ?_, residual I (K + L) L H A B, ?_⟩
    · simp only [twoPaMinusTwo, map_add]
      ring
    · intro h
      rw [h]
      simp only [twoPaMinusTwo, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    · rintro rfl
      exact decomp I (K + L) B D
  · intro M inst I K H B D hi h b d p
    have q := positive I H B D hi h b d p
    have t := decomp I K B D
    rw [← h] at t
    exact ⟨q, by omega, by omega⟩
  · intro M inst I K L H A B h a l b k
    have t := residual I K L H A B h a
    simp only [map_add, map_smul, smul_eq_mul] at t
    omega
  · refine ⟨⟨by decide, ?_⟩, rfl, by decide, rfl, rfl⟩
    intro x hx
    change 2 * x = 0 at hx
    have : x = 0 := by omega
    subst x
    exact le_rfl
  · intro M inst I H C R d e hd he
    dsimp only
    have s := congrArg (fun x => I.dot x H) he
    have c := congrArg (I.dot C) he
    have r := congrArg (I.dot R) he
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hd, I.symm R C] at s c r
    constructor
    · exact s.trans (mul_comm _ _)
    · simp only [twoPaMinusTwo, map_add, map_smul, smul_eq_mul]
      linear_combination c - r
  · let H : Fin 7 → ℤ := fun i => if i = 0 then 3 else -1
    let C : Fin 7 → ℤ := fun i => if i = 1 ∨ i = 2 then 1 else 0
    refine ⟨H, C, (2 : ℤ) • H - C, rfl, ?_, rfl, rfl, rfl, rfl⟩
    exact add_sub_cancel _ _
