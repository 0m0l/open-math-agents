import OMAStatements.S_mo_383627
import Mathlib

import Mathlib

theorem OMA.S_mo_383627.aux (c : Fin 4) :
    Fintype.card {w : Fin 4 → Fin 4 // (∃ i, w i ≠ c) ∧ 2 ∣ (Finset.univ.filter (fun i => w i ≠ c)).card} = 135 := by
  revert c; decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_383627.main := by
  intro F _ _ _ hF
  have hp : CharP F 2 := by
    obtain ⟨p, hp⟩ := CharP.exists F
    haveI := hp
    have hpr : p.Prime := CharP.char_is_prime F p
    haveI := Fact.mk hpr
    obtain ⟨n, _, hcard⟩ := FiniteField.card F p
    have : p ^ (n:ℕ) = 2 ^ 2 := by rw [← hcard, hF]; norm_num
    have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1
      (hpr.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by rw [← this]; exact dvd_pow_self p n.pos.ne'))
    subst this; exact hp
  have key : ∀ x : F, x * x ^ 2 = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with h
    · simp [h]
    · have := FiniteField.pow_card_sub_one_eq_one x h
      rw [hF] at this
      calc x * x ^ 2 = x ^ (4 - 1) := by ring
        _ = 1 := this
  have hsum : ∀ v : Fin 4 → F, (∑ i, v i * v i ^ 2 = 0) ↔
      2 ∣ (Finset.univ.filter (fun i => v i ≠ 0)).card := by
    intro v
    rw [← CharP.cast_eq_zero_iff F 2]
    simp only [key]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  let e : F ≃ Fin 4 := Fintype.equivFinOfCardEq hF
  show _ = 135
  rw [← OMA.S_mo_383627.aux (e 0)]
  apply Fintype.card_congr
  refine (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl (Fin 4)) e) ?_)
  intro v
  simp only [hsum, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp, Equiv.refl_symm, ne_eq]
  simp only [id, EmbeddingLike.apply_eq_iff_eq, Function.ne_iff, Pi.zero_apply]
