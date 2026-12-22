import OMAStatements.S_mo_282761
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

open PowerSeries OMA.S_mo_282761

namespace Cartier

variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

lemma uv (g : PowerSeries R) : UpOp p (VpOp p g) = g := by
  ext n
  simp [UpOp, VpOp, Nat.mul_div_cancel_left _ hp.out.pos]

lemma ve (g : PowerSeries R) : VpOp p g = expand p hp.out.ne_zero g := by
  ext n
  by_cases h : p ∣ n
  · obtain ⟨m, rfl⟩ := h
    simp [VpOp, coeff_expand_mul, Nat.mul_div_cancel_left _ hp.out.pos]
  · simp [VpOp, h, coeff_expand_of_not_dvd _ _ _ h]

lemma proj (f g : PowerSeries R) : UpOp p (VpOp p g * f) = g * UpOp p f := by
  rw [ve]
  ext n
  simp only [UpOp, coeff_mk]
  induction n generalizing g with
  | zero =>
    rw [Nat.mul_zero, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      map_mul, map_mul, constantCoeff_expand, ← coeff_zero_eq_constantCoeff_apply (mk _), coeff_mk,
      Nat.mul_zero, coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    rw [eq_shift_mul_X_add_const g, map_add, map_mul (expand p hp.out.ne_zero), expand_X, expand_C,
      add_mul, add_mul, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_mk,
      mul_right_comm _ (X ^ p), mul_right_comm _ X, Nat.mul_succ,
      coeff_mul_X_pow, coeff_succ_mul_X, ih]

lemma vp (g : PowerSeries (ZMod p)) : VpOp p g = g ^ p := by
  letI : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom C_injective p
  rw [ve]
  ext n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    rw [eq_shift_mul_X_add_const g, map_add, map_mul (expand p hp.out.ne_zero), expand_X, expand_C,
      add_pow_char, mul_pow, ← map_pow, ZMod.pow_card, map_add, map_add,
      coeff_mul_X_pow', coeff_mul_X_pow']
    split
    · rw [ih _ (Nat.sub_lt (by have := hp.out.pos; omega) hp.out.pos)]
    · rfl

lemma theta (h : PowerSeries R) (n : ℕ) :
    coeff n (X * derivative R h) = (n : R) * coeff n h := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [coeff_succ_X_mul, coeff_derivative, mul_comm]

lemma commute (h : PowerSeries R) :
    UpOp p (X * derivative R h) = C (p : R) * (X * derivative R (UpOp p h)) := by
  ext n
  simp only [UpOp, coeff_mk, coeff_C_mul, theta, Nat.cast_mul, mul_assoc]

lemma decomp (f : PowerSeries (ZMod p)) :
    ∃ h, f = (UpOp p f) ^ p + X * derivative (ZMod p) h := by
  refine ⟨mk fun n => coeff n f / (n : ZMod p), ?_⟩
  rw [← vp]
  ext n
  simp only [map_add, theta, VpOp, UpOp, coeff_mk]
  by_cases hn : p ∣ n
  · rw [if_pos hn, Nat.mul_div_cancel' hn, (CharP.cast_eq_zero_iff (ZMod p) p n).mpr hn,
      zero_mul, add_zero]
  · have h : (n : ZMod p) ≠ 0 := mt (CharP.cast_eq_zero_iff (ZMod p) p n).mp hn
    rw [if_neg hn, zero_add, mul_div_cancel₀ _ h]

lemma reduceU (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (UpOp p f) =
      UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f) := by
  ext n
  simp [UpOp, coeff_map]

lemma reduceT (k : ℕ) (hk : 2 ≤ k) (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (HeckeTp p k f) =
      UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f) := by
  rw [HeckeTp, map_add, reduceU, map_mul, map_C, map_pow, map_natCast,
    ZMod.natCast_self, zero_pow (show k - 1 ≠ 0 by omega), map_zero, zero_mul, add_zero]

lemma uadd (f g : PowerSeries R) : UpOp p (f + g) = UpOp p f + UpOp p g := by
  ext n
  simp [UpOp]

lemma usub (f g : PowerSeries R) : UpOp p (f - g) = UpOp p f - UpOp p g := by
  ext n
  simp [UpOp]

lemma uc (a : R) (f : PowerSeries R) : UpOp p (C a * f) = C a * UpOp p f := by
  ext n
  simp [UpOp, coeff_C_mul]

end Cartier

open Cartier

theorem OMA.solution : type_of% @OMA.S_mo_282761.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨vp p, ?_, ?_, decomp p, ?_⟩
    · intro f g
      rw [← vp, proj]
    · intro h
      rw [commute, ZMod.natCast_self, map_zero, zero_mul]
    · intro Ψ hadd hpow hzero f
      obtain ⟨h, he⟩ := decomp p f
      exact (congrArg Ψ he).trans (by rw [hadd, hpow, hzero, add_zero])
  · intro p hp
    refine ⟨reduceU p, fun R _ f g => ⟨proj p f g, uv p g⟩,
      fun R _ h => commute p h, reduceT p 2 le_rfl, ?_⟩
    intro he
    have e := congrArg (coeff p) he
    rw [HeckeTp, map_add, coeff_C_mul, add_eq_left] at e
    simp [VpOp, Nat.div_self hp.out.pos, hp.out.ne_zero] at e
  · intro p hp k hk
    refine ⟨reduceT p k hk, ?_, ?_⟩
    · intro R _ a f he
      unfold HeckeTp at he
      have e := congrArg (UpOp p) he
      rw [uadd, uc, uv, uc] at e
      refine ⟨?_, ?_, ?_⟩
      · linear_combination e
      · rw [uv]
        linear_combination he
      · intro α β ha hb
        rw [← ha, ← hb, map_add, map_mul] at he
        rw [usub, uc, uv]
        linear_combination he
    · intro a f he
      rw [← reduceT p k hk, he, map_mul, map_C, Int.coe_castRingHom]
