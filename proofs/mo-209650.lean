import OMAStatements.S_mo_209650
import Mathlib

namespace OMA_H_S
open OMA.S_mo_209650 Complex

lemma pne (p : ℕ) (hp : p.Prime) : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero

lemma shift (p : ℕ) (hp : p.Prime) (n m : ℤ) (α : ℂˣ) (s : ℂ) :
    unramEps p (n - m) α s =
        (α : ℂ) ^ m * (p : ℂ) ^ (-(m : ℂ) * (s - 1 / 2)) * unramEps p n α s := by
  unfold unramEps
  have h1 : (((n-m : ℤ)):ℂ) * (s - 1/2) = -(m:ℂ) * (s-1/2) + (n:ℂ)*(s-1/2) := by push_cast; ring
  have h2 : -(n-m) = m + -n := by ring
  rw [h1, h2, cpow_add _ _ (pne p hp), zpow_add₀ α.ne_zero]
  ring

lemma zero (p : ℕ) (α : ℂˣ) (s : ℂ) : unramEps p 0 α s = 1 := by
  simp [unramEps]

lemma dual (p : ℕ) (hp : p.Prime) (n : ℤ) (α : ℂˣ) (s : ℂ) :
    unramEps p n α s * unramEps p n α⁻¹ (1 - s) = 1 := by
  unfold unramEps
  rw [mul_mul_mul_comm, ← cpow_add _ _ (pne p hp), Units.val_inv_eq_inv_val, ← mul_zpow,
    mul_inv_cancel₀ α.ne_zero]
  have : (n:ℂ) * (s - 1/2) + (n:ℂ) * (1 - s - 1/2) = 0 := by ring
  rw [this]; simp

end OMA_H_S

open OMA.S_mo_209650 Complex OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_209650.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp n α s h1 h2
    refine ⟨?_, ?_⟩
    · rw [tsum_geometric_of_norm_lt_one h1]; rfl
    · simp_rw [pow_add]
      rw [tsum_mul_right, tsum_geometric_of_norm_lt_one h2]
      unfold localL unramEps
      rw [Units.val_inv_eq_inv_val]
      have : ((α:ℂ)⁻¹ * (p:ℂ) ^ (-(1 - s)))^n = (α:ℂ)^(-(n:ℤ)) * (p:ℂ)^((n:ℂ) * (-(1-s))) := by
        rw [mul_pow, cpow_nat_mul, zpow_neg, zpow_natCast, inv_pow]
      rw [this]
      have e : (p:ℂ) ^ ((((n:ℤ)):ℂ) * (s - 1/2)) = (p:ℂ)^((n:ℂ)/2) * (p:ℂ)^((n:ℂ) * (-(1-s))) := by
        rw [← cpow_add _ _ (pne p hp)]; congr 1; push_cast; ring
      rw [e]; ring
  · intro p hp n m α s
    have a : unramEps p (-1) α s = (p : ℂ) ^ (1 / 2 - s) * (α : ℂ) := by
      unfold unramEps; congr 1
      · congr 1; push_cast; ring
      · simp
    have b : unramEps p 1 α s = (p : ℂ) ^ (s - 1 / 2) * (α : ℂ)⁻¹ := by
      unfold unramEps; congr 1
      · congr 1; push_cast; ring
      · simp
    refine ⟨zero p α s, shift p hp n m α s, a, b, ?_, ?_⟩
    · unfold unramEps; congr 1
      · congr 1; push_cast; ring
      · simp
    · intro h
      constructor
      · unfold unramEps; simpa using h
      · have : unramEps p (-1) 1 s = ((p:ℂ)^(s-1/2))⁻¹ := by
          unfold unramEps
          rw [← cpow_neg]; simp
        rw [this]; exact fun c => h (inv_eq_one.1 c)
  · intro p hp n α s
    exact dual p hp n α s
  · intro p hp n m α₁ α₂ s
    refine ⟨?_, by simp [zero], ?_, ?_⟩
    · unfold unramEps
      rw [Units.val_mul, mul_zpow, mul_mul_mul_comm, ← cpow_add _ _ (pne p hp)]
      congr 2; ring
    · rw [shift p hp n m α₁, shift p hp n m α₂, Units.val_mul, mul_zpow]
      have : (p:ℂ) ^ (-(m:ℂ) * (2*s-1)) = (p:ℂ)^(-(m:ℂ)*(s-1/2)) * (p:ℂ)^(-(m:ℂ)*(s-1/2)) := by
        rw [← cpow_add _ _ (pne p hp)]; congr 1; ring
      rw [this]; ring
    · rw [mul_mul_mul_comm, dual p hp, dual p hp, one_mul]
  · intro p _ n χ hχ α ψ hψ a s
    have hp : p.Prime := Fact.out
    have g : gaussSum χ⁻¹ (ψ.mulShift a) = χ a * gaussSum χ⁻¹ ψ := by
      have := gaussSum_mulShift χ⁻¹ ψ a
      rw [← this, ← mul_assoc]
      have : χ a * χ⁻¹ a = 1 := by
        rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ a.ne_zero, map_one]
      rw [this, one_mul]
    refine ⟨by unfold ramEps; rw [g]; ring, ?_⟩
    have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.2 hχ
    have key : gaussSum χ⁻¹ ψ * gaussSum χ ψ = χ (-1) * p := by
      have h := gaussSum_mul_gaussSum_eq_card hχ' hψ
      rw [inv_inv, ZMod.card] at h
      have h2 : gaussSum χ ψ⁻¹ = χ (-1) * gaussSum χ ψ := by
        have e : ψ⁻¹ = ψ.mulShift ((-1 : (ZMod p)ˣ) : ZMod p) := by
          rw [Units.val_neg, Units.val_one, AddChar.inv_mulShift]
        have := gaussSum_mulShift χ ψ (-1 : (ZMod p)ˣ)
        rw [← e, Units.val_neg, Units.val_one] at this
        have s1 : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
        calc gaussSum χ ψ⁻¹ = (χ (-1) * χ (-1)) * gaussSum χ ψ⁻¹ := by rw [s1, one_mul]
          _ = χ (-1) * gaussSum χ ψ := by rw [mul_assoc, this]
      rw [h2] at h
      have s1 : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
      calc gaussSum χ⁻¹ ψ * gaussSum χ ψ
          = (χ (-1) * χ (-1)) * (gaussSum χ ψ * gaussSum χ⁻¹ ψ) := by rw [s1, one_mul, mul_comm]
        _ = χ (-1) * p := by
          rw [← h]; ring
    unfold ramEps
    rw [inv_inv, Units.val_inv_eq_inv_val]
    have c : (p : ℂ) ^ ((((1 + n : ℤ) : ℂ)) * (s - 1 / 2)) * (p : ℂ) ^ ((((1 + n : ℤ) : ℂ)) * (1 - s - 1 / 2)) = 1 := by
      rw [← cpow_add _ _ (pne p hp), ← cpow_zero (p:ℂ)]; congr 1; ring
    have d : (α:ℂ) ^ (-(1+n)) * (α:ℂ)⁻¹ ^ (-(1+n)) = 1 := by
      rw [← mul_zpow, mul_inv_cancel₀ α.ne_zero, one_zpow]
    have f : (p:ℂ) ^ (-(1/2:ℂ)) * (p:ℂ) ^ (-(1/2:ℂ)) * p = 1 := by
      have : (p:ℂ) ^ (-(1/2:ℂ)) * (p:ℂ) ^ (-(1/2:ℂ)) = (p:ℂ)⁻¹ := by
        rw [← cpow_add _ _ (pne p hp), ← cpow_neg_one]; congr 1; ring
      rw [this, inv_mul_cancel₀ (pne p hp)]
    calc _ = ((p : ℂ) ^ ((((1 + n : ℤ) : ℂ)) * (s - 1 / 2)) * (p : ℂ) ^ ((((1 + n : ℤ) : ℂ)) * (1 - s - 1 / 2)))
            * ((α:ℂ) ^ (-(1+n)) * (α:ℂ)⁻¹ ^ (-(1+n))) * ((p:ℂ) ^ (-(1/2:ℂ)) * (p:ℂ) ^ (-(1/2:ℂ)))
            * (gaussSum χ⁻¹ ψ * gaussSum χ ψ) := by ring
      _ = χ (-1) := by
        rw [c, d, key]; linear_combination (χ (-1)) * f
  · intro S hS n m ω s
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => shift p (hS p hp) _ _ _ _
