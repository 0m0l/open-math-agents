import OMAStatements.S_mo_478653

open OMA.S_mo_478653
open scoped BigOperators

namespace OMA.X_mo_478653

lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  fin_cases a <;> fin_cases b <;> decide

lemma linear_sum {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (b : V →ₗ[ZMod 2] ZMod 2) :
    (∑ y : V, sign (b y)) = if ∀ y : V, b y = 0 then (Fintype.card V : ℤ) else 0 := by
  classical
  split
  · rename_i h
    simp [h, sign]
  · rename_i h
    push Not at h
    obtain ⟨z, hz⟩ := h
    have hneg : (∑ y : V, sign (b y)) = -(∑ y : V, sign (b y)) := by
      calc
        (∑ y : V, sign (b y)) = ∑ y : V, sign (b (y + z)) := by
          exact (Equiv.sum_comp (Equiv.addRight z) (fun y => sign (b y))).symm
        _ = -(∑ y : V, sign (b y)) := by
          have hz' : sign (b z) = -1 := if_neg hz
          simp only [map_add, sign_add, hz', mul_neg_one, Finset.sum_neg_distrib]
    linarith

lemma square_sum {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (q : QuadraticForm (ZMod 2) V) :
    (∑ x : V, sign (q x)) ^ 2 =
      (Fintype.card V : ℤ) * ∑ x : V, if ∀ y : V, q.polarBilin x y = 0 then sign (q x) else 0 := by
  classical
  have hpolar (x y : V) : q (x + y) + q y = q x + q.polarBilin x y := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    have h : (2 : ZMod 2) * q y = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
    linear_combination h
  calc
    (∑ x : V, sign (q x)) ^ 2 = ∑ y : V, ∑ x : V, sign (q x + q y) := by
      simp only [pow_two, Finset.mul_sum, sign_add, mul_comm]
    _ = ∑ y : V, ∑ x : V, sign (q (x + y) + q y) := by
      apply Finset.sum_congr rfl
      intro y _
      exact (Equiv.sum_comp (Equiv.addRight y) (fun x => sign (q x + q y))).symm
    _ = ∑ x : V, ∑ y : V, sign (q x) * sign (q.polarBilin x y) := by
      simp only [hpolar, sign_add]
      exact Finset.sum_comm
    _ = _ := by
      simp only [← Finset.mul_sum, linear_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      split <;> simp [*, mul_comm]

end OMA.X_mo_478653

theorem OMA.solution : type_of% @OMA.S_mo_478653.main := by
  intro n S q
  letI := Fintype.ofFinite S
  simpa only [quadraticSum, radicalSum, Nat.card_eq_fintype_card] using
    OMA.X_mo_478653.square_sum (q.comp S.subtype)
