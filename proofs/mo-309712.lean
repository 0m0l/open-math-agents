import OMAStatements.S_mo_309712
import Mathlib

/-!
# Proof of mo-309712: Semiring-valued valuations

Shows that `NNReal`-valued semiring valuations correspond to normalized `AbsoluteValue`s,
and constructs the tropical `CommSemiring` structure `(max, *)` on any
`LinearOrderedCommGroupWithZero` proving the correspondence with `Valuation` and the
ultrametric equality when `v x ≠ v y`.
-/

namespace OMA.P_mo_309712

open OMA.S_mo_309712

universe u w

theorem main_proof :
    (∀ (R : Type u) [Ring R] (v : R → NNReal),
      IsSemival v ↔ ∃ a : AbsoluteValue R NNReal, a 1 = 1 ∧ ∀ x, a x = v x) ∧
    (∀ (G : Type w) [LinearOrderedCommGroupWithZero G], ∃ s : CommSemiring G,
      (∀ x y : G, s.add x y = max x y) ∧ (∀ x y : G, s.mul x y = x * y) ∧
      s.zero = (0 : G) ∧ s.one = (1 : G) ∧ @IsOrderedRing G s.toSemiring _ ∧
      ∀ (R : Type u) [Ring R] (v : R → G),
        (@IsSemival R G _ s _ v ↔ ∃ a : Valuation R G, (∀ x, a x = v x) ∧ ∀ x, a x = 0 ↔ x = 0) ∧
        (@IsSemival R G _ s _ v → ∀ x y, v x ≠ v y → v (x + y) = max (v x) (v y))) := by
  constructor
  · intro R _ v
    constructor
    · rintro ⟨h1, hmul, h0, hadd⟩
      refine ⟨{ toFun := v
                map_mul' := hmul
                nonneg' := fun _ => zero_le
                eq_zero' := fun x => h0 x
                add_le' := hadd }, h1, fun _ => rfl⟩
    · rintro ⟨a, ha1, ha⟩
      have hv : v = a := funext fun x => (ha x).symm
      subst hv
      exact ⟨ha1, a.map_mul, fun x => a.eq_zero, a.add_le⟩
  · intro G _
    let s : CommSemiring G :=
      letI : Add G := ⟨max⟩
      { add := max
        add_assoc := max_assoc
        zero := 0
        zero_add := fun x => max_eq_right zero_le
        add_zero := fun x => max_eq_left zero_le
        nsmul := nsmulRec
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        add_comm := max_comm
        mul := (· * ·)
        left_distrib := fun a b c => by
          change a * max b c = max (a * b) (a * c)
          rcases le_total b c with hbc | hcb
          · have hm : a * b ≤ a * c := by gcongr
            rw [max_eq_right hbc, max_eq_right hm]
          · have hm : a * c ≤ a * b := by gcongr
            rw [max_eq_left hcb, max_eq_left hm]
        right_distrib := fun a b c => by
          change max a b * c = max (a * c) (b * c)
          rcases le_total a b with hab | hba
          · have hm : a * c ≤ b * c := by gcongr
            rw [max_eq_right hab, max_eq_right hm]
          · have hm : b * c ≤ a * c := by gcongr
            rw [max_eq_left hba, max_eq_left hm]
        zero_mul := zero_mul
        mul_zero := mul_zero
        mul_assoc := mul_assoc
        one := 1
        one_mul := one_mul
        mul_one := mul_one
        npow := npowRec
        npow_zero := fun _ => rfl
        npow_succ := fun _ _ => rfl
        mul_comm := mul_comm }
    have hs_add : ∀ x y : G, s.add x y = max x y := fun _ _ => rfl
    have hs_mul : ∀ x y : G, s.mul x y = x * y := fun _ _ => rfl
    have hord : @IsOrderedRing G s.toSemiring _ :=
      { add_le_add_left := fun _ _ h c => max_le_max_right c h
        zero_le_one := zero_le
        mul_le_mul_of_nonneg_left := fun a _ b c h => by
          change a * b ≤ a * c
          gcongr
        mul_le_mul_of_nonneg_right := fun c _ a b h => by
          change a * c ≤ b * c
          gcongr }
    refine ⟨s, hs_add, hs_mul, rfl, rfl, hord, ?_⟩
    intro R _ v
    constructor
    · constructor
      · rintro ⟨h1, hmul, h0, hadd⟩
        refine ⟨{ toFun := v
                  map_zero' := (h0 0).mpr rfl
                  map_one' := h1
                  map_mul' := hmul
                  map_add_le_max' := fun x y => by
                    have h := hadd x y
                    change v (x + y) ≤ max (v x) (v y) at h
                    exact h },
                fun _ => rfl, h0⟩
      · rintro ⟨a, ha, h0⟩
        have hv : v = a := funext fun x => (ha x).symm
        subst hv
        refine ⟨a.map_one, a.map_mul, h0, fun x y => ?_⟩
        change a (x + y) ≤ max (a x) (a y)
        exact a.map_add x y
    · rintro ⟨h1, hmul, -, hadd⟩ x y hne
      have hneg1_sq : v (-1) * v (-1) = 1 := by
        rw [← hmul, neg_mul_neg, one_mul, h1]
      have hneg1 : v (-1) = 1 := by
        rcases lt_trichotomy (v (-1)) 1 with hlt | heq | hgt
        · exfalso
          have hlt2 : v (-1) * v (-1) < 1 := by
            calc v (-1) * v (-1) ≤ 1 * v (-1) := by gcongr; exact zero_le
              _ = v (-1) := one_mul _
              _ < 1 := hlt
          rw [hneg1_sq] at hlt2
          exact lt_irrefl 1 hlt2
        · exact heq
        · exfalso
          have hgt2 : 1 < v (-1) * v (-1) := by
            calc 1 < v (-1) := hgt
              _ = 1 * v (-1) := (one_mul _).symm
              _ ≤ v (-1) * v (-1) := by gcongr
          rw [hneg1_sq] at hgt2
          exact lt_irrefl 1 hgt2
      have hneg : ∀ z : R, v (-z) = v z := fun z => by
        rw [← neg_one_mul z, hmul, hneg1, one_mul]
      have htri : ∀ a b : R, v (a + b) ≤ max (v a) (v b) := fun a b => by
        have h := hadd a b
        change v (a + b) ≤ max (v a) (v b) at h
        exact h
      have hwlog : ∀ a b : R, v b < v a → v (a + b) = max (v a) (v b) := by
        intro a b hba
        have hle : v (a + b) ≤ v a := (htri a b).trans (max_le_iff.mpr ⟨le_rfl, hba.le⟩)
        have hge : v a ≤ v (a + b) := by
          have h1' : v a ≤ max (v (a + b)) (v b) := by
            calc v a = v ((a + b) + (-b)) := by rw [add_neg_cancel_right]
              _ ≤ max (v (a + b)) (v (-b)) := htri (a + b) (-b)
              _ = max (v (a + b)) (v b) := by rw [hneg b]
          by_contra hlt
          push Not at hlt
          have hmax : max (v (a + b)) (v b) < v a := max_lt hlt hba
          exact lt_irrefl _ (h1'.trans_lt hmax)
        rw [le_antisymm hle hge, max_eq_left hba.le]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [add_comm, max_comm]
        exact hwlog y x hlt
      · exact hwlog x y hgt

end OMA.P_mo_309712

theorem OMA.solution : type_of% @OMA.S_mo_309712.main := OMA.P_mo_309712.main_proof
