import OMAStatements.S_mo_261219
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

open OMA.S_mo_261219

namespace OMA.P_mo_261219

private noncomputable def leftMap (t : unitInterval) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ))

private noncomputable def rightMap (t : unitInterval) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1)

private noncomputable def firstHalf (t : unitInterval) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) / 2)

private noncomputable def secondHalf (t : unitInterval) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (((t : ℝ) + 1) / 2)

private lemma continuous_leftMap : Continuous leftMap :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)

private lemma continuous_rightMap : Continuous rightMap :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private lemma continuous_firstHalf : Continuous firstHalf :=
  continuous_projIcc.comp (continuous_subtype_val.div_const 2)

private lemma continuous_secondHalf : Continuous secondHalf :=
  continuous_projIcc.comp ((continuous_subtype_val.add continuous_const).div_const 2)

private lemma leftMap_eq_one_of_eq {t : unitInterval} (ht : (t : ℝ) = 1 / 2) : leftMap t = 1 := by
  ext
  simp only [leftMap, ht, Set.Icc.coe_one]
  have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [h1, Set.projIcc_right]

private lemma rightMap_eq_zero_of_eq {t : unitInterval} (ht : (t : ℝ) = 1 / 2) : rightMap t = 0 := by
  ext
  simp only [rightMap, ht, Set.Icc.coe_zero]
  have h0 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
  rw [h0, Set.projIcc_left]

private lemma leftMap_zero : leftMap 0 = 0 := by
  ext
  simp [leftMap]

private lemma rightMap_one : rightMap 1 = 1 := by
  ext
  simp only [rightMap, Set.Icc.coe_one]
  have h1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
  rw [h1, Set.projIcc_right]

private lemma firstHalf_val (t : unitInterval) : (firstHalf t : ℝ) = (t : ℝ) / 2 := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hmem : (t : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

private lemma secondHalf_val (t : unitInterval) : (secondHalf t : ℝ) = ((t : ℝ) + 1) / 2 := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hmem : ((t : ℝ) + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

private lemma leftMap_firstHalf (t : unitInterval) : leftMap (firstHalf t) = t := by
  ext
  rw [leftMap, firstHalf_val]
  have h : (2 : ℝ) * ((t : ℝ) / 2) = (t : ℝ) := by ring
  rw [h]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one t.2)

private lemma rightMap_secondHalf (t : unitInterval) : rightMap (secondHalf t) = t := by
  ext
  rw [rightMap, secondHalf_val]
  have h : (2 : ℝ) * (((t : ℝ) + 1) / 2) - 1 = (t : ℝ) := by ring
  rw [h]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one t.2)

private lemma firstHalf_leftMap {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    firstHalf (leftMap t) = t := by
  ext
  rw [firstHalf_val]
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have hmem : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hl : (leftMap t : ℝ) = 2 * (t : ℝ) :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
  rw [hl]
  ring

private lemma secondHalf_rightMap {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    secondHalf (rightMap t) = t := by
  ext
  rw [secondHalf_val]
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hmem : 2 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hr : (rightMap t : ℝ) = 2 * (t : ℝ) - 1 :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
  rw [hr]
  ring

private noncomputable def concatMap {R B : Type} [CommSemiring R] [Semiring B] [Algebra R B]
    [TopologicalSpace B] [IsTopologicalSemiring B] [ContinuousConstSMul R B]
    (x : fiberProd R B) : C(unitInterval, B) where
  toFun t := if (t : ℝ) ≤ 1 / 2 then x.1.1 (leftMap t) else x.1.2 (rightMap t)
  continuous_toFun := by
    refine Continuous.if_le (x.1.1.continuous.comp continuous_leftMap)
      (x.1.2.continuous.comp continuous_rightMap) continuous_subtype_val continuous_const ?_
    intro t ht
    rw [leftMap_eq_one_of_eq ht, rightMap_eq_zero_of_eq ht]
    exact x.2

private noncomputable def splitMap {R B : Type} [CommSemiring R] [Semiring B] [Algebra R B]
    [TopologicalSpace B] [IsTopologicalSemiring B] [ContinuousConstSMul R B]
    (h : C(unitInterval, B)) : fiberProd R B :=
  ⟨(⟨fun t => h (firstHalf t), h.continuous.comp continuous_firstHalf⟩,
    ⟨fun t => h (secondHalf t), h.continuous.comp continuous_secondHalf⟩), by
    change h (firstHalf 1) = h (secondHalf 0)
    congr 1
    ext
    rw [firstHalf_val, secondHalf_val]
    norm_num⟩

end OMA.P_mo_261219

theorem OMA.solution : type_of% @OMA.S_mo_261219.main := by
  intro R B _ _ _ _ _ _
  refine ⟨{
    toFun := OMA.P_mo_261219.concatMap
    invFun := OMA.P_mo_261219.splitMap
    left_inv := by
      intro x
      ext t
      · change (if (OMA.P_mo_261219.firstHalf t : ℝ) ≤ 1 / 2 then
          x.1.1 (OMA.P_mo_261219.leftMap (OMA.P_mo_261219.firstHalf t))
          else x.1.2 (OMA.P_mo_261219.rightMap (OMA.P_mo_261219.firstHalf t))) = x.1.1 t
        have hle : (OMA.P_mo_261219.firstHalf t : ℝ) ≤ 1 / 2 := by
          rw [OMA.P_mo_261219.firstHalf_val]
          have := t.2.2
          linarith
        rw [if_pos hle, OMA.P_mo_261219.leftMap_firstHalf]
      · change (if (OMA.P_mo_261219.secondHalf t : ℝ) ≤ 1 / 2 then
          x.1.1 (OMA.P_mo_261219.leftMap (OMA.P_mo_261219.secondHalf t))
          else x.1.2 (OMA.P_mo_261219.rightMap (OMA.P_mo_261219.secondHalf t))) = x.1.2 t
        by_cases hle : (OMA.P_mo_261219.secondHalf t : ℝ) ≤ 1 / 2
        · have ht0 : t = 0 := by
            ext
            have h1 := t.2.1
            rw [OMA.P_mo_261219.secondHalf_val] at hle
            simp only [Set.Icc.coe_zero]
            linarith
          subst ht0
          rw [if_pos hle]
          have hhalf : (OMA.P_mo_261219.secondHalf 0 : ℝ) = 1 / 2 := by
            rw [OMA.P_mo_261219.secondHalf_val]
            norm_num
          rw [OMA.P_mo_261219.leftMap_eq_one_of_eq hhalf]
          exact x.2
        · rw [if_neg hle, OMA.P_mo_261219.rightMap_secondHalf]
    right_inv := by
      intro h
      ext t
      change (if (t : ℝ) ≤ 1 / 2 then h (OMA.P_mo_261219.firstHalf (OMA.P_mo_261219.leftMap t))
        else h (OMA.P_mo_261219.secondHalf (OMA.P_mo_261219.rightMap t))) = h t
      by_cases hle : (t : ℝ) ≤ 1 / 2
      · rw [if_pos hle, OMA.P_mo_261219.firstHalf_leftMap hle]
      · rw [if_neg hle, OMA.P_mo_261219.secondHalf_rightMap (le_of_not_ge hle)]
    map_mul' := by
      intro x y
      ext t
      change (if (t : ℝ) ≤ 1 / 2 then
          x.1.1 (OMA.P_mo_261219.leftMap t) * y.1.1 (OMA.P_mo_261219.leftMap t)
        else x.1.2 (OMA.P_mo_261219.rightMap t) * y.1.2 (OMA.P_mo_261219.rightMap t)) =
        (if (t : ℝ) ≤ 1 / 2 then x.1.1 (OMA.P_mo_261219.leftMap t)
          else x.1.2 (OMA.P_mo_261219.rightMap t)) *
        (if (t : ℝ) ≤ 1 / 2 then y.1.1 (OMA.P_mo_261219.leftMap t)
          else y.1.2 (OMA.P_mo_261219.rightMap t))
      split_ifs <;> rfl
    map_add' := by
      intro x y
      ext t
      change (if (t : ℝ) ≤ 1 / 2 then
          x.1.1 (OMA.P_mo_261219.leftMap t) + y.1.1 (OMA.P_mo_261219.leftMap t)
        else x.1.2 (OMA.P_mo_261219.rightMap t) + y.1.2 (OMA.P_mo_261219.rightMap t)) =
        (if (t : ℝ) ≤ 1 / 2 then x.1.1 (OMA.P_mo_261219.leftMap t)
          else x.1.2 (OMA.P_mo_261219.rightMap t)) +
        (if (t : ℝ) ≤ 1 / 2 then y.1.1 (OMA.P_mo_261219.leftMap t)
          else y.1.2 (OMA.P_mo_261219.rightMap t))
      split_ifs <;> rfl
    commutes' := by
      intro r
      ext t
      change (if (t : ℝ) ≤ 1 / 2 then algebraMap R B r else algebraMap R B r) = algebraMap R B r
      split_ifs <;> rfl
  }, ?_, ?_⟩
  · intro x
    change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then x.1.1 (OMA.P_mo_261219.leftMap 0)
      else x.1.2 (OMA.P_mo_261219.rightMap 0)) = x.1.1 0
    have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    rw [if_pos h0, OMA.P_mo_261219.leftMap_zero]
  · intro x
    change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then x.1.1 (OMA.P_mo_261219.leftMap 1)
      else x.1.2 (OMA.P_mo_261219.rightMap 1)) = x.1.2 1
    have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    rw [if_neg h1, OMA.P_mo_261219.rightMap_one]
