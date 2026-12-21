import OMAStatements.S_mo_447606
import Mathlib
open MeasureTheory Set Topology
namespace Ex447
def A := ℝ
instance atop : TopologicalSpace A := ⊥
instance adisc : DiscreteTopology A := ⟨rfl⟩
instance am : MeasurableSpace A := borel A
instance ab : BorelSpace A := ⟨rfl⟩
instance au : Uncountable A := inferInstanceAs (Uncountable ℝ)
lemma regA : (Measure.count : Measure A).Regular := by
  classical
  refine @Measure.Regular.mk A _ _ Measure.count ?_ ?_ ?_
  · constructor
    intro K hk
    have hf := isCompact_iff_finite.mp hk
    rw [← hf.coe_toFinset, Measure.count_apply_finset]
    simp
  · constructor
    intro U _ r hr
    exact ⟨U, Subset.rfl, isOpen_discrete _, hr⟩
  · intro U _ r hr
    by_cases hf : U.Finite
    · exact ⟨U, Subset.rfl, hf.isCompact, hr⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt (hr.trans_le le_top))
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hf n
    exact ⟨t, ht, t.finite_toSet.isCompact, by simpa [Measure.count_apply_finset, hc] using hn⟩
end Ex447
open Ex447
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447606.main) := by
  intro h
  have hr := h A ℝ Measure.count volume regA inferInstance
  let s : Set (A × ℝ) := univ ×ˢ {0}
  have hz : (Measure.count.prod volume) s = 0 := by simp [s]
  obtain ⟨U, hs, ho, hu⟩ := hr.outerRegular (A := s) (MeasurableSet.univ.prod (measurableSet_singleton (0:ℝ))) 1 (by simp [hz])
  rw [Measure.prod_apply ho.measurableSet, lintegral_count] at hu
  have hp (x : A) : 0 < volume (Prod.mk x ⁻¹' U) := (ho.preimage (continuous_const.prodMk continuous_id)).measure_pos volume ⟨0, hs ⟨trivial, rfl⟩⟩
  have hc := (ENNReal.summable_toReal (ne_top_of_lt (hu.trans_le le_top))).countable_support
  apply not_countable_univ (α := A)
  apply hc.mono
  intro x _
  exact ENNReal.toReal_ne_zero.mpr ⟨(hp x).ne', ne_top_of_le_ne_top (ne_top_of_lt (hu.trans_le le_top)) (ENNReal.le_tsum x)⟩
