import OMAStatements.S_mo_404989
import Mathlib
open OMA.S_mo_404989

theorem OMA.solution : type_of% @OMA.S_mo_404989.main := by
  classical
  refine ⟨fun x => ⟨fun h => ⟨x.2, Prod.ext (funext fun i => by simpa [swapBits] using (congrArg (·.1 i) (h (Finsupp.single i 1))).symm) rfl⟩, fun ⟨a, e⟩ g => by simp [e, swapBits]⟩, inferInstance, fun g x => ?_, ⟨(0, 1), fun b e => ?_⟩⟩
  · have h : ∀ᶠ i in Filter.atTop, g i = 0 := by simpa [← Nat.cofinite_eq_atTop] using g.hasFiniteSupport.eventually_cofinite_notMem
    refine Prod.ext ((IsLocalization.eq_iff_exists S B).2 ⟨⟨fun i => if g i = 0 then 1 else 0, h.mono fun i hi => by simp [hi]⟩, funext fun i => ?_⟩) ((IsLocalization.eq_iff_exists S B).2 ⟨⟨fun i => if g i = 0 then 1 else 0, h.mono fun i hi => by simp [hi]⟩, funext fun i => ?_⟩) <;> by_cases hi : g i = 0 <;> simp [swapBits, hi]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S B).1 (show algebraMap A B 0 = algebraMap A B 1 by simpa using (congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)
  obtain ⟨i, hi⟩ := c.2.exists
  simp only [mul_zero, mul_one] at hc
  exact zero_ne_one (hc ▸ hi : (0 : A) i = 1)
