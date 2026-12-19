import FormalConjectures.ErdosProblems.«138»

-- First Lean proof by @TheWaler, GuillaumeBAUD-coder/open-math-agents PR #133.
-- The Hales–Jewett proof incorporates earlier shortenings by Joshua Copeland and @jacklarmer.
-- Adapted from the merged proof at 542f218c70ed0b6a2ff84aa42db17d53a9300f3c.
-- The variable coordinates give the step. Indexing the range by Fin k handles k = 0 as well.

open Finset

theorem OMA.solution : type_of% @Erdos138.monoAP_guarantee_set_nonempty := by
  intro r k
  obtain ⟨ι, _, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let N := 1 + ∑ _ : ι, k
  refine ⟨N, fun coloring => ?_⟩
  let pt (w : ι → Fin k) : Icc 1 N :=
    ⟨1 + ∑ i, (w i).val, mem_Icc.2 ⟨by omega, Nat.add_le_add_left (sum_le_sum fun i _ => (w i).isLt.le) 1⟩⟩
  obtain ⟨l, c, h⟩ := hj fun w => coloring (pt w)
  let b i := ((l.idxFun i).map Fin.val).getD 0
  let a := 1 + ∑ i, b i
  let s := univ.filter fun i => l.idxFun i = none
  have hd : 0 < s.card := card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, l.proper.choose_spec⟩⟩
  let f : Fin k → Icc 1 N := pt ∘ l
  have val (j : Fin k) : (f j).val = a + j.val * s.card := by
    have digit i : (l j i).val = b i + j.val * (if l.idxFun i = none then 1 else 0) := by
      cases e : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, b, e]
    change 1 + ∑ i, (l j i).val = _
    simp only [s, card_filter, mul_sum, digit, sum_add_distrib, a, add_assoc]
  refine ⟨c, Set.range f, ⟨a, s.card, ?_, ?_⟩, by rintro _ ⟨j, rfl⟩; exact h j⟩
  · rw [← Set.range_comp]
    have hi : Function.Injective (Subtype.val ∘ f) := fun i j e =>
      Fin.ext (by simpa [Function.comp_apply, val, hd.ne'] using e)
    simpa using (ENat.card_congr (Equiv.ofInjective _ hi)).symm
  · rw [← Set.range_comp]
    ext x
    simp [Fin.exists_iff, val]
