import OMAStatements.S_mo_93174
import Mathlib

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_93174.main := by
  intro k d hk _ q hq K _ hK F hF hc
  let j : Fin k := ⟨0, hk⟩
  have := isCompact_iff_compactSpace.mp hK
  obtain ⟨b, hb⟩ := isCompact_univ.elim_directed_cover (fun x => {t : K | q j < F t x})
    (fun x => isOpen_lt continuous_const (hc x))
    (fun t _ => Set.mem_iUnion.2 ((hF t).2.2.2.eventually_const_lt (hq j).2).exists)
    (Monotone.directed_le fun a b h t ht => ht.trans_le ((hF t).2.1 h))
  choose a ha using fun i => (Real.range_sigmoid ▸ hq i : q i ∈ Set.range Real.sigmoid)
  let c := a j - b
  let T x := Real.sigmoid (x + c)
  have hm : StrictMono T := fun _ _ h => Real.sigmoid_strictMono (by linarith)
  refine ⟨T, ⟨?_, hm.monotone, Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ _ tendsto_id),
    Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)⟩, hm, fun i => a i - c,
    fun i => by simpa [T] using ha i, fun ⟨t, ht⟩ => (hb (Set.mem_univ t)).ne' (by simpa [T, c] using ht j)⟩
  exact ContDiff.inv (by fun_prop) fun x => by positivity
