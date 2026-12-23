import OMAStatements.S_mo_90314
import Mathlib
open Set MeasureTheory OMA.S_mo_90314

theorem OMA.solution : type_of% @OMA.S_mo_90314.main := by
  intro a b c
  have hc : (0 : ℝ) < c + 1 := by positivity
  have cells (h : PP a b c) : MeasurableSet (cell h) ∧ cell h ⊆ univ.pi (fun _ => Icc (0 : ℝ) 1) ∧
      volume (cell h) = ENNReal.ofReal ((1 / (c + 1 : ℝ)) ^ (a * b)) := by
    refine ⟨.pi countable_univ fun _ _ => measurableSet_Ico, fun x hx i _ => ⟨(div_nonneg (by positivity) hc.le).trans (hx i trivial).1,
      (hx i trivial).2.le.trans ((div_le_one hc).2 (by exact_mod_cast (h.val i).isLt))⟩, ?_⟩
    rw [cell, Real.volume_pi_Ico, ENNReal.ofReal_pow (by positivity)]
    simp [← sub_div, Grid, Fintype.card_prod]
  have sub (h : PP a b c) : cell h ⊆ region a b c := subset_iUnion (fun k : PP a b c => cell k) h
  refine ⟨cells, fun h k hne => disjoint_left.2 fun x hx hy => hne (Subtype.ext (funext fun i => Fin.ext ?_)),
    (by rw [(cells ⟨fun _ => 0, fun _ _ _ _ => le_rfl⟩).2.2]; positivity : 0 < volume (cell _)).trans_le (measure_mono (sub _)),
    (measure_mono (iUnion_subset fun h => (cells h).2.1)).trans_lt (by rw [volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]), fun h k => ?_⟩
  · have h1 := (div_lt_div_iff_of_pos_right hc).1 ((hx i trivial).1.trans_lt (hy i trivial).2)
    have h2 := (div_lt_div_iff_of_pos_right hc).1 ((hy i trivial).1.trans_lt (hx i trivial).2)
    have : (h.val i : ℕ) < (k.val i : ℕ) + 1 := by exact_mod_cast h1
    have : (k.val i : ℕ) < (h.val i : ℕ) + 1 := by exact_mod_cast h2
    omega
  · rw [(cells h).2.2, (cells k).2.2]
