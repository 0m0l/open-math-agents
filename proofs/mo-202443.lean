import OMAStatements.S_mo_202443
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open OMA.S_mo_202443

private theorem total_pos {V : Type} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (h : G.Connected) (v : V) : 0 < total G v := by
  classical
  obtain ⟨w, hw⟩ := exists_ne v
  exact lt_of_lt_of_le (h.pos_dist_of_ne hw.symm)
    (Finset.single_le_sum (f := fun x => G.dist v x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))

theorem OMA.solution : type_of% @OMA.S_mo_202443.main := by
  intro V _ _ G H hg hh
  classical
  have hc : 1 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have compare (A B : SimpleGraph V) (ha : A.Connected) (hb : B.Connected) (v : V) :
      closeness A v < closeness B v ↔ total B v < total A v := by
    have pa : 0 < (total A v : ℝ) := by exact_mod_cast total_pos ha v
    have pb : 0 < (total B v : ℝ) := by exact_mod_cast total_pos hb v
    rw [closeness, closeness, div_lt_div_iff₀ pa pb, mul_lt_mul_iff_right₀ (sub_pos.mpr hc)]
    exact_mod_cast Iff.rfl
  refine ⟨compare G H hg hh, ?_⟩
  intro hGH
  have mono (v : V) : closeness G v ≤ closeness H v := by
    apply le_of_not_gt
    rw [compare H G hh hg]
    exact not_lt_of_ge (Finset.sum_le_sum fun w _ => SimpleGraph.Reachable.dist_anti hGH (hg v w))
  have ssum (S : Finset V) := Finset.sum_le_sum (s := S) (fun v _ => mono v)
  constructor
  · intro S
    exact div_le_div_of_nonneg_right (ssum S) (Nat.cast_nonneg _)
  · intro S T hcard htop
    rw [hcard]
    exact div_le_div_of_nonneg_right ((ssum S).trans (htop S hcard)) (Nat.cast_nonneg _)
