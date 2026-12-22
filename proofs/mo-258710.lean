import OMAStatements.S_mo_258710
import Mathlib

/-!
Use choice pointwise and encode the halting predicate for the noncomputable
selection. For positive distance take a constant sequence. Otherwise the
given approximations converge to the point, which lies in any complete set
with that distance property.
-/

open OMA.S_mo_258710 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_258710.main := by
  classical
  have pick (X : Type) (P : ℕ → X → Prop) (h : ∀ n, ∃ x, P n x) :
      ∃ f : ℕ → X, ∀ n, P n (f n) := ⟨_, fun n => (h n).choose_spec⟩
  have slim : Tendsto scale atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨pick, ?_, ?_, ?_, ?_⟩
  · have tail (n : ℕ) : CauchyTail reciprocal n n := by
      have anti : Antitone reciprocal := by
        intro i j h
        unfold reciprocal
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
      have pos (i : ℕ) : 0 < reciprocal i := by unfold reciprocal; positivity
      intro i j hi hj
      rw [abs_le]
      constructor <;> linarith [anti hi, anti hj, pos i, pos j]
    exact ⟨fun _ _ h => ⟨fun n => (h n).val, fun n => (h n).property⟩,
      fun _ _ _ _ => rfl, fun u => pick ℕ (CauchyTail u),
      fun n => ⟨n, tail n⟩, fun _ => rfl⟩
  · let Q (n : ℕ) := ∃ c : Nat.Partrec.Code, Encodable.encode c = n ∧
        (Nat.Partrec.Code.eval c 0).Dom
    refine ⟨fun n b => b = decide (Q n), fun n => ⟨_, rfl⟩, ?_⟩
    intro f hf hc
    apply ComputablePred.halting_problem 0
    refine ⟨Classical.decPred _, (hc.comp Computable.encode).of_eq ?_⟩
    intro c
    rw [hf]
    apply decide_eq_decide.mpr
    exact ⟨fun ⟨a, e, h⟩ => Encodable.encode_injective e ▸ h, fun h => ⟨c, rfl, h⟩⟩
  · intro X _ A x d p _ _ _
    by_cases hd : 0 < d
    · refine ⟨fun _ => (p 0).val, fun _ => (p 0).property.1, ?_, fun _ _ _ => hd⟩
      intro n _ _ _ _
      rw [dist_self]
      unfold scale
      positivity
    have anti : Antitone scale := by
      intro i j h
      unfold scale
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
    let s (n : ℕ) := (p n).val
    have near (n : ℕ) : dist (s n) x < scale n := by
      rw [dist_comm]
      exact lt_of_lt_of_le (p n).property.2 (by linarith)
    refine ⟨s, fun n => (p n).property.1, ?_, ?_⟩
    · intro n i j hi hj
      linarith [dist_triangle_right (s i) (s j) x, near i, near j, anti hi, anti hj,
        dist_nonneg (x := s i) (y := x)]
    · intro a ha h
      have hx : Tendsto s atTop (nhds x) := by
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        filter_upwards [slim.eventually (gt_mem_nhds hε)] with n hn
        exact (near n).trans hn
      rw [tendsto_nhds_unique ha hx, dist_self] at h
      exact (lt_irrefl _ h).elim
  · intro X _ A x d hc hl
    by_cases hd : 0 < d
    · obtain ⟨a, ha, _⟩ := hl.2 1 one_pos
      exact ⟨a, ha, fun _ => hd⟩
    have hx : x ∈ closure A := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨a, ha, h⟩ := hl.2 ε hε
      exact ⟨a, ha, by linarith⟩
    rw [hc.isClosed.closure_eq] at hx
    exact ⟨x, hx, by simp⟩
