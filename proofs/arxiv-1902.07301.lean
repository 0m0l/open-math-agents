import OMAStatements.S_arxiv_1902_07301
import Mathlib

open scoped BigOperators Function
open OMA.S_arxiv_1902_07301

private lemma step_toggle {P : Type} [PartialOrder P] (p : P) (J : LowerSet P) :
    enter p J = leave p (row J) := by
  classical
  have hh : Minimal (· ∉ J) p ↔ Maximal (· ∈ row J) p := by
    constructor
    · intro hp
      refine ⟨⟨p, hp, le_rfl⟩, ?_⟩
      intro q hq hpq
      obtain ⟨r, hr, hqr⟩ := hq
      exact hqr.trans (hr.2 hp.1 (hpq.trans hqr))
    · intro hp
      obtain ⟨r, hr, hpr⟩ := hp.1
      have hr' : r ∈ row J := ⟨r, hr, le_rfl⟩
      simpa [le_antisymm hpr (hp.2 hr' hpr)] using hr
  simp [enter, leave, hh]

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_07301.main := by
  intro P _ _ δ h I k hk hper
  classical
  let w : LowerSet P → ℝ := fun J => ∑ i ∈ Finset.range k,
    if (row^[i]) I = J then 1 else 0
  have hw : ∀ J, 0 ≤ w J := by
    intro J
    apply Finset.sum_nonneg
    intro i hi
    split <;> norm_num
  have avg (f : LowerSet P → ℝ) : (∑ J, w J * f J) = ∑ i ∈ Finset.range k, f ((row^[i]) I) := by
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  have bal (p : P) : (∑ J, w J * enter p J) = ∑ J, w J * leave p J := by
    rw [avg, avg]
    let F := fun i : ℕ => leave p ((row^[i]) I)
    have hh (i : ℕ) : enter p ((row^[i]) I) = F (i+1) := by
      simp [F, Function.iterate_succ_apply', step_toggle]
    simp_rw [hh]
    change ∑ i ∈ Finset.range k, F (i+1) = ∑ i ∈ Finset.range k, F i
    have hc := Finset.sum_range_succ' F k
    rw [Finset.sum_range_succ] at hc
    have he : F k = F 0 := by simp [F, hper]
    linarith
  have ht := h w hw bal
  rw [avg] at ht
  have ho := avg (fun _ => (1 : ℝ))
  simp at ho
  rw [ho, mul_comm] at ht
  exact ht
