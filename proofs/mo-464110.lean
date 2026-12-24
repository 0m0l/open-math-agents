import OMAStatements.S_mo_464110
import Mathlib
-- Credit: @pankajarm

open Matrix

namespace OMA.X126w5A

lemma trace_sel {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    trace (A * OMA.S_mo_464110.selector s * B * OMA.S_mo_464110.selector s)
      = OMA.S_mo_464110.score A B s := by
  classical
  unfold OMA.S_mo_464110.selector OMA.S_mo_464110.score
  simp only [trace, diag, mul_diagonal]
  simp only [mul_apply, mul_diagonal]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ite_mul, zero_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter]

lemma half_eq_max (x y : ℝ) : (x + y + |x - y|) / 2 = max x y := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right h]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left h]; ring

lemma foldl_ge (l : List ℝ) : ∀ x : ℝ,
    x ≤ l.foldl (fun x y => (x + y + |x - y|) / 2) x ∧
    (∀ y ∈ l, y ≤ l.foldl (fun x y => (x + y + |x - y|) / 2) x) ∧
    (l.foldl (fun x y => (x + y + |x - y|) / 2) x = x ∨
      l.foldl (fun x y => (x + y + |x - y|) / 2) x ∈ l) := by
  induction l with
  | nil => intro x; simp
  | cons a t ih =>
    intro x
    simp only [List.foldl_cons, half_eq_max]
    simp only [half_eq_max] at ih
    obtain ⟨h1, h2, h3⟩ := ih (max x a)
    refine ⟨le_trans (le_max_left _ _) h1, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_trans (le_max_right _ _) h1
      · exact h2 y hy
    · rcases h3 with h | h
      · rw [h]
        rcases max_choice x a with h' | h'
        · left; exact h'
        · right; rw [h']; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem _ h

end OMA.X126w5A

theorem OMA.solution : type_of% @OMA.S_mo_464110.main := by
  intro n m _ A B _ _ initial hinit
  obtain ⟨h1, h2, h3⟩ := OMA.X126w5A.foldl_ge
    ((Finset.univ.powersetCard m : Finset (Finset (Fin n))).toList.map
      (OMA.S_mo_464110.score A B)) (OMA.S_mo_464110.score A B initial)
  unfold OMA.S_mo_464110.value
  constructor
  · rcases h3 with h | h
    · exact ⟨initial, hinit, by rw [h, OMA.X126w5A.trace_sel]⟩
    · obtain ⟨s, hs, hs'⟩ := List.mem_map.mp h
      rw [Finset.mem_toList, Finset.mem_powersetCard] at hs
      exact ⟨s, hs.2, by rw [← hs', OMA.X126w5A.trace_sel]⟩
  · rintro r ⟨s, hs, rfl⟩
    rw [OMA.X126w5A.trace_sel]
    apply h2
    apply List.mem_map.mpr
    exact ⟨s, by rw [Finset.mem_toList, Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hs⟩, rfl⟩
