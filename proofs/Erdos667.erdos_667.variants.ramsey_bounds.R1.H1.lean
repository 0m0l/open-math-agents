import OMAReductions.R_Erdos667_erdos_667_variants_ramsey_bounds_R1

/-! Apply the off-diagonal Ramsey recurrence with singleton base cases: every 2-colouring of the
pairs of `C(t+s, s) ≤ (t+1)^s` vertices has a `false` `(s+1)`-set or a `true` `(t+1)`-set. With
`t = ⌊n^a⌋₊` and `n` large, `(t+1)^s ≤ n`, so colouring pairs by adjacency gives the clique. -/

open Combinatorics.Diagonal in
theorem R : ∀ s t, HasRamseyProperty ((t + s).choose s) (s + 1) (t + 1)
  | 0, t => (@hasRamseyProperty_one_left _).mono (by simp)
  | s+1, 0 => (@hasRamseyProperty_one_right _).mono (by simp)
  | s+1, t+1 => by
    have h := @R s (t+1)
    rw [add_right_comm] at *
    exact h.step (R _ _) (Nat.choose_pos (by omega))

open Finset Filter Real in
theorem OMA.solution : OMA.R_Erdos667_erdos_667_variants_ramsey_bounds_R1.H1 := by
  rintro (_|s) _ a h
  omega
  simp at h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((tendsto_atTop.1 (tendsto_rpow_atTop (sub_pos.2 h)) 2).and ((tendsto_atTop.1 (tendsto_rpow_atTop (by simp; omega : 0 < (s:ℝ)⁻¹)) 2).and (eventually_gt_atTop 0)))] with n ⟨u, _, w⟩
  rw [rpow_sub w, le_div_iff₀ (by positivity)] at u
  have q : (⌊(n:ℝ)^a⌋₊ + 1)^s ≤ n :=
    mod_cast (le_rpow_inv_iff_of_pos (x := ⌊(n:ℝ)^a⌋₊ + 1) (by positivity) n.cast_nonneg (z := s) (by simp; omega)).1 (by linarith [Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^a)])
  refine ⟨_, (Nat.le_self_pow (by omega) _).trans q, (Nat.lt_succ_floor _).le, fun G d c => ?_⟩
  classical
  obtain ⟨T, -, k, h⟩ | ⟨T, -, k, h⟩ := R s _ (G.IsClique ·) univ (((Nat.choose_add_le_add_one_pow _ s).trans q).trans (card_fin n).ge) <;>
    have P := fun x (i : x ∈ T) y (j : y ∈ T) o ↦ h {x, y} (by grind) (card_pair o) <;>
    simp +contextual at P
  obtain ⟨⟨⟨x, i⟩, y, j⟩, h⟩ := (Set.ncard_pos).1 (d T k)
  exact P x i y j h.ne h
  exact c T ⟨P, k⟩
