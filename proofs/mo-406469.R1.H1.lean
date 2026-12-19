import OMAReductions.R_mo_406469_R1

-- Step mo-406469.R1.H1
-- Credit: @shingokmg
-- Method: every term of the recursive sum is nonnegative, and stepping right keeps all visited
-- cells weakly to the left of the walker, so the rightward branch contributes a positive term at
-- every level.

namespace OMA.P_mo_406469_R1_H1

open OMA.S_mo_406469

lemma weight_nonneg (kinetic : Bool) (s : Finset Point) : 0 ≤ stepWeight kinetic s := by
  unfold stepWeight
  split_ifs <;> positivity

lemma weight_pos (kinetic : Bool) (s : Finset Point) (h : s.Nonempty) :
    0 < stepWeight kinetic s := by
  unfold stepWeight
  split_ifs
  · have : (0 : ℚ) < s.card := by exact_mod_cast h.card_pos
    positivity
  · norm_num

lemma totals_succ_fst (N : ℕ) (kinetic : Bool) (r t : ℕ) (p : Point)
    (visited marbles : Finset Point) :
    (totals N kinetic (r + 1) t p visited marbles).1 =
      ∑ v ∈ options p visited, stepWeight kinetic (options p visited) *
        (totals N kinetic r (t + 1) v (insert v visited)
          (if N ∣ t + 1 then insert v marbles else marbles)).1 := by
  rw [totals, Prod.fst_sum]

lemma nonneg (N : ℕ) (kinetic : Bool) : ∀ (r t : ℕ) (p : Point) (visited marbles : Finset Point),
    0 ≤ (totals N kinetic r t p visited marbles).1 := by
  intro r
  induction r with
  | zero => intro t p visited marbles; simp [totals]
  | succ r ih =>
    intro t p visited marbles
    rw [totals_succ_fst]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (weight_nonneg _ _) (ih _ _ _ _)

lemma pos (N : ℕ) (kinetic : Bool) : ∀ (r t : ℕ) (p : Point) (visited marbles : Finset Point),
    (∀ x ∈ visited, x.1 ≤ p.1) → 0 < (totals N kinetic r t p visited marbles).1 := by
  intro r
  induction r with
  | zero => intro t p visited marbles _; simp [totals]
  | succ r ih =>
    intro t p visited marbles hv
    rw [totals_succ_fst]
    set v0 : Point := p + displacement 0 with hv0
    have hv01 : v0.1 = p.1 + 1 := by simp [hv0, displacement]
    have hmem : v0 ∈ options p visited := by
      unfold options
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, fun h => ?_⟩
      have := hv v0 h
      omega
    have hsub : ∀ x ∈ insert v0 visited, x.1 ≤ v0.1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · have := hv x hx; omega
    have hterm : 0 < stepWeight kinetic (options p visited) *
        (totals N kinetic r (t + 1) v0 (insert v0 visited)
          (if N ∣ t + 1 then insert v0 marbles else marbles)).1 :=
      mul_pos (weight_pos _ _ ⟨v0, hmem⟩) (ih _ _ _ _ hsub)
    refine lt_of_lt_of_le hterm ?_
    exact Finset.single_le_sum (f := fun v => stepWeight kinetic (options p visited) *
        (totals N kinetic r (t + 1) v (insert v visited)
          (if N ∣ t + 1 then insert v marbles else marbles)).1)
      (fun v _ => mul_nonneg (weight_nonneg _ _) (nonneg _ _ _ _ _ _ _)) hmem

end OMA.P_mo_406469_R1_H1

theorem OMA.solution : OMA.R_mo_406469_R1.H1 := by
  intro N K _ _ kinetic
  exact OMA.P_mo_406469_R1_H1.pos N kinetic _ _ _ _ _ (by simp)
