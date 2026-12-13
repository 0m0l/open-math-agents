import OMAReductions.R_oeis_a254068_R1

-- Step oeis-a254068.R1.H1
-- Credit: @shingokmg
-- Method: a computable odd-part function equal to F, a fuel-bounded reachability test,
-- its soundness, and one kernel evaluation over the thousand starting values.

namespace OMA.P_oeis_a254068_R1_H1

open OMA.S_oeis_a254068

def op : ℕ → ℕ → ℕ
  | 0, y => y
  | f + 1, y => if y % 2 = 0 ∧ y ≠ 0 then op f (y / 2) else y

lemma op_eq : ∀ f y : ℕ, y ≠ 0 → y ≤ f → op f y = y / 2 ^ padicValNat 2 y := by
  intro f
  induction f with
  | zero => intro y hy hf; omega
  | succ f ih =>
    intro y hy hf
    by_cases h2 : y % 2 = 0
    · have hm : y / 2 ≠ 0 := by omega
      have hy2 : y = 2 * (y / 2) := by omega
      rw [op, if_pos ⟨h2, hy⟩, ih (y / 2) hm (by omega)]
      have hv : padicValNat 2 y = padicValNat 2 (y / 2) + 1 := by
        conv_lhs => rw [hy2]
        rw [padicValNat.mul (by norm_num) hm, padicValNat.self (by norm_num)]
        ring
      rw [hv, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm 2]
    · rw [op, if_neg (by tauto)]
      have hv : padicValNat 2 y = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      simp [hv]

def G (x : ℕ) : ℕ := op (3 * x + 1) (3 * x + 1)

lemma F_eq (x : ℕ) : F x = G x := by
  rw [F, G, op_eq _ _ (by omega) le_rfl]

def reach : ℕ → ℕ → Bool
  | 0, x => x == 1
  | f + 1, x => x == 1 || reach f (G x)

lemma reach_sound : ∀ f x : ℕ, reach f x = true → ∃ k : ℕ, F^[k] x = 1 := by
  intro f
  induction f with
  | zero => intro x h; exact ⟨0, by simpa [reach] using h⟩
  | succ f ih =>
    intro x h
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := ih _ h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, F_eq]; exact hk⟩

lemma table : (List.range 1000).all (fun i => reach 80 (4 * (i + 1) - 3)) = true := by
  decide +kernel

end OMA.P_oeis_a254068_R1_H1

open OMA.P_oeis_a254068_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a254068_R1.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.mp table (n - 1) (List.mem_range.mpr (by omega))
  have e : n - 1 + 1 = n := by omega
  rw [e] at h
  exact reach_sound _ _ h
