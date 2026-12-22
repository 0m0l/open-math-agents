import OMAReductions.R_oeis_a096303_R1

-- Step oeis-a096303.R1.H1
-- Credit: @shingokmg
-- Method: a computable copy of step, a fuel-bounded merge of the two increasing orbits with its
-- soundness, and one kernel evaluation over the 3000 starting values.

namespace OMA.P_oeis_a096303_R1_H1

open OMA.S_oeis_a096303

def bw : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => if x = 0 then 0 else x % 2 + bw k (x / 2)

lemma bw_eq : ∀ k x : ℕ, x ≤ k → bw k x = (Nat.digits 2 x).sum := by
  intro k
  induction k with
  | zero => intro x hx; obtain rfl : x = 0 := by omega
            simp [bw]
  | succ k ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp [bw]
    · rw [bw, if_neg h0, ih (x / 2) (by omega)]
      conv_rhs => rw [Nat.digits_def' (by norm_num : 1 < 2) (Nat.pos_of_ne_zero h0)]
      rw [List.sum_cons]

def S (n : ℕ) : ℕ := n + bw n n

lemma step_eq (n : ℕ) : step n = S n := by
  rw [step, S, bw_eq n n le_rfl]

def meet : ℕ → ℕ → ℕ → Bool
  | 0, a, b => a == b
  | f + 1, a, b => a == b || (if a < b then meet f (S a) b else meet f a (S b))

lemma meet_sound : ∀ f a b : ℕ, meet f a b = true →
    ∃ i j : ℕ, (step^[i]) a = (step^[j]) b := by
  intro f
  induction f with
  | zero => intro a b h; exact ⟨0, 0, by simpa [meet] using h⟩
  | succ f ih =>
    intro a b h
    simp only [meet, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, 0, h⟩
    · split_ifs at h
      · obtain ⟨i, j, hij⟩ := ih _ _ h
        exact ⟨i + 1, j, by rw [Function.iterate_succ_apply, step_eq]; exact hij⟩
      · obtain ⟨i, j, hij⟩ := ih _ _ h
        exact ⟨i, j + 1, by rw [Function.iterate_succ_apply, step_eq]; exact hij⟩

lemma table : (List.range 3000).all (fun i => meet 1000 (i + 1) 1) = true := by
  decide +kernel

end OMA.P_oeis_a096303_R1_H1

open OMA.P_oeis_a096303_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a096303_R1.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.mp table (n - 1) (List.mem_range.mpr (by omega))
  have e : n - 1 + 1 = n := by omega
  rw [e] at h
  exact meet_sound _ _ _ h
