import OMAReductions.R_oeis_a159885_R1

-- Step oeis-a159885.R1.H1
-- Credit: @shingokmg
-- Method: computable copies of oddPart and binWeight, a fuel-bounded search with its
-- soundness, and one kernel evaluation over the thousand starting values.

namespace OMA.P_oeis_a159885_R1_H1

open OMA.S_oeis_a159885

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

def G (m : ℕ) : ℕ := op (3 * (m / 2) + 2) (3 * (m / 2) + 2)

lemma f_eq (m : ℕ) : f m = G m := by
  rw [f, G, oddPart, Nat.factorization_def _ Nat.prime_two, op_eq _ _ (by omega) le_rfl]

def bw : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => if x = 0 then 0 else x % 2 + bw k (x / 2)

lemma bw_eq : ∀ k x : ℕ, x ≤ k → bw k x = binWeight x := by
  intro k
  induction k with
  | zero => intro x hx; obtain rfl : x = 0 := by omega
            simp [bw, binWeight]
  | succ k ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp [bw, binWeight]
    · rw [bw, if_neg h0, ih (x / 2) (by omega)]
      simp only [binWeight]
      conv_rhs => rw [Nat.digits_def' (by norm_num : 1 < 2) (Nat.pos_of_ne_zero h0)]
      rw [List.sum_cons]

def find : ℕ → ℕ → ℕ → Bool
  | 0, x, b => decide (bw x x ≤ b)
  | k + 1, x, b => decide (bw x x ≤ b) || find k (G x) b

lemma find_sound : ∀ k x b : ℕ, find k x b = true → ∃ j : ℕ, binWeight (f^[j] x) ≤ b := by
  intro k
  induction k with
  | zero => intro x b h; exact ⟨0, by simpa [find, bw_eq x x le_rfl] using h⟩
  | succ k ih =>
    intro x b h
    simp only [find, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, by simpa [bw_eq x x le_rfl] using h⟩
    · obtain ⟨j, hj⟩ := ih _ _ h
      exact ⟨j + 1, by rw [Function.iterate_succ_apply, f_eq]; exact hj⟩

lemma table : (List.range 1000).all
    (fun i => find 60 (2 * (i + 1) + 1) (bw (i + 1) (i + 1))) = true := by
  decide +kernel

end OMA.P_oeis_a159885_R1_H1

open OMA.P_oeis_a159885_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a159885_R1.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.mp table (n - 1) (List.mem_range.mpr (by omega))
  have e : n - 1 + 1 = n := by omega
  rw [e, bw_eq n n le_rfl] at h
  exact find_sound _ _ _ h
