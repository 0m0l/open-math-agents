import OMAStatements.S_oeis_a081798

-- Credit: @advancedsuperintelligence
-- Credit: ＠zanperko (Žan Perko), shorter proof

open Finset OMA.S_oeis_a081798

def F (a j : ℕ) : ℚ := a.choose j * (a+j).choose j * (a+2*j).choose j

def P (m : ℕ) (f : ℕ → ℚ) : ℚ := (m+3:ℚ)^2*(3*m+5)*f (m+3) - (3*m+7)*(30*m^2+130*m+133)*f (m+2) + (9*m^3+51*m^2+92*m+54)*f (m+1) - (3*m+8)*(m+1)^2*f m

lemma M (n k : ℕ) : ((n+1).choose (k+1) : ℚ) = (n+1) * n.choose k / (k+1) := by
  rw [eq_div_iff (by positivity)]; exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm

lemma D (n k : ℕ) : (n.choose k : ℚ) = (n+1).choose k * (n+1-k) / (n+1) := by
  rw [eq_div_iff (by positivity)]; rcases k with _|k; simp
  have := M n k; rw [Nat.choose_succ_succ', Nat.cast_add] at *; field_simp at this; push_cast; linarith

lemma A (a j : ℕ) : F a j = F (a+1) j * (a+1-j) / (a+1+2*j) := by
  simp only [F]; rw [D a, D (a+j), D (a+2*j)]; push_cast; field_simp; ring_nf

lemma B (a j : ℕ) : F a (j+1) = F a j * (a+2*j+1)*(a+2*j+2)*(a-j) / (j+1)^3 := by
  simp only [F, mul_add, ← add_assoc, mul_one]; rw [D a (j+1), M a j, M (a+j), M (a+2*j+1), D (a+2*j)]; push_cast; field_simp; ring_nf

theorem OMA.solution : type_of% @OMA.S_oeis_a081798.main := by
  have E : ∀ m N, m ≤ N → (a m : ℚ) = ∑ k ∈ range (N+1), F m k := fun m => Nat.le_induction (by simp [a, F]) fun d hd h => by
    rw [sum_range_succ, ← h]; simp [F, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hd)]
  have S : ∀ m N : ℕ, ∑ k ∈ range (N+1), P m (F · k) = -3*(3*m+5)*(3*m+7)*(3*m+8)*F (m+2) N := by
    intro m N; induction N with
    | zero => simp [P, F]; ring
    | succ N h => rw [sum_range_succ, h]; simp only [P]; rw [A m, A (m+1), A (m+2) (N+1), A (m+2) N, B (m+2+1) N]; push_cast; field_simp; ring
  have R : ∀ m, P m (a ·) = 0 := fun m => by
    have := S m (m+3); simp [P, sum_add_distrib, sum_sub_distrib, ← mul_sum, show F (m+2) (m+3) = 0 by simp [F]] at this
    simp only [P]; rw [E (m+3) _ le_rfl, E (m+2) (m+3) (by omega), E (m+1) (m+3) (by omega), E m (m+3) (by omega)]; linear_combination this
  refine ⟨fun n h => ?_, fun n h => ?_⟩ <;> obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h <;> qify <;> norm_num [Nat.add_sub_assoc] <;> have := R m <;> have h := R (m+1) <;> simp only [P] at * <;> push_cast at h
  · linear_combination this
  · exact mul_left_cancel₀ (show (3*(m:ℚ)+8) ≠ 0 by positivity) (by linear_combination h + 2*this)
