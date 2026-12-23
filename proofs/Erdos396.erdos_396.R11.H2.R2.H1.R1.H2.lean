import OMAReductions.R_Erdos396_erdos_396_R11_H2_R2_H1_R1

/-!
The central binomial recurrence compares the valuations one step at a time.
Between `m` and `m+i`, every new denominator is coprime to `p`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R2_H1_R1.H2 := by
  intro m i p _hp hpm hip
  induction i with
  | zero => simp
  | succ i ih =>
    have hprevious := ih (by omega : i < p)
    have hunit : ¬ p ∣ m + i + 1 := by
      intro hd
      have hd' : p ∣ m + (i + 1) := by simpa only [Nat.add_assoc] using hd
      have hi : p ∣ i + 1 := (Nat.dvd_add_right hpm).mp hd'
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < i + 1) hip hi
    have hrec := congrArg (fun n : ℕ => n.factorization p)
      (Nat.succ_mul_centralBinom_succ (m+i))
    rw [Nat.factorization_mul (by omega : m+i+1 ≠ 0) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (by positivity : 2*(2*(m+i)+1) ≠ 0) (Nat.centralBinom_ne_zero _)] at hrec
    simp only [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hunit,zero_add] at hrec
    change m.centralBinom.factorization p ≤ (m+i+1).centralBinom.factorization p
    omega
