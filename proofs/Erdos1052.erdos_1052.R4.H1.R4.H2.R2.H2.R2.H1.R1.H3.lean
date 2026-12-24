import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1

-- Credit: @NathanNT
namespace InterruptedRuns

private def breaks (x : ℕ) (l : List ℕ) : ℕ :=
  (((x :: l).zip l).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length

-- Read the list backwards, leaving only the first run uncharged.
private lemma firstRun (P : ℕ → Prop) (A : ℕ)
    (bound : ∀ b k : ℕ, (∀ i < k, P (1 + 2 ^ i * b)) → k ≤ A)
    (l : List ℕ) (x : ℕ) (good : ∀ p ∈ x :: l, 0 < p ∧ P p) :
    ∃ b k : ℕ, x = 1 + 2 ^ k * b ∧ (∀ i ≤ k, P (1 + 2 ^ i * b)) ∧
      l.length ≤ breaks x l * A + k := by
  induction l generalizing x with
  | nil =>
    obtain ⟨hx, hP⟩ := good x (by simp)
    have h : 1 + 2 ^ 0 * (x - 1) = x := by simp; omega
    refine ⟨x - 1, 0, h.symm, ?_, Nat.zero_le _⟩
    intro i hi
    rwa [Nat.eq_zero_of_le_zero hi, h]
  | cons y l ih =>
    obtain ⟨hx, hP⟩ := good x (by simp)
    obtain ⟨b, k, hy, values, len⟩ := ih y (fun p hp => good p (List.mem_cons_of_mem _ hp))
    by_cases h : x + 1 = 2 * y
    · have eq : x = 1 + 2 ^ (k + 1) * b := by
        rw [hy] at h
        rw [pow_succ, mul_comm (2 ^ k), mul_assoc]
        omega
      refine ⟨b, k + 1, eq, ?_, ?_⟩
      · intro i hi
        by_cases e : i = k + 1
        · rwa [e, ← eq]
        exact values i (by omega)
      · have hb : breaks x (y :: l) = breaks y l := by simp [breaks, h]
        rw [hb, List.length_cons]
        omega
    · have h0 : 1 + 2 ^ 0 * (x - 1) = x := by simp; omega
      refine ⟨x - 1, 0, h0.symm, ?_, ?_⟩
      · intro i hi
        rwa [Nat.eq_zero_of_le_zero hi, h0]
      · have hA := bound b (k + 1) (fun i hi => values i (by omega))
        have hb : breaks x (y :: l) = breaks y l + 1 := by simp [breaks, h]
        rw [hb, List.length_cons, Nat.add_mul, one_mul]
        omega

end InterruptedRuns

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1.H3 := by
  intro P A bound l good
  cases l with
  | nil => exact Nat.zero_le _
  | cons x l =>
    obtain ⟨b, k, _, values, len⟩ := InterruptedRuns.firstRun P A bound l x good
    have hA := bound b (k + 1) (fun i hi => values i (by omega))
    change l.length + 1 ≤ (InterruptedRuns.breaks x l + 1) * A
    rw [Nat.add_mul, one_mul]
    omega
