import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1

private theorem pair_bound (b c : ℕ) (hc : c ≤ b) :
    ∃ e : ℕ, 2 ^ e ∣ c.factorial ∧ c.factorial ≤ b ^ (2 * e) := by
  match c with
  | 0 => exact ⟨0, by simp⟩
  | 1 => exact ⟨0, by simp⟩
  | j + 2 =>
    obtain ⟨e, hd, hs⟩ := pair_bound b j (by omega)
    have he : 2 ∣ (j + 2) * (j + 1) := by
      by_cases h : 2 ∣ j + 2
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right (by omega) _
    refine ⟨e + 1, ?_⟩
    rw [Nat.factorial_succ, Nat.factorial_succ, ← Nat.mul_assoc, pow_succ',
      Nat.mul_add 2 e 1, Nat.mul_one, pow_add, Nat.mul_comm (b ^ (2 * e)), pow_two]
    exact ⟨mul_dvd_mul he hd, Nat.mul_le_mul (Nat.mul_le_mul hc (by omega)) hs⟩

private theorem tail_bound (b : ℕ) (l : List ℕ) (hl : ∀ c ∈ l, 1 < c ∧ c ≤ b) :
    ∃ e : ℕ, 2 ^ e ∣ (l.map Nat.factorial).prod ∧
      (l.map Nat.factorial).prod ≤ b ^ (2 * e) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons c l ih =>
    obtain ⟨e, hd, hs⟩ := pair_bound b c (hl c (by simp)).2
    obtain ⟨f, hf, ht⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem c ha))
    refine ⟨e + f, ?_⟩
    rw [List.map_cons, List.prod_cons, pow_add, Nat.mul_add, pow_add]
    exact ⟨mul_dvd_mul hd hf, Nat.mul_le_mul hs ht⟩

private theorem closure (l : List ℕ) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ (l.map Nat.factorial).prod) : p.factorial ∣ (l.map Nat.factorial).prod := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons] at hd ⊢
    rcases hp.dvd_mul.mp hd with h | h
    · exact dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial (hp.dvd_factorial.mp h)) _
    · exact dvd_mul_of_dvd_right (ih h) _

/-- Sylvester's theorem for a block of k consecutive integers above k. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n →
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.descFactorial k

/-- A smooth binomial coefficient after stripping (k+1) through b.
If every prime divisor of the residual cofactor brings along its factorial,
the cofactor must exceed the size allowed by its powers of two. -/
def H2 : Prop :=
  ∀ n k b t e : ℕ, 16 < n → 2 ≤ k → k < b → 7 ≤ b → b ≤ n - k →
    (∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ b) →
    n.choose k = (b.factorial / k.factorial) * t →
    (∀ p : ℕ, p.Prime → p ∣ t → p.factorial ∣ t) →
    2 ^ e ∣ t → b ^ (2 * e) < t

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2.H2 := by
  intro h1 h2 n k b hn hk hb hbn smooth hd l hl eq
  have hkb : k < b := by
    by_contra! h
    obtain ⟨p, hp, hkp, hpd⟩ := h1 n b (by omega) (by omega)
    have hdiv : n.descFactorial b ∣ n.descFactorial k := by
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos (n - k))
      rw [Nat.factorial_mul_descFactorial (by omega : k ≤ n),
        ← Nat.factorial_mul_descFactorial (by omega : b ≤ n)]
      exact mul_dvd_mul (Nat.factorial_dvd_factorial (by omega : n - k ≤ n - b)) (dvd_refl _)
    have hpb := smooth p hp (hpd.trans hdiv)
    omega
  obtain ⟨e, he, hs⟩ := tail_bound b l hl
  apply (Nat.not_lt_of_ge hs) (h2 n k b _ e hn hk hkb hb hbn ?_ ?_ (closure l) he)
  · intro p hp h
    apply smooth p hp
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right h _
  · apply Nat.eq_of_mul_eq_mul_left k.factorial_pos
    rw [← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.mul_assoc,
      Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hkb.le), ← eq, Nat.mul_div_cancel' hd]

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1
