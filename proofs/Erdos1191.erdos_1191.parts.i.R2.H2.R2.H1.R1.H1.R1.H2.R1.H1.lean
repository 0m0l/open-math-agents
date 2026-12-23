import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1_H2_R1

-- Step Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.H1.R1.H2.R1
-- Credit: @survexman
-- Proof: the shell (2^k, 2^(k+1)] splits into 2^(k/4) bins of length b, and Cauchy–Schwarz.

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  have split : ∀ (A : Set ℕ) (a b c : ℕ), a ≤ b → b ≤ c →
      (A ∩ Set.Ioc a c).ncard = (A ∩ Set.Ioc a b).ncard + (A ∩ Set.Ioc b c).ncard := by
    intro A a b c h1 h2
    have he : A ∩ Set.Ioc a c = (A ∩ Set.Ioc a b) ∪ (A ∩ Set.Ioc b c) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨hx, h3, h4⟩
        by_cases hb : x ≤ b
        · exact Or.inl ⟨hx, h3, hb⟩
        · exact Or.inr ⟨hx, by omega, h4⟩
      · rintro (⟨hx, h3, h4⟩ | ⟨hx, h3, h4⟩)
        · exact ⟨hx, h3, by omega⟩
        · exact ⟨hx, by omega, h4⟩
    rw [he, Set.ncard_union_eq]
    · exact Set.disjoint_left.2 fun x hx hy => by
        simp only [Set.mem_inter_iff, Set.mem_Ioc] at hx hy
        omega
  have bins : ∀ (A : Set ℕ) (s b n : ℕ),
      (A ∩ Set.Ioc s (s + n * b)).ncard =
        ∑ t ∈ Finset.range n, (A ∩ Set.Ioc (s + t * b) (s + (t + 1) * b)).ncard := by
    intro A s b n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact split A s (s + n * b) (s + (n + 1) * b) (Nat.le_add_right _ _)
        (by nlinarith)
  intro A k
  simp only
  set m : ℕ := 2 ^ (k / 4) with hm
  set b : ℕ := 2 ^ (k - k / 4) with hb
  have hmb : m * b = 2 ^ k := by
    rw [hm, hb, ← pow_add]
    congr 1
    omega
  have hIcc : ∀ N : ℕ, A ∩ Set.Icc 1 N = A ∩ Set.Ioc 0 N := by
    intro N
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨hx, h1, h2⟩
      exact ⟨hx, by omega, h2⟩
    · rintro ⟨hx, h1, h2⟩
      exact ⟨hx, by omega, h2⟩
  have hdiff : (A ∩ Set.Icc 1 (2 ^ (k + 1))).ncard =
      (A ∩ Set.Icc 1 (2 ^ k)).ncard +
        ∑ t ∈ Finset.range m, (A ∩ Set.Ioc (2 ^ k + t * b) (2 ^ k + (t + 1) * b)).ncard := by
    rw [hIcc, hIcc, ← bins A (2 ^ k) b m]
    have h2 : 2 ^ (k + 1) = 2 ^ k + m * b := by rw [hmb, pow_succ]; ring
    rw [h2]
    exact split A 0 (2 ^ k) (2 ^ k + m * b) (Nat.zero_le _) (Nat.le_add_right _ _)
  have hdiffR : ((A ∩ Set.Icc 1 (2 ^ (k + 1))).ncard : ℝ) - ((A ∩ Set.Icc 1 (2 ^ k)).ncard : ℝ) =
      ∑ t ∈ Finset.range m,
        ((A ∩ Set.Ioc (2 ^ k + t * b) (2 ^ k + (t + 1) * b)).ncard : ℝ) := by
    rw [hdiff]
    push_cast
    ring
  rw [hdiffR]
  have cs := sq_sum_le_card_mul_sum_sq (s := Finset.range m)
    (f := fun t => ((A ∩ Set.Ioc (2 ^ k + t * b) (2 ^ k + (t + 1) * b)).ncard : ℝ))
  rw [Finset.card_range] at cs
  have hbpos : (0 : ℝ) < b := by rw [hb]; positivity
  have hmbR : (2 : ℝ) ^ k = (m : ℝ) * b := by exact_mod_cast hmb.symm
  rw [hmbR, div_le_div_iff₀ (by positivity) hbpos]
  calc (∑ t ∈ Finset.range m,
          ((A ∩ Set.Ioc (2 ^ k + t * b) (2 ^ k + (t + 1) * b)).ncard : ℝ)) ^ 2 * b
      ≤ ((m : ℝ) * ∑ t ∈ Finset.range m,
          ((A ∩ Set.Ioc (2 ^ k + t * b) (2 ^ k + (t + 1) * b)).ncard : ℝ) ^ 2) * b :=
        mul_le_mul_of_nonneg_right cs hbpos.le
    _ = _ := by ring
