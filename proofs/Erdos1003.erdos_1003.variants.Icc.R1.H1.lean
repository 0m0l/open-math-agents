import OMAReductions.R_Erdos1003_erdos_1003_variants_Icc_R1

/-!
# Step `Erdos1003.erdos_1003.variants.Icc.R1.H1`

Derives infinitely many `k`-runs of equal Euler totient values from the prime-factor
cross-multiplication hypothesis using `Nat.totient_mul_prod_primeFactors` and adjacent telescoping.
-/

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_variants_Icc_R1.H1 := by
  intro h k hk
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hnN, _, hstep⟩ := h k hk (N + 1)
  have hadj : ∀ i < k, Nat.totient (n + i) = Nat.totient (n + i + 1) := by
    intro i hi
    have haP : 0 < ∏ p ∈ (n + i).primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hbP : 0 < ∏ q ∈ (n + i + 1).primeFactors, q :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    apply Nat.eq_of_mul_eq_mul_right (mul_pos haP hbP)
    calc
      (n + i).totient * ((∏ p ∈ (n + i).primeFactors, p) * ∏ q ∈ (n + i + 1).primeFactors, q)
        = ((n + i).totient * ∏ p ∈ (n + i).primeFactors, p) * ∏ q ∈ (n + i + 1).primeFactors, q := by
            ring
      _ = (n + i) * (∏ p ∈ (n + i).primeFactors, (p - 1)) * ∏ q ∈ (n + i + 1).primeFactors, q := by
            rw [Nat.totient_mul_prod_primeFactors]
      _ = (n + i + 1) * (∏ q ∈ (n + i + 1).primeFactors, (q - 1)) * ∏ p ∈ (n + i).primeFactors, p :=
            hstep i hi
      _ = ((n + i + 1).totient * ∏ q ∈ (n + i + 1).primeFactors, q) * ∏ p ∈ (n + i).primeFactors, p := by
            rw [Nat.totient_mul_prod_primeFactors]
      _ = (n + i + 1).totient * ((∏ p ∈ (n + i).primeFactors, p) * ∏ q ∈ (n + i + 1).primeFactors, q) := by
            ring
  have hall : ∀ i ≤ k, Nat.totient n = Nat.totient (n + i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        have hlt : j < k := Nat.lt_of_succ_le hj
        calc
          Nat.totient n = Nat.totient (n + j) := ih (Nat.le_of_lt hlt)
          _ = Nat.totient (n + j + 1) := hadj j hlt
          _ = Nat.totient (n + (j + 1)) := by ring_nf
  refine ⟨n, ?_, by omega⟩
  intro i hi
  exact hall i hi.2
