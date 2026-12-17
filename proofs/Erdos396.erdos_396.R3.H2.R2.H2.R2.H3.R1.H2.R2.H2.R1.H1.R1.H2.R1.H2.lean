import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1

/-!
Use the logarithm of T! to sum over primes. This keeps the digit
weights integral and avoids any estimate on the distribution of primes.
-/

open Finset

private lemma log_weight {p T : ℕ} (hp : p.Prime) (ht : 0 < T) :
    Nat.log 2 T + 1 ≤ 2 * (Nat.log p T + 1) * Nat.log 2 p := by
  have hp1 : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide)
    (by simpa using hp.two_le)
  have h : T < 2 ^ ((Nat.log 2 p + 1) * (Nat.log p T + 1)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self hp.one_lt T).trans_le
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le _)
  have hlt := Nat.log_lt_of_lt_pow ht.ne' h
  calc
    _ ≤ (Nat.log 2 p + 1) * (Nat.log p T + 1) := hlt
    _ ≤ (2 * Nat.log 2 p) * (Nat.log p T + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- Summing a per-prime estimate against the prime exponents of T!. -/
private lemma weighted_sum {T : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} (ht : 0 < T)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ T)
    (hf : ∀ p ∈ S, 2 * (Nat.log p T + 1) * f p ≤ T / p) :
    ∑ p ∈ S, f p ≤ T := by
  have sub : S ⊆ T.factorial.primeFactors := by
    intro p h
    obtain ⟨hp, ht'⟩ := hs p h
    exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_factorial.mpr ht', Nat.factorial_ne_zero _⟩
  apply Nat.le_of_mul_le_mul_right (c := Nat.log 2 T + 1) _ (by omega)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [sum_mul, ← prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ S, p ^ T.factorial.factorization p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p h
      have hp := (hs p h).1
      have hfac : T / p ≤ T.factorial.factorization p := by
        have hmul := (Nat.factorization_le_iff_dvd
          (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero T)).mpr
          (Nat.factorial_dvd_factorial (Nat.mul_div_le T p)) p
        rw [Nat.factorization_factorial_mul hp] at hmul
        omega
      calc
        _ ≤ 2 ^ (f p * (2 * (Nat.log p T + 1) * Nat.log 2 p)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (log_weight hp ht))
        _ = (2 ^ Nat.log 2 p) ^ (2 * (Nat.log p T + 1) * f p) := by
          rw [← pow_mul]; congr 1; ring
        _ ≤ p ^ (2 * (Nat.log p T + 1) * f p) :=
          Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp.ne_zero) _
        _ ≤ _ := Nat.pow_le_pow_right hp.pos ((hf p h).trans hfac)
    _ ≤ ∏ p ∈ T.factorial.primeFactors, p ^ T.factorial.factorization p := by
      apply prod_le_prod_of_subset_of_one_le' sub
      intro p h _
      exact Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp h).1.pos
    _ = T.factorial := (Nat.prod_primeFactors_pow_factorization
      (Nat.factorial_ne_zero T)).symm
    _ ≤ T ^ T := Nat.factorial_le_pow T
    _ ≤ (2 ^ (Nat.log 2 T + 1)) ^ T :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le _
    _ = _ := by rw [← pow_mul, mul_comm]

private lemma geometric (n : ℕ) (hn : 5 ≤ n) : n^2 * 2^n ≤ 4 * 3^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have step : (n+1)^2 * 2 ≤ n^2 * 3 := by nlinarith
    rw [pow_succ 2, pow_succ 3]
    calc
      _ = ((n+1)^2 * 2) * 2^n := by ring
      _ ≤ n^2 * 3 * 2^n := Nat.mul_le_mul_right _ step
      _ = n^2 * 2^n * 3 := by ring
      _ ≤ 4 * 3^n * 3 := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

private lemma shrink {C n p : ℕ} (hp : 3 ≤ p) (hn : 48*C+5 ≤ n) :
    4*C*(n+2) * ((p+1)/2)^n ≤ p^n := by
  have hx : 4*C*(n+2)*4 ≤ n^2 := by
    have := Nat.mul_le_mul_left (16*C) (show n+2 ≤ 3*n by omega)
    have := Nat.mul_le_mul_right n (show 48*C ≤ n by omega)
    nlinarith
  have hy : 4*C*(n+2) * 2^n ≤ 3^n := by
    apply Nat.le_of_mul_le_mul_left (c := 4) _ (by decide)
    rw [← mul_assoc, mul_comm 4 (4*C*(n+2))]
    exact (Nat.mul_le_mul_right _ hx).trans (geometric n (by omega))
  apply Nat.le_of_mul_le_mul_right (c := 3^n) _ (by positivity)
  calc
    _ = 4*C*(n+2) * (((p+1)/2) * 3)^n := by rw [mul_pow]; ring
    _ ≤ 4*C*(n+2) * (2*p)^n := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)
    _ = 4*C*(n+2) * 2^n * p^n := by rw [mul_pow]; ring
    _ ≤ 3^n * p^n := Nat.mul_le_mul_right _ hy
    _ = _ := mul_comm _ _

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro k D _
  let L := 48 * (D*(k+1)) + 6
  refine ⟨L, by unfold L; omega, 1, ?_⟩
  intro T ht
  rw [mul_sum]
  apply weighted_sum ht
  · intro p h
    obtain ⟨h1,h2,_,_⟩ := mem_filter.mp h
    exact ⟨h2,Nat.lt_succ_iff.mp (mem_range.mp h1)⟩
  intro p h
  obtain ⟨_, hp, hp3, hL⟩ := mem_filter.mp h
  let n := Nat.log p T - 1
  have hr : L ≤ Nat.log p T := Nat.le_log_of_pow_le hp.one_lt hL
  have he : Nat.log p T = n + 1 := by unfold n L at *; omega
  have hs := shrink (C := D*(k+1)) (n := n) hp3 (by unfold L at hr; omega)
  let a := T / p ^ Nat.log p T
  have ha : a + 1 ≤ 2*a := by
    have had : 1 ≤ a := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr
      (by rw [one_mul]; exact Nat.pow_log_le_self _ (by omega))
    omega
  apply (Nat.le_div_iff_mul_le hp.pos).mpr
  change 2 * (Nat.log p T + 1) * (D * ((a+1)*((k+1)*((p+1)/2)^n))) * p ≤ T
  calc
    _ ≤ 2 * (Nat.log p T + 1) * (D * ((2*a)*((k+1)*((p+1)/2)^n))) * p := by
      gcongr
    _ = a * (4*(D*(k+1))*(n+2) * ((p+1)/2)^n) * p := by rw [he]; ring
    _ ≤ a * p^n * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ = a * p ^ Nat.log p T := by rw [he, pow_succ, mul_assoc]
    _ ≤ T := Nat.div_mul_le_self _ _
