import OMAReductions.R_oeis_a233386_R1_H2_R1

-- Reduction oeis-a233386.R1.H2.R1.H2.R1 of step oeis-a233386.R1.H2.R1.H2
-- Credit: @Hallfred

namespace OMA.R_oeis_a233386_R1_H2_R1_H2_R1


/-- A divisor just above the linear range obtained by adding one small prime. -/
def H1 : Prop := ∀ k n d p : ℕ, 3 ≤ k → k < 700 → 100*k < n →
    (∀ r m : ℕ, r.Prime → n=r*m → r+k ≤ m+1) →
    d ≤ 100*k → p.Prime → p+k ≤ d+1 → 100*k < d*p → d*p ∣ n →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k

/-- The largest divisor in the linear range lies outside both seed intervals.
The remaining factor is composite and each of its primes overshoots the range. -/
def H2 : Prop := ∀ k d c : ℕ, 3 ≤ k → 0 < d → 1 < c → ¬ c.Prime →
    (d ≤ k ∨ (2*k ≤ d ∧ d < 3*k)) → 100*k < c*d →
    (∀ p m : ℕ, p.Prime → c*d=p*m → p+k ≤ m+1) →
    (700 ≤ k → ∀ q : ℕ, q ∣ c*d → 6*k < q → 2^(k/3) < q) →
    (∀ p : ℕ, p.Prime → p ∣ c → 100*k < d*p ∧ d+1 < p+k) →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = c*d ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k

lemma growth (j : ℕ) (hj : 233 ≤ j) : (100*(3*j+2))^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ 2]
    nlinarith [Nat.mul_self_le_mul_self hj]

-- Adapted from @i-qedaudit's lift_large_prime in the parent reduction.
lemma liftFactor {k d c : ℕ} (hc : 0 < c)
    (large : ∀ p : ℕ, p.Prime → p ∣ c → d+1 < p+k)
    (seed : ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = d ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = c*d ∧
      (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k := by
  obtain ⟨x,pos,hs,⟨a,b,ne⟩,t,prod⟩ := seed
  have rest : ∑ j, (x j-1+1) = d := by
    have eq (j) : x j-1+1=x j := Nat.sub_add_cancel (pos j)
    simpa only [eq] using hs
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.mul_one] at rest
  change (∑ j, (x j-1))+k=d at rest
  have val (i : Fin k) : (c*x i).totient=c.totient*(x i).totient := by
    apply Nat.totient_mul
    apply Nat.coprime_of_dvd
    intro p hp hpc hpx
    have le : x i-1 ≤ ∑ j, (x j-1) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (x j-1)) (Finset.mem_univ i)
    have := Nat.le_of_dvd (pos i) hpx
    have := large p hp hpc
    omega
  refine ⟨fun i => c*x i,fun i => Nat.mul_pos hc (pos i),?_,
    ⟨a,b,fun eq => ne (Nat.eq_of_mul_eq_mul_left hc eq)⟩,c.totient*t,?_⟩
  · rw [← Finset.mul_sum,hs]
  · simp_rw [val]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,prod,mul_pow]

theorem main : H1 → H2 → OMA.R_oeis_a233386_R1_H2_R1.H2 := by
  intro small sparse k n hk hn balance gap
  let S := (Finset.range (100*k+1)).filter (fun d => d ∣ n)
  have one : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),one_dvd _⟩
  let d := S.max' ⟨1,one⟩
  have hd : 1 ≤ d := Finset.le_max' S 1 one
  obtain ⟨hr,hdiv⟩ := Finset.mem_filter.mp (S.max'_mem ⟨1,one⟩)
  have upper : d ≤ 100*k := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  change d ∣ n at hdiv
  obtain ⟨c,hc⟩ := hdiv
  rw [Nat.mul_comm] at hc
  have hc1 : 1 < c := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    rw [one_mul] at this
    omega
  have overshoot (p : ℕ) (hp : p.Prime) (hpc : p ∣ c) : 100*k < d*p ∧ d*p ∣ n := by
    have dvd : d*p ∣ n := by rw [hc, Nat.mul_comm c]; exact Nat.mul_dvd_mul_left d hpc
    refine ⟨?_,dvd⟩
    by_contra! h
    have mem : d*p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),dvd⟩
    have le : d*p ≤ d := Finset.le_max' S _ mem
    have := Nat.mul_le_mul_left d hp.two_le
    omega
  by_cases ex : ∃ p : ℕ, p.Prime ∧ p ∣ c ∧ p+k ≤ d+1
  · obtain ⟨p,hp,hpc,hs⟩ := ex
    obtain ⟨lo,dvd⟩ := overshoot p hp hpc
    refine small k n d p hk ?_ hn balance upper hp hs lo dvd
    by_contra! big
    have lb := gap big _ dvd (by omega)
    have ub := growth (k/3) (by omega)
    have hmul := Nat.mul_le_mul (show d ≤ 100*(3*(k/3)+2) by omega)
      (show p ≤ 100*(3*(k/3)+2) by omega)
    rw [sq] at ub
    omega
  have large (p : ℕ) (hp : p.Prime) (hpc : p ∣ c) : d+1 < p+k := by
    by_contra! h
    exact ex ⟨p,hp,hpc,h⟩
  have composite : ¬ c.Prime := by
    intro prime
    exact (large c prime (dvd_refl c)).not_ge (balance c d prime hc)
  rw [hc] at hn balance gap ⊢
  by_cases short : d ≤ k ∨ (2*k ≤ d ∧ d < 3*k)
  · exact sparse k d c hk hd hc1 composite short hn balance gap
      (fun p hp hpc => ⟨(overshoot p hp hpc).1,large p hp hpc⟩)
  apply liftFactor (by omega) large
  by_cases lo : d < 2*k
  · exact OMA.R_oeis_a233386_R1_H2_R1.ones_and_twos (by omega) lo
  · exact OMA.R_oeis_a233386_R1_H2_R1.linear_range k d hk (by omega) upper

end OMA.R_oeis_a233386_R1_H2_R1_H2_R1
