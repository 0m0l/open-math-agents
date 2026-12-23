import OMAReductions.R_oeis_a284785_R1

open OMA.S_oeis_a284785

private theorem stopRun {f : ℕ → ℕ} (hf : Valid f) {p : ℕ} (hp : p.Prime)
    (i : ℕ) (h : p ∣ f i) (j : p ∣ f (i+1)) : ¬ p ∣ f (i+2) := by
  induction i with
  | zero => exact (hf.2.2 p hp 0 h (.inl rfl)).2
  | succ i ih =>
    by_cases old : p ∣ f i
    · exact (ih old h j).elim
    exact (hf.2.2 p hp (i+1) h (.inr old)).2

private theorem late {f : ℕ → ℕ} (h : Function.Injective f) (M : ℕ) :
    ∃ N : ℕ, ∀ j, N < j → M < f j := by
  have fin := (Set.finite_Iic M).preimage h.injOn
  obtain ⟨N,hN⟩ := fin.bddAbove
  exact ⟨N,fun j hj => lt_of_not_ge (fun l => hj.not_ge (hN (show j ∈ f ⁻¹' Set.Iic M from l)))⟩

theorem OMA.solution : OMA.R_oeis_a284785_R1.H3 := by
  intro greedy even f hf
  have directed (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
      (ma : a ∉ Set.range f) (mb : b ∉ Set.range f) :
      a.primeFactors ⊆ b.primeFactors := by
    intro q hq
    obtain ⟨pq,qa,_⟩ := Nat.mem_primeFactors.mp hq
    by_contra absent
    have qb : ¬q ∣ b := fun d => absent (Nat.mem_primeFactors.mpr ⟨pq,d,hb.ne'⟩)
    have nb : ¬2 ∣ b := fun d => mb (even f hf b hb d)
    have ne : q ≠ 2 := by
      intro eq
      rw [eq] at qa
      exact ma (even f hf a ha qa)
    obtain ⟨N,high⟩ := late hf.1.2.1 (a+b)
    let k := (Finset.range (N+1)).sup f + 1
    have miss : q^k ∉ Set.range f := by
      rintro ⟨i,hi⟩
      have gt : N < i := by
        by_contra! h
        have small : f i < k := Nat.lt_succ_of_le
          (Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega)))
        rw [hi] at small
        exact small.not_ge (Nat.lt_pow_self pq.one_lt).le
      have only (p : ℕ) (hp : p.Prime) (d : p ∣ f i) : p = q := by
        rw [hi] at d
        exact (Nat.prime_dvd_prime_iff_eq hp pq).mp (hp.dvd_of_dvd_pow d)
      have bound := high (i+1) (by omega)
      by_cases d : q ∣ f (i+1)
      · have := greedy f hf i a ha (fun j _ e => ma ⟨j,e⟩) (by
          intro p pp dp
          rw [only p pp dp]
          exact iff_of_true qa d)
        omega
      · have := greedy f hf i b hb (fun j _ e => mb ⟨j,e⟩) (by
          intro p pp dp
          rw [only p pp dp]
          exact iff_of_false qb d)
        omega
    obtain ⟨M,hi⟩ := late hf.1.2.1 (q^k+b)
    let t := (Finset.range (M+1)).sup f + 1
    have tw : 2 ∣ 2^t*q := dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _
    obtain ⟨i,eq⟩ := even f hf _ (Nat.mul_pos (by positivity) pq.pos) tw
    have gt : M < i := by
      by_contra! h
      have small : f i < t := Nat.lt_succ_of_le
        (Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega)))
      rw [eq] at small
      exact small.not_ge (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ pq.pos))
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
    have two : 2 ∣ f (j+1) := eq.symm ▸ tw
    have only (p : ℕ) (hp : p.Prime) (d : p ∣ f (j+1)) : p = 2 ∨ p = q := by
      rw [eq] at d
      rcases hp.dvd_mul.mp d with h|h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      · exact .inr ((Nat.prime_dvd_prime_iff_eq hp pq).mp h)
    have old : 2 ∣ f j := by
      by_contra new
      have g := greedy f hf j (q^k) (pow_pos pq.pos _) (fun l _ e => miss ⟨l,e⟩) (by
        intro p pp dp
        constructor
        · intro h
          rw [(Nat.prime_dvd_prime_iff_eq pp pq).mp (pp.dvd_of_dvd_pow h),eq]
          exact dvd_mul_left _ _
        · intro h
          rcases only _ pp h with rfl|e
          · exact (new dp).elim
          · rw [e]
            exact dvd_pow_self _ (Nat.succ_ne_zero _))
      have := hi _ gt
      omega
    have out := stopRun hf.1 Nat.prime_two j old two
    have bound := hi (j+1+1) (by omega)
    by_cases next : q ∣ f (j+2)
    · have := greedy f hf (j+1) (q^k) (pow_pos pq.pos _) (fun l _ e => miss ⟨l,e⟩) (by
        intro p pp dp
        rcases only _ pp dp with e|e
        · rw [e]
          exact iff_of_false (fun h => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pq).mp
            (Nat.prime_two.dvd_of_dvd_pow h)).symm) out
        · rw [e]
          exact iff_of_true (dvd_pow_self _ (Nat.succ_ne_zero _)) next)
      omega
    · have := greedy f hf (j+1) b hb (fun l _ e => mb ⟨l,e⟩) (by
        intro p pp dp
        rcases only _ pp dp with e|e
        · rw [e]; exact iff_of_false nb out
        · rw [e]; exact iff_of_false qb next)
      omega
  intro a b ha hb ma mb
  exact Finset.Subset.antisymm (directed a b ha hb ma mb) (directed b a hb ha mb ma)
