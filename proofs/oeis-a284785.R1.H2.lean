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

private theorem common (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ r : ℕ, 0 < r ∧ r ∣ a ∧ r ∣ b ∧
      r = ∏ p ∈ (a.primeFactors ∩ b.primeFactors), p ∧
      ∀ p : ℕ, p.Prime → p ∣ a → (p ∣ r ↔ p ∣ b) := by
  let S := a.primeFactors ∩ b.primeFactors
  let r := ∏ p ∈ S, p
  have ps : ∀ p ∈ S, Nat.Prime p := fun p h =>
    Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1
  have hr : 0 < r := Finset.prod_pos (fun p h => (ps p h).pos)
  refine ⟨r,hr,?_,?_,rfl,?_⟩
  · exact dvd_trans (Finset.prod_dvd_prod_of_subset S _ id Finset.inter_subset_left)
      (Nat.prod_primeFactors_dvd a)
  · exact dvd_trans (Finset.prod_dvd_prod_of_subset S _ id Finset.inter_subset_right)
      (Nat.prod_primeFactors_dvd b)
  intro p hp dp
  have mem : p ∈ r.primeFactors ↔ p ∣ r := by
    rw [Nat.mem_primeFactors_of_ne_zero hr.ne', and_iff_right hp]
  rw [← mem,show r.primeFactors = S from Nat.primeFactors_prod ps,Finset.mem_inter,
    Nat.mem_primeFactors_of_ne_zero ha.ne',Nat.mem_primeFactors_of_ne_zero hb.ne']
  simp [hp,dp]

theorem OMA.solution : OMA.R_oeis_a284785_R1.H2 := by
  classical
  intro greedy f hf E hE even
  by_contra miss
  have pos := hf.1.1
  obtain ⟨N,high⟩ := late hf.1.2.1 E
  let B := (Finset.range (N+1)).sup f + E + 2
  have large : ∃ j p : ℕ, p.Prime ∧ B < p ∧ p ∣ f j := by
    by_contra no
    obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (B+1)
    have fresh (j : ℕ) : ¬ q ∣ f j := fun d => no ⟨j,q,pq,by omega,d⟩
    let V := (Finset.range (B+1)).powerset
    let val := fun S : Finset ℕ => ∏ p ∈ S, p
    obtain ⟨i,hi⟩ := late hf.1.2.1 (q * V.sup val)
    obtain ⟨r,hr,_,_,er,cr⟩ := common (f i) (f (i+1)) (pos _) (pos _)
    have small : r ≤ V.sup val := by
      rw [er]
      apply Finset.le_sup (f := val)
      apply Finset.mem_powerset.mpr
      intro p hp
      obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_inter.mp hp).1
      apply Finset.mem_range.mpr
      by_contra! h
      exact no ⟨i,p,pp,by omega,d⟩
    have le := greedy f hf i (q*r) (Nat.mul_pos pq.pos hr)
      (fun j _ e => fresh j (e.symm ▸ dvd_mul_right q r)) (by
        intro p pp dp
        have ne : ¬ p ∣ q := fun d => fresh i ((Nat.prime_dvd_prime_iff_eq pp pq).mp d ▸ dp)
        rw [pp.dvd_mul,or_iff_right ne,cr p pp dp])
    exact (hi (i+1) (by omega)).not_ge (le.trans (Nat.mul_le_mul_left q small))
  have ex : ∃ j, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ f j := large
  let j := Nat.find ex
  obtain ⟨p,hp,bp,dp⟩ := (show ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ f j from Nat.find_spec ex)
  have lateJ : N < j := by
    by_contra! l
    have bd : f j ≤ (Finset.range (N+1)).sup f :=
      Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
    have := Nat.le_of_dvd (pos _) dp
    unfold B at bp
    omega
  have early : ∀ k, k < j → ¬ p ∣ f k :=
    fun k hk d => Nat.find_min ex hk ⟨p,hp,bp,d⟩
  obtain ⟨i,e⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  rw [e] at dp lateJ early
  have fresh := early i (by omega)
  obtain ⟨r,hr,ra,rb,_,cr⟩ := common (f i) (f (i+1)) (pos _) (pos _)
  have co : p.Coprime r := hp.coprime_iff_not_dvd.mpr (fun d => fresh (dvd_trans d ra))
  have factor : f (i+1) = p*r := by
    apply le_antisymm _ (Nat.le_of_dvd (pos _) (co.mul_dvd_of_dvd_of_dvd dp rb))
    apply greedy f hf i _ (Nat.mul_pos hp.pos hr)
    · intro k l eq
      exact early k (by omega) (eq.symm ▸ dvd_mul_right p r)
    intro q hq dq
    have ne : ¬ q ∣ p := fun d => fresh ((Nat.prime_dvd_prime_iff_eq hq hp).mp d ▸ dq)
    rw [hq.dvd_mul,or_iff_right ne,cr q hq dq]
  have pair := hf.1.2.2 p hp (i+1) dp (.inr fresh)
  have both : p ∣ f (i+2) := pair.1
  have stop : ¬ p ∣ f (i+3) := pair.2
  have big : 2 < p ∧ E < p := by unfold B at bp; omega
  have avoid : ¬ p ∣ E := fun d => big.2.not_ge (Nat.le_of_dvd hE d)
  have bd := high (i+2+1) (by omega)
  apply bd.not_ge
  apply greedy f hf (i+2) E hE (fun k _ eq => miss ⟨k,eq⟩)
  by_cases one : r = 1
  · rw [one,mul_one] at factor
    have le : f (i+2) ≤ 2*p := by
      apply greedy f hf (i+1) (2*p) (Nat.mul_pos (by decide) hp.pos)
      · intro k l eq
        by_cases last : k = i+1
        · rw [last,factor] at eq
          omega
        exact early k (by omega) (eq.symm ▸ dvd_mul_left p 2)
      intro q hq dq
      rw [factor] at dq
      rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp dq]
      exact iff_of_true (dvd_mul_left _ _) both
    have eq : f (i+2) = 2*p := by
      obtain ⟨w,ew⟩ := both
      have hw : w ≠ 1 := by
        intro h
        rw [h,mul_one] at ew
        have := hf.1.2.1 (ew.trans factor.symm)
        omega
      have wp := pos (i+2)
      rw [ew] at wp ⊢
      have : 0 < w := Nat.pos_of_mul_pos_left wp
      exact le_antisymm (ew ▸ le) (by rw [mul_comm 2 p]; exact Nat.mul_le_mul_left p (show 2 ≤ w by omega))
    have cont : 2 ∣ f (i+3) := by
      apply (hf.1.2.2 2 Nat.prime_two (i+2) (by rw [eq]; exact dvd_mul_right _ _) _).1
      right
      rw [show i+2-1 = i+1 by omega,factor]
      exact fun h => big.1.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h)
    intro q hq dq
    rw [eq] at dq
    rcases hq.dvd_mul.mp dq with d|d
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d]
      exact iff_of_true even cont
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp d]
      exact iff_of_false avoid stop
  · have eq : f (i+2) = p := by
      refine le_antisymm ?_ (Nat.le_of_dvd (pos _) both)
      apply greedy f hf (i+1) _ hp.pos
      · intro k l eq
        by_cases last : k = i+1
        · rw [last,factor] at eq
          exact one (Nat.eq_of_mul_eq_mul_left hp.pos (eq.trans (mul_one p).symm))
        exact early k (by omega) (eq.symm ▸ dvd_refl p)
      intro q hq dq
      constructor
      · intro d
        rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp d]
        exact both
      · intro d
        rw [factor] at dq
        rcases hq.dvd_mul.mp dq with h|h
        · exact h
        · exact (stopRun hf.1 hq i (dvd_trans h ra) (dvd_trans h rb) d).elim
    intro q hq dq
    rw [eq] at dq
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp dq]
    exact iff_of_false avoid stop
