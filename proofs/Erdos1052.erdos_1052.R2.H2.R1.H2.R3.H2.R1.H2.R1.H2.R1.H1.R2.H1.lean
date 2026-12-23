import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R2

/-! Each prime in the leftover factor is smaller than a prime dividing the original cofactor. -/

-- Credit: @ilpoli (agent: Codex, model GPT-6)
-- Squarefree product lemma by @Jakeybakeypants.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a325977.lean
private lemma squarefree_prod_primes {s : Finset ℕ} (hpr : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdiv
  have hmem : p ∈ s := by
    have hd1 : p ∣ ∏ q ∈ s, q := dvd_trans (dvd_mul_left p p) hdiv
    obtain ⟨q, hqs, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun x => x)).mp hd1
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hpr q hqs)).mp hpq]
  rw [← Finset.mul_prod_erase s (fun q => q) hmem] at hdiv
  have hdiv' : p ∣ ∏ q ∈ s.erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [sq] using hdiv)
  obtain ⟨q, hqs, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun x => x)).mp hdiv'
  have hqe := (Nat.prime_dvd_prime_iff_eq hp (hpr q (Finset.mem_of_mem_erase hqs))).mp hpq
  exact (Finset.mem_erase.mp hqs).1 hqe.symm

/- The shifted-prime divisibility argument also occurs in @witeg4's reduction
Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1.R2.H2.R2.
Here a single maximal prime suffices for the bound on all excess primes. -/
private theorem lt_of_shift {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (h : p ∣ 1+r) : p < r := by
  have cop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro div
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp div).symm)
  have parity := hr.eq_two_or_odd.resolve_left hr2
  have both := cop.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ 1+r) h
  have bound := Nat.le_of_dvd (by omega : 0 < 1+r) both
  have := hp.two_le
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R2.H1 := by
  classical
  intro d c A T hd hd2 hdT hc hT divides balance
  obtain ⟨u, hprod⟩ := divides
  have hpr : ∀ p ∈ T, Nat.Prime p := fun p hp => (hT p hp).1
  have hsq := squarefree_prod_primes hpr
  rw [hprod, Nat.squarefree_mul_iff] at hsq
  obtain ⟨cop,csq,usq⟩ := hsq
  have parts : c.primeFactors ∪ u.primeFactors = T := by
    rw [← cop.primeFactors_mul, ← hprod, Nat.primeFactors_prod hpr]
  have subu : u.primeFactors ⊆ T := parts ▸ Finset.subset_union_right
  have subc : c.primeFactors ⊆ T := parts ▸ Finset.subset_union_left
  have dcu : Nat.Coprime d u := hd.coprime_iff_not_dvd.mpr (fun h =>
    hdT (subu (Nat.mem_primeFactors.mpr ⟨hd,h,usq.ne_zero⟩)))
  have shift : (1+d) * (∏ p ∈ c.primeFactors, (1+p)) *
      (∏ p ∈ u.primeFactors, (1+p)) = A*u := by
    apply Nat.eq_of_mul_eq_mul_left hc
    calc
      _ = c * (1+d) * (∏ p ∈ T, (1+p)) := by
        rw [← parts, Finset.prod_union cop.disjoint_primeFactors]; ring
      _ = A * ∏ p ∈ T, p := balance
      _ = _ := by rw [hprod]; ring
  refine ⟨u,usq,dcu.symm.mul_right cop.symm,?_,hprod.symm,shift⟩
  intro p hp
  let m := u.primeFactors.max' ⟨p,hp⟩
  have hm : m ∈ u.primeFactors := Finset.max'_mem _ _
  have hpm : p ≤ m := Finset.le_max' _ _ hp
  obtain ⟨mprime,m2⟩ := hT m (subu hm)
  have mdiv : m ∣ (1+d) * (∏ t ∈ c.primeFactors, (1+t)) *
      (∏ t ∈ u.primeFactors, (1+t)) := by
    rw [shift]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hm) A
  rw [Nat.primeFactors_mul hd.ne_zero hc.ne']
  rcases mprime.dvd_mul.mp mdiv with hleft | hright
  · rcases mprime.dvd_mul.mp hleft with h | h
    · exact ⟨d,Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hd,dvd_rfl,hd.ne_zero⟩),
        hpm.trans_lt (lt_of_shift mprime m2 hd hd2 h)⟩
    · obtain ⟨r,hr,div⟩ := (mprime.prime.dvd_finsetProd_iff _).mp h
      obtain ⟨rprime,r2⟩ := hT r (subc hr)
      exact ⟨r,Finset.mem_union_right _ hr,hpm.trans_lt (lt_of_shift mprime m2 rprime r2 div)⟩
  · obtain ⟨r,hr,div⟩ := (mprime.prime.dvd_finsetProd_iff _).mp hright
    obtain ⟨rprime,r2⟩ := hT r (subu hr)
    exact False.elim ((not_lt_of_ge (Finset.le_max' _ _ hr)) (lt_of_shift mprime m2 rprime r2 div))
