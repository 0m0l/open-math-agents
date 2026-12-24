import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2_H2_R1

-- Credit: @NathanNT
open Finset
open scoped Classical

-- The obstruction in the following lemma is proved here by comparing two powers directly.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H1.R1.H1.R1.lean#L94-L130 (via LTS Wiki)
private lemma large_odd_shift {p a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : p ∣ 2 ^ a + 1) : 2 ≤ ordCompl[2] (1 + p) := by
  by_contra ht
  have pos := Nat.ordCompl_pos 2 (show 1 + p ≠ 0 by omega)
  have he : ordCompl[2] (1 + p) = 1 := by omega
  let m := (1 + p).factorization 2
  have hm : 2 ^ m = 1 + p := by
    have := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rwa [he, mul_one] at this
  have hlarge : 2 ≤ m := by
    by_contra! h
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show m ≤ 1 by omega)
    have := hp.two_le
    norm_num at *
    omega
  have hodd : Odd m := by
    by_contra h
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
    have hz : (2 : ZMod 3) ^ m = 1 + (p : ZMod 3) := by simpa using congrArg (Nat.cast : ℕ → ZMod 3) hm
    rw [hk, ← two_mul, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow] at hz
    have hd3 := (ZMod.natCast_eq_zero_iff p 3).mp (add_left_cancel (hz.symm.trans (add_zero _).symm))
    exact hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd3).symm
  have hp2 : 2 < p := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hlarge
    omega
  have hpm : (2 : ZMod p) ^ m = 1 := by
    have h : (2 : ZMod p) ^ m = 1 + (p : ZMod p) := by simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod p) hm
    simpa using h
  have hpa : (2 : ZMod p) ^ a = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hn : (-1 : ZMod p) = 1 := by
    calc
      _ = ((2 : ZMod p) ^ a) ^ m := by rw [hpa, hodd.neg_one_pow]
      _ = ((2 : ZMod p) ^ m) ^ a := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 1 := by rw [hpm, one_pow]
  have hz : (2 : ZMod p) = 0 := by
    calc
      _ = 1 + 1 := by norm_num
      _ = (-1 : ZMod p) + 1 := by rw [hn]
      _ = 0 := neg_add_cancel (1 : ZMod p)
  exact hp2.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2_H2_R1.H1 := by
  classical
  intro c hoc _
  let fixed := c.primeFactors.biUnion (fun q => (1 + q ^ c.factorization q).primeFactors)
  refine ⟨(insert 3 fixed).card, ?_⟩
  intro a S z U _ _ _ _ _ _ hpr _
  apply card_le_card
  intro p h
  simp only [mem_filter] at h
  obtain ⟨hp, hd, he⟩ := h
  have pr := (hpr p hp).1
  by_cases hp3 : p = 3
  · exact mem_insert.mpr (.inl hp3)
  refine mem_insert.mpr (.inr ?_)
  obtain ⟨q,hq,dq⟩ := (pr.prime.dvd_finsetProd_iff _).mp hd
  have pn := Nat.prime_of_mem_primeFactors hq
  by_cases hq2 : q = 2
  · subst q
    rw [add_comm] at dq
    have large := large_odd_shift pr hp3 dq
    obtain ⟨r, hr, hdiv⟩ := Nat.exists_prime_and_dvd (show ordCompl[2] (1 + p) ≠ 1 by omega)
    have hne : 1 + p ≠ 0 := by omega
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two hne hdiv
    exact (he ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hdiv.trans (Nat.ordCompl_dvd _ _), hne⟩,
      hr.odd_of_ne_two hr2⟩).elim
  · have hc : c ≠ 0 := by obtain ⟨k,hk⟩ := hoc; omega
    have hnd : ¬ q ∣ 2 ^ a := fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq pn Nat.prime_two).mp (pn.dvd_of_dvd_pow h))
    have hqc := (pn.dvd_mul.mp (show q ∣ 2^a*c from Nat.dvd_of_mem_primeFactors hq)).resolve_left hnd
    have ef : z.factorization q = c.factorization q := by
      dsimp [z]
      rw [Nat.factorization_mul (by positivity) hc, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
    rw [ef] at dq
    exact mem_biUnion.mpr ⟨q, Nat.mem_primeFactors.mpr ⟨pn,hqc,hc⟩,
      Nat.mem_primeFactors.mpr ⟨pr,dq,by positivity⟩⟩
