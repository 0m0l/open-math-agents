import OMAStatements.S_mo_192274

open OMA.S_mo_192274

namespace OMA

private def F192274 (x : ℕ) : ℕ := ∑ p ∈ x.primeFactors, p ^ x.factorization p

private lemma l192274_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 2 ≤ f i) :
    ∑ i ∈ s, f i ≤ ∏ i ∈ s, f i ∧ (∑ i ∈ s, f i = 0 ∨ 2 ≤ ∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 2 ≤ f a := hf a (Finset.mem_insert_self a s)
    obtain ⟨h1, h2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hP : 0 < ∏ i ∈ s, f i :=
      Finset.prod_pos (fun i hi => by
        have := hf i (Finset.mem_insert_of_mem hi)
        omega)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    rcases h2 with h2 | h2
    · refine ⟨?_, Or.inr ?_⟩
      · rw [h2]; nlinarith
      · nlinarith
    · refine ⟨?_, Or.inr ?_⟩
      · nlinarith
      · nlinarith

private lemma l192274_pp_ge_two {c p : ℕ} (hc : c ≠ 0) (hp : p ∈ c.primeFactors) :
    2 ≤ p ^ c.factorization p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hv : 0 < c.factorization p :=
    hpp.factorization_pos_of_dvd hc (Nat.dvd_of_mem_primeFactors hp)
  calc 2 ≤ p := hpp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ c.factorization p := Nat.pow_le_pow_right hpp.pos hv

private lemma l192274_F_le {c : ℕ} (hc : c ≠ 0) : F192274 c ≤ c := by
  have h := (l192274_sum_le_prod c.primeFactors (fun p => p ^ c.factorization p)
    (fun p hp => l192274_pp_ge_two hc hp)).1
  have hprod : ∏ p ∈ c.primeFactors, p ^ c.factorization p = c := by
    have := Nat.prod_factorization_pow_eq_self hc
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this
  rw [hprod] at h
  exact h

private lemma l192274_F_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    F192274 (Nat.lcm a b) ≤ F192274 a + F192274 b := by
  classical
  have hsub : (Nat.lcm a b).primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have h2 : p ∣ a * b := hd.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    rcases (Nat.Prime.dvd_mul hpp).mp h2 with h | h
    · exact Finset.mem_union.mpr (Or.inl (Nat.mem_primeFactors.mpr ⟨hpp, h, ha⟩))
    · exact Finset.mem_union.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hpp, h, hb⟩))
  have hpt : ∀ p ∈ (Nat.lcm a b).primeFactors,
      p ^ (Nat.lcm a b).factorization p ≤
        (if p ∈ a.primeFactors then p ^ a.factorization p else 0) +
        (if p ∈ b.primeFactors then p ^ b.factorization p else 0) := by
    intro p hp
    have hfl : (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) := by
      rw [Nat.factorization_lcm ha hb]
      rfl
    have hne : (Nat.lcm a b).factorization p ≠ 0 := by
      have h := hp
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at h
      exact h
    rw [hfl] at hne ⊢
    rcases le_total (b.factorization p) (a.factorization p) with h | h
    · rw [max_eq_left h] at hne ⊢
      have hpa : p ∈ a.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hne
      rw [if_pos hpa]
      omega
    · rw [max_eq_right h] at hne ⊢
      have hpb : p ∈ b.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hne
      rw [if_pos hpb]
      omega
  calc F192274 (Nat.lcm a b)
      = ∑ p ∈ (Nat.lcm a b).primeFactors, p ^ (Nat.lcm a b).factorization p := rfl
    _ ≤ ∑ p ∈ a.primeFactors ∪ b.primeFactors,
          ((if p ∈ a.primeFactors then p ^ a.factorization p else 0) +
            (if p ∈ b.primeFactors then p ^ b.factorization p else 0)) :=
        (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset hsub)
    _ = F192274 a + F192274 b := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
          Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
        rfl

private lemma l192274_F_multiset (s : Multiset ℕ) (hs : ∀ x ∈ s, 2 ≤ x) :
    F192274 s.lcm ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [F192274]
  | cons a s ih =>
    have ha : 2 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 2 ≤ x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hl : s.lcm ≠ 0 := by
      rw [Ne, Multiset.lcm_eq_zero_iff]
      intro h
      have := hs' 0 h
      omega
    rw [Multiset.lcm_cons, Multiset.sum_cons]
    have h1 : GCDMonoid.lcm a s.lcm = Nat.lcm a s.lcm := rfl
    rw [h1]
    calc F192274 (Nat.lcm a s.lcm) ≤ F192274 a + F192274 s.lcm :=
          l192274_F_lcm (by omega) hl
      _ ≤ a + s.sum := Nat.add_le_add (l192274_F_le (by omega)) (ih hs')

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_192274.main := by
  intro n k
  classical
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨orderOf_pos σ, ?_⟩
    have h := OMA.l192274_F_multiset σ.cycleType
      (fun x hx => Equiv.Perm.two_le_of_mem_cycleType hx)
    rw [Equiv.Perm.lcm_cycleType] at h
    have h2 := Equiv.Perm.sum_cycleType_le σ
    rw [Fintype.card_fin] at h2
    exact h.trans h2
  · rintro ⟨hk, hF⟩
    have hk0 : k ≠ 0 := hk.ne'
    let m : Multiset ℕ := k.primeFactors.val.map (fun p => p ^ k.factorization p)
    have hm : ∃ g : Equiv.Perm (Fin n), g.cycleType = m := by
      rw [Equiv.Perm.exists_with_cycleType_iff]
      refine ⟨?_, ?_⟩
      · rw [Fintype.card_fin]
        exact hF
      · intro a ha
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
        exact OMA.l192274_pp_ge_two hk0 hp
    obtain ⟨g, hg⟩ := hm
    refine ⟨g, ?_⟩
    rw [← Equiv.Perm.lcm_cycleType, hg]
    have hlcm : m.lcm = k.primeFactors.lcm (fun p => p ^ k.factorization p) :=
      Finset.lcm_def.symm
    rw [hlcm, Finset.lcm_eq_prod]
    · have := Nat.prod_factorization_pow_eq_self hk0
      rw [Finsupp.prod, Nat.support_factorization] at this
      exact this
    · intro p hp q hq hne
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hqp := Nat.prime_of_mem_primeFactors hq
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp hqp).mpr hne)
