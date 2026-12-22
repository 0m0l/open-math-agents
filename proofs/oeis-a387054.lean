import OMAStatements.S_oeis_a387054

open Finset
open OMA.S_oeis_a387054

private lemma greatest_exists {n : ℕ} (hn : 1 < n) : ∃ p, greatestPrimeDivisor p n := by
  let s := n.primeFactors
  have hne : s.Nonempty := Nat.nonempty_primeFactors.mpr hn
  let p := s.max' hne
  have hp := Nat.mem_primeFactors.mp (Finset.max'_mem s hne)
  exact ⟨p, hp.1, hp.2.1, fun q hq hqd =>
    Finset.le_max' s q (hq.mem_primeFactors hqd (by omega))⟩

private lemma upper_bound_needed {a b p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hd : p ∣ intervalProduct a b) (h2 : p^2 ∣ intervalProduct a b) : 2*p ≤ b := by
  by_contra! hb
  have only_multiple (k : ℕ) (hk : k ∈ Icc a b) (hpk : p ∣ k) : k = p := by
    have hmem := mem_Icc.mp hk
    obtain ⟨l,rfl⟩ := hpk
    have hl : l ≠ 0 := by intro h; simp [h] at hmem; omega
    by_cases hl' : l = 1
    · simp [hl']
    have hle : p*2 ≤ p*l := Nat.mul_le_mul_left p (by omega)
    rw [Nat.mul_comm p 2] at hle
    omega
  have hprime := Nat.prime_iff.mp hp
  obtain ⟨k,hk,hpk⟩ := (hprime.dvd_finsetProd_iff (S := Icc a b) id).mp hd
  have hpm : p ∈ Icc a b := only_multiple k hk hpk ▸ hk
  unfold intervalProduct at h2
  rw [← mul_prod_erase (Icc a b) (fun i : ℕ => i) hpm, pow_two] at h2
  have hrest : p ∣ ∏ i ∈ (Icc a b).erase p, i := Nat.dvd_of_mul_dvd_mul_left hp.pos h2
  obtain ⟨j,hj,hpj⟩ := (hprime.dvd_finsetProd_iff (S := (Icc a b).erase p) id).mp hrest
  obtain ⟨hjp,hj'⟩ := mem_erase.mp hj
  exact hjp (only_multiple j hj' hpj)

private lemma bad_contains_no_prime {a b r : ℕ} (hbad : badInterval a b)
    (har : a ≤ r) (hrb : r ≤ b) : ¬ r.Prime := by
  intro hr
  obtain ⟨ha, p, ⟨hp, hpd, hmax⟩, h2⟩ := hbad
  have hrp := hmax r hr (dvd_prod_of_mem id (mem_Icc.mpr ⟨har, hrb⟩))
  have hb := upper_bound_needed ha hp hpd h2
  obtain ⟨q,hq,hpq,hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hqb : q ∈ Icc a b := mem_Icc.mpr ⟨by omega, hq2.trans hb⟩
  exact (not_le_of_gt hpq) (hmax q hq (dvd_prod_of_mem id hqb))

private lemma bad_member_gt_one {n : ℕ} (hn : n ∈ a388654) : 1 < n := by
  obtain ⟨a,b,han,hnb,hbad⟩ := hn
  have ha : 0 < a := hbad.1
  by_contra! h
  have he : a = 1 := by omega
  by_cases hb : 2 ≤ b
  · exact (bad_contains_no_prime hbad (r := 2) (by omega) hb) Nat.prime_two
  have he' : b = 1 := by omega
  obtain ⟨_,p,⟨hp,hd,_⟩,_⟩ := hbad
  have hp1 : p ∣ 1 := by simpa [intervalProduct, he, he'] using hd
  exact hp.ne_one (Nat.dvd_one.mp hp1)

private lemma six_not_bad : 6 ∉ a388654 := by
  rintro ⟨a,b,ha,hb,hbad⟩
  by_cases h5 : a ≤ 5
  · exact (bad_contains_no_prime hbad h5 (by omega)) (by decide : Nat.Prime 5)
  by_cases h7 : 7 ≤ b
  · exact (bad_contains_no_prime hbad (by omega) h7) (by decide : Nat.Prime 7)
  have ha' : a = 6 := by omega
  have hb' : b = 6 := by omega
  obtain ⟨_,p,⟨hp,_,hmax⟩,h2⟩ := hbad
  have hprod : intervalProduct a b = 6 := by simp [intervalProduct, ha', hb']
  rw [hprod] at hmax h2
  have hp3 := hmax 3 (by decide) (by decide)
  have hle := Nat.le_of_dvd (by decide : 0 < 6) h2
  nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a387054.main := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨hbad,hnot⟩ := hn
    have hn := bad_member_gt_one hbad
    by_cases hs : Squarefree n
    · left
      obtain ⟨a,b,ha,hb,hab⟩ := hbad
      exact ⟨hn, bad_contains_no_prime hab ha hb, hs⟩
    · right
      refine ⟨hs, fun h => ?_⟩
      obtain ⟨p,hp⟩ := greatest_exists hn
      exact hnot ⟨p, hp, h p hp.1 hp.2.1⟩
  · intro h
    have hsix : Squarefree (6 : ℕ) :=
      (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
        ⟨(Nat.prime_iff.mp Nat.prime_two).squarefree,
          (Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree⟩
    have hs : (6 : ℕ) ∈ a120944 ∪ a332785 :=
      Or.inl ⟨by decide, by decide, hsix⟩
    rw [← h] at hs
    exact six_not_bad hs.1
