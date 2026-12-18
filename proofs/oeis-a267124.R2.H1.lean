import OMAReductions.R_oeis_a267124_R2

open Finset OMA.S_oeis_a267124

private def Covers (n : ℕ) : Prop :=
  ∀ k ≤ ∑ d ∈ n.divisors, d, ∃ s ⊆ n.divisors, ∑ d ∈ s, d = k

private theorem two_sum (a : ℕ) :
    (∑ d ∈ (2 ^ a : ℕ).divisors, d) + 1 = 2 ^ (a + 1) := by
  simp only [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ _ (a + 1)]
    omega

private theorem two_represent (a k : ℕ) (hk : k < 2 ^ (a + 1)) :
    ∃ s ⊆ (2 ^ a : ℕ).divisors, ∑ d ∈ s, d = k := by
  induction a generalizing k with
  | zero =>
    norm_num at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ a ih =>
    let t : ℕ := 2 ^ (a + 1)
    have ht : 0 < t := pow_pos (by decide) _
    have hsub : (2 ^ a : ℕ).divisors ⊆ t.divisors :=
      Nat.divisors_subset_of_dvd ht.ne' (pow_dvd_pow _ (by omega : a ≤ a + 1))
    by_cases h : k < t
    · obtain ⟨s, hs, he⟩ := ih k h
      exact ⟨s, hs.trans hsub, he⟩
    · have hk' : k < t * 2 := by simpa only [pow_succ _ (a + 1)] using hk
      obtain ⟨s, hs, he⟩ := ih (k - t) (by change k - t < t; omega)
      have hn : t ∉ s := by
        intro hmem
        have hle := Nat.le_of_dvd (by positivity : 0 < 2 ^ a) (Nat.mem_divisors.mp (hs hmem)).1
        dsimp [t] at hle
        rw [pow_succ] at hle
        have : 0 < (2 : ℕ) ^ a := by positivity
        omega
      refine ⟨insert t s, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, ht.ne'⟩) (hs.trans hsub), ?_⟩
      rw [sum_insert hn, he]
      omega

private theorem two_covers (a : ℕ) : Covers (2 ^ a) := by
  intro k hk
  apply two_represent
  have := two_sum a
  omega

private theorem split_amount {q S k : ℕ} (hq : 0 < q) (hqS : q ≤ S + 1)
    (hk : k ≤ S * (1 + q)) :
    ∃ u ≤ S, ∃ v ≤ S, u + q * v = k := by
  by_cases h : k / q ≤ S
  · refine ⟨k % q, ?_, k / q, h, Nat.mod_add_div _ _⟩
    have := Nat.mod_lt k hq
    omega
  · have hle := Nat.mul_le_mul_left q (show S ≤ k / q by omega)
    have he := Nat.mod_add_div k q
    have hbound : k ≤ S + q * S := by simpa [Nat.mul_add, Nat.mul_comm] using hk
    exact ⟨k - q * S, by omega, S, le_rfl, by omega⟩

private theorem append_prime {n q : ℕ} (hn : n ≠ 0) (hp : q.Prime)
    (hc : q.Coprime n) (h : Covers n) (hnext : q ≤ (∑ d ∈ n.divisors, d) + 1) :
    Covers (n * q) := by
  intro k hk
  rw [hc.symm.sum_divisors_mul, hp.divisors] at hk
  have h1 : 1 ∉ ({q} : Finset ℕ) := by simpa using hp.ne_one.symm
  rw [sum_insert h1, sum_singleton] at hk
  obtain ⟨u, hu, v, hv, he⟩ := split_amount hp.pos hnext hk
  obtain ⟨A, hA, hsumA⟩ := h u hu
  obtain ⟨B, hB, hsumB⟩ := h v hv
  have hnd := mul_ne_zero hn hp.ne_zero
  have hdis : Disjoint A (B.image (q * ·)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hd'
    exact (hp.coprime_iff_not_dvd.mp hc)
      (dvd_trans (dvd_mul_right q b) (Nat.mem_divisors.mp (hA hd)).1)
  refine ⟨A ∪ B.image (q * ·), ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with ha | hb
    · exact Nat.divisors_subset_of_dvd hnd (dvd_mul_right n q) (hA ha)
    · obtain ⟨b, hbmem, rfl⟩ := Finset.mem_image.mp hb
      apply Nat.mem_divisors.mpr
      exact ⟨by simpa [Nat.mul_comm] using Nat.mul_dvd_mul_left q (Nat.mem_divisors.mp (hB hbmem)).1, hnd⟩
  · rw [sum_union hdis, Finset.sum_image (fun _ _ _ _ heq => Nat.mul_left_cancel hp.pos heq),
      ← Finset.mul_sum, hsumA, hsumB, he]

private theorem chain_covers (a : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hchain : ∀ q ∈ P, q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ P.filter (· < q), s).divisors, d) + 1) :
    Covers (2 ^ a * ∏ s ∈ P, s) := by
  induction P using Finset.induction_on_max with
  | empty => simpa using two_covers a
  | insert q P hlt ih =>
    have hq := hP q (mem_insert_self ..)
    have hsmall : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => hP p (mem_insert_of_mem hp)
    have prev := ih hsmall (by
      intro p hp
      have hqp : ¬ q < p := (hlt p hp).asymm
      simpa [filter_insert, hqp] using hchain p (mem_insert_of_mem hp))
    have bound := hchain q (mem_insert_self ..)
    simp only [filter_insert, lt_irrefl, ↓reduceIte, Finset.filter_true_of_mem hlt] at bound
    have hcop : q.Coprime (2 ^ a * ∏ s ∈ P, s) := by
      apply Nat.Coprime.mul_right
      · exact ((Nat.coprime_primes hq.1 Nat.prime_two).mpr hq.2).pow_right a
      · exact Nat.coprime_prod_right_iff.mpr fun p hp =>
          (Nat.coprime_primes hq.1 (hsmall p hp).1).mpr (hlt p hp).ne'
    have hpos : 0 < ∏ s ∈ P, s := Finset.prod_pos fun p hp => (hsmall p hp).1.pos
    have hnot : q ∉ P := fun hh => (hlt q hh).false
    rw [prod_insert hnot, Nat.mul_comm q, ← Nat.mul_assoc]
    exact append_prime (by positivity) hq.1 hcop prev bound

private theorem missing_power (b r : ℕ) (hr : 1 < r)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ (b + 1) < q) :
    ¬ IsPractical (2 ^ b * r) := by
  intro h
  have hle : 2 ^ (b + 1) ≤ 2 ^ b * r := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ hr
  obtain ⟨s, hsub, hsum⟩ := h.2 _ (pow_pos (by decide : 0 < (2 : ℕ)) _) hle
  have hs : s ⊆ (2 ^ b : ℕ).divisors := by
    intro d hd
    have hdle : d ≤ 2 ^ (b + 1) := hsum ▸ Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    have hdpos := Nat.pos_of_mem_divisors (hsub hd)
    have hc : d.Coprime r := Nat.coprime_of_dvd fun p hp hpd hpr =>
      (not_lt_of_ge (le_trans (Nat.le_of_dvd hdpos hpd) hdle)) (hlarge p hp hpr)
    exact Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_right (Nat.mem_divisors.mp (hsub hd)).1, by positivity⟩
  have hsumle := Finset.sum_le_sum_of_subset (f := id) hs
  change (∑ d ∈ s, d) ≤ ∑ d ∈ (2 ^ b : ℕ).divisors, d at hsumle
  have := two_sum b
  omega

theorem OMA.solution : OMA.R_oeis_a267124_R2.H1 := by
  intro a r ha hodd hsf hlarge hchain
  have h2r := Nat.coprime_two_left.mpr hodd
  have hcov : Covers (2 ^ a * r) := by
    have h := chain_covers a r.primeFactors (by
      intro p hp
      refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
      rintro rfl
      exact (Nat.prime_two.coprime_iff_not_dvd.mp h2r) (Nat.dvd_of_mem_primeFactors hp))
      (fun q hq => hchain q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))
    rwa [Nat.prod_primeFactors_of_squarefree hsf] at h
  constructor
  · have hr := hsf.ne_zero
    have hpos : 0 < 2 ^ a * r := by positivity
    refine ⟨hpos, fun k _ hk => hcov k (hk.trans ?_)⟩
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hpos.ne'⟩)
  · intro p hp hsq
    have heq : p = 2 := by
      by_contra hne
      have hc := ((Nat.coprime_primes hp Nat.prime_two).mpr hne).pow_left 2
      have hd := (hc.pow_right a).dvd_of_dvd_mul_left hsq
      exact Nat.squarefree_iff_prime_squarefree.mp hsf p hp (by simpa [pow_two] using hd)
    subst p
    have hd := (h2r.pow_left 2).dvd_of_dvd_mul_right hsq
    have ha2 : 2 ≤ a := by
      by_contra! hlt
      have : a = 1 := by omega
      norm_num [this] at hd
    obtain ⟨hr, hpr⟩ := hlarge ha2
    cases a with
    | zero => omega
    | succ b =>
      have hdiv : 2 ^ (b + 1) * r / 2 = 2 ^ b * r := by
        rw [pow_succ]
        exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)
      rw [hdiv]
      exact missing_power b r hr hpr
