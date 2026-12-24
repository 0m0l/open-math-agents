import OMAStatements.S_oeis_a309781

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma exists_finset_primes_mod_three (n : ℕ) :
    ∃ S : Finset ℕ, S.card = n ∧ ∀ q ∈ S, q.Prime ∧ 7 ≤ q ∧ q % 3 = 1 := by
  induction n with
  | zero =>
    exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    rcases ih with ⟨S, hcard, hS⟩
    let B : ℕ := max 6 (S.sup id)
    obtain ⟨p, hpB, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq B (q := 3) (a := 1) (by omega) (by decide)
    have hp7 : 7 ≤ p := by
      have : 6 ≤ B := le_max_left 6 (S.sup id)
      omega
    have hp_not_mem : p ∉ S := by
      intro hmem
      have hle1 : p ≤ S.sup id := Finset.le_sup (f := id) hmem
      have hle2 : S.sup id ≤ B := le_max_right 6 (S.sup id)
      omega
    refine ⟨insert p S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hp_not_mem, hcard]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · exact ⟨hp_prime, hp7, hp_mod⟩
      · exact hS q hqS

private lemma prod_mod_three_eq_one {S : Finset ℕ} (hS : ∀ q ∈ S, q % 3 = 1) :
    (∏ q ∈ S, q) % 3 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hS a (Finset.mem_insert_self a s),
        ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))]

private lemma a_set_nonempty (n : ℕ) :
    {m : ℕ | Even m ∧ (OMA.S_oeis_a309781.oddPF m).card = n ∧
      ∀ p ∈ OMA.S_oeis_a309781.oddPF m, OMA.S_oeis_a309781.Good m p}.Nonempty := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_primes_mod_three n
  let P : ℕ := ∏ q ∈ S, q
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hS q hq).1.pos
  let m : ℕ := 4 * P
  have hoddPF : OMA.S_oeis_a309781.oddPF m = S := by
    unfold OMA.S_oeis_a309781.oddPF
    have hpf : m.primeFactors = (4 : ℕ).primeFactors ∪ S := by
      dsimp [m, P]
      rw [Nat.primeFactors_mul (by omega) (by omega),
          Nat.primeFactors_prod (fun q hq => (hS q hq).1)]
    rw [hpf]
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨h4 | hpS, hp2⟩
      · exfalso
        have hp_dvd_2 : p ∣ 2 ^ 2 := h4.2.1
        have hp_dvd : p ∣ 2 := h4.1.dvd_of_dvd_pow hp_dvd_2
        rcases (Nat.prime_two).eq_one_or_self_of_dvd p hp_dvd with h | h
        · exact h4.1.ne_one h
        · exact hp2 h
      · exact hpS
    · intro hpS
      have hp7 : 7 ≤ p := (hS p hpS).2.1
      exact ⟨Or.inr hpS, by omega⟩
  refine ⟨m, ⟨2 * P, by dsimp [m]; ring⟩, ?_, ?_⟩
  · rw [hoddPF, hcard]
  · intro p hp_mem
    rw [hoddPF] at hp_mem
    obtain ⟨hp_prime, hp7, hp_mod⟩ := hS p hp_mem
    refine ⟨p - 3, by omega, by omega, ?_⟩
    have hP_erase : p * (∏ q ∈ S.erase p, q) = P :=
      Finset.mul_prod_erase S id hp_mem
    let Q : ℕ := 4 * ∏ q ∈ S.erase p, q
    have hm_eq : m = p * Q := by
      dsimp [m, Q]
      rw [← hP_erase]
      ring
    have hQ_mod : Q % 3 = 1 := by
      dsimp [Q]
      rw [Nat.mul_mod, prod_mod_three_eq_one (fun q hq => (hS q (Finset.mem_of_mem_erase hq)).2.2)]
    have hQ_ge1 : 1 ≤ Q := by
      have : 0 < ∏ q ∈ S.erase p, q :=
        Finset.prod_pos fun q hq => (hS q (Finset.mem_of_mem_erase hq)).1.pos
      dsimp [Q]
      omega
    have h3dvd : 3 ∣ Q - 1 := by omega
    rcases h3dvd with ⟨t, ht⟩
    refine ⟨(p : ℤ) * (t : ℤ) + 1, ?_⟩
    have hsub_p : (p : ℤ) - ((p - 3 : ℕ) : ℤ) = 3 := by omega
    have hm_sub : (m : ℤ) - ((p - 3 : ℕ) : ℤ) = 3 * ((p : ℤ) * (t : ℤ) + 1) := by
      have hQz : (Q : ℤ) = 3 * (t : ℤ) + 1 := by omega
      have hmz : (m : ℤ) = (p : ℤ) * (Q : ℤ) := by exact_mod_cast hm_eq
      have hp3z : ((p - 3 : ℕ) : ℤ) = (p : ℤ) - 3 := by omega
      rw [hmz, hQz, hp3z]
      ring
    rw [hsub_p, hm_sub]

private lemma a_spec (n : ℕ) :
    Even (OMA.S_oeis_a309781.a n) ∧
    (OMA.S_oeis_a309781.oddPF (OMA.S_oeis_a309781.a n)).card = n ∧
    ∀ p ∈ OMA.S_oeis_a309781.oddPF (OMA.S_oeis_a309781.a n),
      OMA.S_oeis_a309781.Good (OMA.S_oeis_a309781.a n) p :=
  Nat.sInf_mem (a_set_nonempty n)

private lemma a_le_of_mem {n m : ℕ} (heven : Even m)
    (hcard : (OMA.S_oeis_a309781.oddPF m).card = n)
    (hgood : ∀ p ∈ OMA.S_oeis_a309781.oddPF m, OMA.S_oeis_a309781.Good m p) :
    OMA.S_oeis_a309781.a n ≤ m :=
  Nat.sInf_le ⟨heven, hcard, hgood⟩

private lemma a_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 0 < OMA.S_oeis_a309781.a n := by
  by_contra h0
  have ha0 : OMA.S_oeis_a309781.a n = 0 := by omega
  have hcard := (a_spec n).2.1
  rw [ha0] at hcard
  unfold OMA.S_oeis_a309781.oddPF at hcard
  simp at hcard
  omega

private lemma mem_oddPF_iff {m p : ℕ} (hm : m ≠ 0) :
    p ∈ OMA.S_oeis_a309781.oddPF m ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ m := by
  unfold OMA.S_oeis_a309781.oddPF
  simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
  tauto

private lemma not_three_dvd_of_even_good {m : ℕ} (hm_pos : 0 < m) (heven : Even m)
    (hgood : ∀ p ∈ OMA.S_oeis_a309781.oddPF m, OMA.S_oeis_a309781.Good m p) :
    ¬ 3 ∣ m := by
  intro h3
  have hmem : 3 ∈ OMA.S_oeis_a309781.oddPF m :=
    (mem_oddPF_iff (by omega)).mpr ⟨by norm_num, by omega, h3⟩
  obtain ⟨k, hk0, hk3, hdvd⟩ := hgood 3 hmem
  have hk1 : k = 1 := by omega
  subst hk1
  rcases heven with ⟨r, rfl⟩
  rcases hdvd with ⟨t, ht⟩
  omega

private lemma not_three_dvd_a {n : ℕ} (hn : 1 ≤ n) :
    ¬ 3 ∣ OMA.S_oeis_a309781.a n :=
  not_three_dvd_of_even_good (a_pos_of_pos hn) (a_spec n).1 (a_spec n).2.2

private lemma coprime_two_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.Coprime 2 p :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p => by
    rcases hp.eq_one_or_self_of_dvd 2 h2p with h | h
    · omega
    · exact hp2 h.symm

private lemma five_le_of_prime_ne_two_ne_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    5 ≤ p := by
  have hp_ge2 := hp.two_le
  have hp_ne4 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  omega

private lemma one_lt_div_sub_one {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ OMA.S_oeis_a309781.a n) :
    1 < OMA.S_oeis_a309781.a n / p - 1 := by
  obtain ⟨heven, hcard, _⟩ := a_spec n
  have hapos := a_pos_of_pos (by omega : 1 ≤ n)
  let q : ℕ := OMA.S_oeis_a309781.a n / p
  have ha_eq : OMA.S_oeis_a309781.a n = p * q := (Nat.mul_div_cancel' hdvd).symm
  have h2dvd_pq : 2 ∣ p * q := by
    rw [← ha_eq]
    rcases heven with ⟨r, hr⟩
    exact ⟨r, by omega⟩
  have h2q : 2 ∣ q := (coprime_two_of_prime_ne_two hp hp2).dvd_of_dvd_mul_left h2dvd_pq
  have hq_pos : 0 < q :=
    Nat.pos_of_ne_zero fun hq0 => by
      rw [hq0, mul_zero] at ha_eq
      omega
  have hq_ne_2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at ha_eq
    have hp_ne0 : p * 2 ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
    have hsub : OMA.S_oeis_a309781.oddPF (p * 2) = {p} := by
      ext r
      rw [mem_oddPF_iff hp_ne0, Finset.mem_singleton]
      constructor
      · rintro ⟨hr_prime, hr2, hrdvd⟩
        rcases hr_prime.dvd_mul.mp hrdvd with hrp | hr2'
        · rcases hp.eq_one_or_self_of_dvd r hrp with h | h
          · exact False.elim (hr_prime.ne_one h)
          · exact h
        · rcases Nat.prime_two.eq_one_or_self_of_dvd r hr2' with h | h
          · exact False.elim (hr_prime.ne_one h)
          · exact False.elim (hr2 h)
      · rintro rfl
        exact ⟨hp, hp2, ⟨2, rfl⟩⟩
    rw [ha_eq, hsub, Finset.card_singleton] at hcard
    omega
  rcases h2q with ⟨u, hu⟩
  change 1 < q - 1
  rw [hu] at hq_pos hq_ne_2 ⊢
  omega

private lemma minFac_div_sub_one_lt_of_good {m p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ m) (hgood : OMA.S_oeis_a309781.Good m p) (hgt1 : 1 < m / p - 1) :
    Nat.minFac (m / p - 1) < p := by
  obtain ⟨k, hk0, hkp, hzdvd⟩ := hgood
  let d : ℕ := p - k
  have hd2 : 2 ≤ d := by omega
  have hdp : d < p := by omega
  let q : ℕ := m / p
  have hm_eq : m = p * q := (Nat.mul_div_cancel' hdvd).symm
  have hq1 : 1 ≤ q := by omega
  have hdz : (d : ℤ) = (p : ℤ) - (k : ℤ) := by omega
  have hz_eq : (m : ℤ) - (k : ℤ) = (p : ℤ) * ((q - 1 : ℕ) : ℤ) + (d : ℤ) := by
    have hmz : (m : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hm_eq
    have hqz : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    rw [hmz, hdz, hqz]
    ring
  rw [hz_eq, ← hdz] at hzdvd
  have hd_dvd_z : (d : ℤ) ∣ (p : ℤ) * ((q - 1 : ℕ) : ℤ) :=
    (dvd_add_left (dvd_refl (d : ℤ))).mp hzdvd
  have hd_dvd_nat : d ∣ p * (q - 1) := Int.ofNat_dvd.mp hd_dvd_z
  have hcop : Nat.Coprime d p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpd
    have := Nat.le_of_dvd (by omega) hpd
    omega
  have hd_dvd_q1 : d ∣ q - 1 := hcop.dvd_of_dvd_mul_left hd_dvd_nat
  have hmin : (q - 1).minFac ≤ d := Nat.minFac_le_of_dvd hd2 hd_dvd_q1
  exact lt_of_le_of_lt hmin hdp

private lemma minFac_div_sub_one_lt {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ OMA.S_oeis_a309781.a n) :
    Nat.minFac (OMA.S_oeis_a309781.a n / p - 1) < p := by
  have hapos := a_pos_of_pos (by omega : 1 ≤ n)
  have hmem : p ∈ OMA.S_oeis_a309781.oddPF (OMA.S_oeis_a309781.a n) :=
    (mem_oddPF_iff (by omega)).mpr ⟨hp, hp2, hdvd⟩
  exact minFac_div_sub_one_lt_of_good hp hdvd ((a_spec n).2.2 p hmem)
    (one_lt_div_sub_one hn hp hp2 hdvd)

private lemma a_two_eq_110 : OMA.S_oeis_a309781.a 2 = 110 := by
  have hoddPF_110 : OMA.S_oeis_a309781.oddPF 110 = {5, 11} := by
    ext p
    rw [mem_oddPF_iff (by omega)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hp2, hdvd⟩
      have hmul : p ∣ (2 * 5) * 11 := by simpa using hdvd
      rcases hp.dvd_mul.mp hmul with h10 | h11
      · rcases hp.dvd_mul.mp h10 with h2 | h5
        · rcases Nat.prime_two.eq_one_or_self_of_dvd p h2 with h | h
          · exact False.elim (hp.ne_one h)
          · exact False.elim (hp2 h)
        · rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd p h5 with h | h
          · exact False.elim (hp.ne_one h)
          · exact Or.inl h
      · rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd p h11 with h | h
        · exact False.elim (hp.ne_one h)
        · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, by omega, by norm_num⟩
      · exact ⟨by norm_num, by omega, by norm_num⟩
  have hle : OMA.S_oeis_a309781.a 2 ≤ 110 := by
    refine a_le_of_mem ⟨55, by norm_num⟩ ?_ ?_
    · rw [hoddPF_110]
      decide
    · intro p hp
      rw [hoddPF_110] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨2, by omega, by omega, ⟨36, by norm_num⟩⟩
      · exact ⟨2, by omega, by omega, ⟨12, by norm_num⟩⟩
  by_contra hne
  have hlt : OMA.S_oeis_a309781.a 2 < 110 := by omega
  set m : ℕ := OMA.S_oeis_a309781.a 2
  obtain ⟨heven, hcard, _⟩ := a_spec 2
  have hm_pos : 0 < m := a_pos_of_pos (by omega : 1 ≤ 2)
  have hnot3 : ¬ 3 ∣ m := not_three_dvd_a (n := 2) (by omega)
  obtain ⟨p, q, hpq_ne, hpair⟩ := Finset.card_eq_two.mp hcard
  have hp_mem : p ∈ OMA.S_oeis_a309781.oddPF m := by rw [hpair]; simp
  have hq_mem : q ∈ OMA.S_oeis_a309781.oddPF m := by rw [hpair]; simp
  obtain ⟨hp_prime, hp2, hp_dvd⟩ := (mem_oddPF_iff (by omega)).mp hp_mem
  obtain ⟨hq_prime, hq2, hq_dvd⟩ := (mem_oddPF_iff (by omega)).mp hq_mem
  have hp5 : 5 ≤ p :=
    five_le_of_prime_ne_two_ne_three hp_prime hp2 (fun h => hnot3 (h ▸ hp_dvd))
  have hq5 : 5 ≤ q :=
    five_le_of_prime_ne_two_ne_three hq_prime hq2 (fun h => hnot3 (h ▸ hq_dvd))
  have hpq_dvd : p * q ∣ m := by
    have hcop : Nat.Coprime p q :=
      hp_prime.coprime_iff_not_dvd.mpr fun hpq => by
        rcases hq_prime.eq_one_or_self_of_dvd p hpq with h | h
        · exact hp_prime.ne_one h
        · exact hpq_ne h
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have h2pq_dvd : 2 * (p * q) ∣ m := by
    have hcop2p := coprime_two_of_prime_ne_two hp_prime hp2
    have hcop2q := coprime_two_of_prime_ne_two hq_prime hq2
    have h2dvd : 2 ∣ m := by rcases heven with ⟨r, hr⟩; exact ⟨r, by omega⟩
    exact (hcop2p.mul_right hcop2q).mul_dvd_of_dvd_of_dvd h2dvd hpq_dvd
  rcases h2pq_dvd with ⟨t, ht⟩
  have ht_pos : 0 < t := by
    by_contra ht0
    have : t = 0 := by omega
    rw [this, mul_zero] at ht
    omega
  have hpq_lt : p * q < 55 := by nlinarith
  have hm_eq_70 : m = 70 ∧ (p = 5 ∨ q = 5) := by
    wlog hlt_pq : p < q generalizing p q
    · have hqp : q < p := by omega
      obtain ⟨hm70, h5⟩ := this q p hpq_ne.symm
        (by rw [hpair, Finset.pair_comm]) hq_mem hp_mem hq_prime hq2 hq_dvd hp_prime hp2 hp_dvd
        hq5 hp5 (by rw [mul_comm]; exact hpq_dvd) (by rw [mul_comm q p]; exact ht) (by rw [mul_comm]; exact hpq_lt) hqp
      exact ⟨hm70, h5.symm⟩
    have hp_lt_8 : p < 8 := by nlinarith
    interval_cases p
    · have hq_lt_11 : q < 11 := by omega
      interval_cases q
      · exfalso; norm_num at hq_prime
      · have ht1 : t = 1 := by omega
        exact ⟨by omega, Or.inl rfl⟩
      · exfalso; norm_num at hq_prime
      · exfalso; norm_num at hq_prime
      · exfalso; norm_num at hq_prime
    · exfalso; norm_num at hp_prime
    · have hq8 : 8 ≤ q := by omega
      nlinarith
  have h5_dvd : 5 ∣ m := by
    rw [hm_eq_70.1]
    norm_num
  have hmin := minFac_div_sub_one_lt (n := 2) (p := 5) (by omega) (by norm_num) (by omega) h5_dvd
  change Nat.minFac (m / 5 - 1) < 5 at hmin
  rw [hm_eq_70.1] at hmin
  have h13 : 70 / 5 - 1 = 13 := by norm_num
  rw [h13, (by norm_num : Nat.Prime 13).minFac_eq] at hmin
  omega

private lemma squarefree_110 : Squarefree (110 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hp_le : p * p ≤ 110 := Nat.le_of_dvd (by omega) hdvd
  have hp_lt : p < 11 := by nlinarith
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p <;> omega

private lemma main_from_hyps
    (h1 : ∀ n : ℕ, 3 ≤ n → Squarefree (OMA.S_oeis_a309781.a n))
    (h2 : ∀ n : ℕ, 3 ≤ n → ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ OMA.S_oeis_a309781.a n →
      ¬ Nat.Prime (OMA.S_oeis_a309781.a n / p - 1)) :
    type_of% @OMA.S_oeis_a309781.main := by
  refine ⟨?_, fun n hn => not_three_dvd_a hn⟩
  intro n hn
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨?_, ?_⟩
    · rw [a_two_eq_110]
      exact squarefree_110
    · intro p hp hp2 hdvd
      refine ⟨one_lt_div_sub_one (by omega) hp hp2 hdvd, ?_,
              minFac_div_sub_one_lt (by omega) hp hp2 hdvd⟩
      rw [a_two_eq_110] at hdvd ⊢
      have hmul : p ∣ (2 * 5) * 11 := by simpa using hdvd
      rcases hp.dvd_mul.mp hmul with h10 | h11
      · rcases hp.dvd_mul.mp h10 with h2d | h5
        · rcases Nat.prime_two.eq_one_or_self_of_dvd p h2d with h | h
          · exact False.elim (hp.ne_one h)
          · exact False.elim (hp2 h)
        · rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd p h5 with h | h
          · exact False.elim (hp.ne_one h)
          · subst h
            norm_num
      · rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd p h11 with h | h
        · exact False.elim (hp.ne_one h)
        · subst h
          norm_num
  · have hn3 : 3 ≤ n := by omega
    refine ⟨h1 n hn3, fun p hp hp2 hdvd => ?_⟩
    have hp3 : p ≠ 3 := fun h => not_three_dvd_a (n := n) (by omega) (h ▸ hdvd)
    have hp5 : 5 ≤ p := five_le_of_prime_ne_two_ne_three hp hp2 hp3
    exact ⟨one_lt_div_sub_one hn hp hp2 hdvd,
           h2 n hn3 p hp hp5 hdvd,
           minFac_div_sub_one_lt hn hp hp2 hdvd⟩

namespace OMA.R_oeis_a309781_R1

/-- Squarefreeness of a(n) for every n ≥ 3. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Squarefree (OMA.S_oeis_a309781.a n)

/-- Non-primality (hence compositeness) of a(n)/p - 1 for every n ≥ 3 and every prime p ≥ 5 dividing a(n). -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ OMA.S_oeis_a309781.a n →
    ¬ Nat.Prime (OMA.S_oeis_a309781.a n / p - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309781.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a309781.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro n hn3
    exact (hmain.1 n (by omega)).1
  · intro n hn3 p hp hp5 hdvd
    exact ((hmain.1 n (by omega)).2 p hp (by omega) hdvd).2.1

end OMA.R_oeis_a309781_R1
