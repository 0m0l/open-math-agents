import OMAStatements.S_oeis_a345005

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private def sqfreeQuotSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, if Squarefree (n / d) then d else 0

private lemma pow_mod2_of_odd {x n : ℕ} (hx : x % 2 = 1) : x ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hx]

private lemma lt_prime_pow_mul {p e m : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hm : 1 ≤ m) :
    m < p ^ e * m := by
  have hpe : 2 ≤ p ^ e := by
    calc 2 ≤ p ^ 1 := by rw [pow_one]; exact hp.two_le
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  nlinarith

private lemma extract_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ e m : ℕ, n = p ^ e * m ∧ ¬ p ∣ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases hdvd : p ∣ n
    · obtain ⟨n', rfl⟩ := hdvd
      have hp2 : 2 ≤ p := hp.two_le
      have hn'1 : 1 ≤ n' := by nlinarith
      have hn'_lt : n' < p * n' := by nlinarith
      obtain ⟨e', m, heq, hndvd⟩ := ih n' hn'_lt hn'1
      exact ⟨e' + 1, m, by rw [heq, pow_succ']; ring, hndvd⟩
    · exact ⟨0, n, by simp, hdvd⟩

private lemma disjoint_primeFactors_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    Disjoint a.primeFactors b.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
  have hda : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
  have hdb : p ∣ b := Nat.dvd_of_mem_primeFactors hpb
  have h1 : p ∣ 1 := hab ▸ Nat.dvd_gcd hda hdb
  exact hp.not_dvd_one h1

private lemma factorization_left_of_coprime {a b p : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) (hp : p ∈ a.primeFactors) :
    (a * b).factorization p = a.factorization p := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
  have hpb : p ∉ b.primeFactors :=
    Finset.disjoint_left.mp (disjoint_primeFactors_of_coprime hab) hp
  have hndvd : ¬ p ∣ b := fun hd => hpb (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, hd, hb⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

private lemma factorization_right_of_coprime {a b p : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) (hp : p ∈ b.primeFactors) :
    (a * b).factorization p = b.factorization p := by
  rw [mul_comm, factorization_left_of_coprime hb ha hab.symm hp]

private lemma rad_one : rad 1 = 1 := by simp [rad]

private lemma rad_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    rad (p ^ e) = p := by
  unfold rad
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]

private lemma rad_mul_coprime {a b : ℕ} (hab : a.Coprime b) :
    rad (a * b) = rad a * rad b := by
  unfold rad
  rw [hab.primeFactors_mul, Finset.prod_union (disjoint_primeFactors_of_coprime hab)]

private lemma rad_dvd_and_pos : ∀ n : ℕ, 1 ≤ n → 0 < rad n ∧ rad n ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    rcases eq_or_lt_of_le hn1 with rfl | hgt1
    · rw [rad_one]
      exact ⟨by omega, dvd_refl 1⟩
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      obtain ⟨e, m, hnem, hndvd⟩ := extract_prime_pow hp n hn1
      have he1 : 1 ≤ e := by
        rcases e with _ | e'
        · simp at hnem; exact False.elim (hndvd (hnem ▸ hp_dvd))
        · omega
      have hm1 : 1 ≤ m := by
        rcases m with _ | m'
        · simp at hnem; omega
        · omega
      have hm_lt : m < n := hnem ▸ lt_prime_pow_mul hp he1 hm1
      have hcop : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      obtain ⟨hm_pos, hm_dvd⟩ := ih m hm_lt hm1
      rw [hnem, rad_mul_coprime hcop, rad_prime_pow hp he1]
      refine ⟨Nat.mul_pos hp.pos hm_pos, ?_⟩
      exact mul_dvd_mul ⟨p ^ (e - 1), by
        have hsub : e = (e - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ']⟩ hm_dvd

private lemma A003557_one : OMA.S_oeis_a345005.A003557 1 = 1 := by
  unfold OMA.S_oeis_a345005.A003557
  simp

private lemma A003557_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    OMA.S_oeis_a345005.A003557 (p ^ e) = p ^ (e - 1) := by
  unfold OMA.S_oeis_a345005.A003557
  change p ^ e / rad (p ^ e) = p ^ (e - 1)
  rw [rad_prime_pow hp he]
  have hsub : e = (e - 1) + 1 := by omega
  conv_lhs => rw [hsub, pow_succ']
  exact Nat.mul_div_right _ hp.pos

private lemma A003557_mul_coprime {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a.Coprime b) :
    OMA.S_oeis_a345005.A003557 (a * b) =
      OMA.S_oeis_a345005.A003557 a * OMA.S_oeis_a345005.A003557 b := by
  unfold OMA.S_oeis_a345005.A003557
  change (a * b) / rad (a * b) = (a / rad a) * (b / rad b)
  obtain ⟨hra_pos, hra_dvd⟩ := rad_dvd_and_pos a ha1
  obtain ⟨hrb_pos, hrb_dvd⟩ := rad_dvd_and_pos b hb1
  have ha_eq : rad a * (a / rad a) = a := Nat.mul_div_cancel' hra_dvd
  have hb_eq : rad b * (b / rad b) = b := Nat.mul_div_cancel' hrb_dvd
  have hab_eq : a * b = (rad a * rad b) * ((a / rad a) * (b / rad b)) := by
    calc a * b = (rad a * (a / rad a)) * (rad b * (b / rad b)) := by rw [ha_eq, hb_eq]
      _ = (rad a * rad b) * ((a / rad a) * (b / rad b)) := by ring
  rw [rad_mul_coprime hab, hab_eq, Nat.mul_div_right _ (Nat.mul_pos hra_pos hrb_pos)]

private lemma A003557_pos_and_dvd {n : ℕ} (hn1 : 1 ≤ n) :
    0 < OMA.S_oeis_a345005.A003557 n ∧ OMA.S_oeis_a345005.A003557 n ∣ n := by
  unfold OMA.S_oeis_a345005.A003557
  change 0 < n / rad n ∧ n / rad n ∣ n
  obtain ⟨_, hr_dvd⟩ := rad_dvd_and_pos n hn1
  have hn_eq : rad n * (n / rad n) = n := Nat.mul_div_cancel' hr_dvd
  refine ⟨?_, ⟨rad n, by linarith [mul_comm (rad n) (n / rad n)]⟩⟩
  rcases Nat.eq_zero_or_pos (n / rad n) with h0 | hpos
  · rw [h0, mul_zero] at hn_eq
    omega
  · exact hpos

private lemma psi_one : OMA.S_oeis_a345005.psi 1 = 1 := by simp [OMA.S_oeis_a345005.psi]

private lemma psi_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    OMA.S_oeis_a345005.psi (p ^ e) = p ^ (e - 1) * (p + 1) := by
  unfold OMA.S_oeis_a345005.psi
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

private lemma psi_mul_coprime {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a.Coprime b) :
    OMA.S_oeis_a345005.psi (a * b) = OMA.S_oeis_a345005.psi a * OMA.S_oeis_a345005.psi b := by
  unfold OMA.S_oeis_a345005.psi
  rw [hab.primeFactors_mul, Finset.prod_union (disjoint_primeFactors_of_coprime hab)]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [factorization_left_of_coprime (by omega) (by omega) hab hp]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [factorization_right_of_coprime (by omega) (by omega) hab hp]

private lemma ad_one : OMA.S_oeis_a345005.ad 1 = 0 := by simp [OMA.S_oeis_a345005.ad]

private lemma ad_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    OMA.S_oeis_a345005.ad (p ^ e) = e * p ^ (e - 1) := by
  unfold OMA.S_oeis_a345005.ad
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.sum_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]
  have hsub : e = (e - 1) + 1 := by omega
  conv_lhs => rw [show p ^ e / p = p ^ ((e - 1) + 1) / p by rw [← hsub], pow_succ',
    Nat.mul_div_right _ hp.pos]

private lemma ad_mul_coprime {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a.Coprime b) :
    OMA.S_oeis_a345005.ad (a * b) =
      OMA.S_oeis_a345005.ad a * b + a * OMA.S_oeis_a345005.ad b := by
  unfold OMA.S_oeis_a345005.ad
  rw [hab.primeFactors_mul, Finset.sum_union (disjoint_primeFactors_of_coprime hab),
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    rw [factorization_left_of_coprime (by omega) (by omega) hab hp]
    obtain ⟨qa, hqa⟩ := Nat.dvd_of_mem_primeFactors hp
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have hdiv1 : (a * b) / p = qa * b := by
      rw [hqa, show p * qa * b = p * (qa * b) by ring, Nat.mul_div_right _ hp_pos]
    have hdiv2 : a / p = qa := by
      rw [hqa, Nat.mul_div_right _ hp_pos]
    rw [hdiv1, hdiv2]
    ring
  · apply Finset.sum_congr rfl
    intro p hp
    rw [factorization_right_of_coprime (by omega) (by omega) hab hp]
    obtain ⟨qb, hqb⟩ := Nat.dvd_of_mem_primeFactors hp
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have hdiv1 : (a * b) / p = a * qb := by
      rw [hqb, show a * (p * qb) = p * (a * qb) by ring, Nat.mul_div_right _ hp_pos]
    have hdiv2 : b / p = qb := by
      rw [hqb, Nat.mul_div_right _ hp_pos]
    rw [hdiv1, hdiv2]
    ring

private lemma coprime_squarefree_mul_iff {x y : ℕ} (hxy : x.Coprime y) :
    Squarefree (x * y) ↔ Squarefree x ∧ Squarefree y := by
  simp only [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h
    refine ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd y),
      fun p hp hd => h p hp (dvd_mul_of_dvd_right hd x)⟩
  · rintro ⟨hx, hy⟩ p hp hd
    by_cases hpx : p ∣ x
    · have hpy : ¬ p ∣ y := fun hdy =>
        hp.not_dvd_one (hxy ▸ Nat.dvd_gcd hpx hdy)
      have hcop : (p * p).Coprime y := by
        have h1 : p.Coprime y := hp.coprime_iff_not_dvd.mpr hpy
        exact h1.mul_left h1
      exact hx p hp (hcop.dvd_of_dvd_mul_right hd)
    · have hcop : (p * p).Coprime x := by
        have h1 : p.Coprime x := hp.coprime_iff_not_dvd.mpr hpx
        exact h1.mul_left h1
      exact hy p hp (hcop.dvd_of_dvd_mul_left hd)

private lemma squarefree_prime_pow_iff {p j : ℕ} (hp : p.Prime) :
    Squarefree (p ^ j) ↔ j = 0 ∨ j = 1 := by
  rcases j with _ | _ | j'
  · simp
  · rw [pow_one]
    refine ⟨fun _ => Or.inr rfl, fun _ => ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hdvd
    have hqp : q ∣ p := dvd_trans ⟨q, rfl⟩ hdvd
    rcases hp.eq_one_or_self_of_dvd q hqp with rfl | rfl
    · exact hq.ne_one rfl
    · obtain ⟨u, hu⟩ := hdvd
      have hu_pos : 1 ≤ u := by
        rcases u with _ | u'
        · simp at hu; exact False.elim (hq.ne_zero hu)
        · omega
      have hge : q * q ≤ q * (q * u) := by
        calc q * q = q * (q * 1) := by ring
          _ ≤ q * (q * u) := Nat.mul_le_mul_left q (Nat.mul_le_mul_left q hu_pos)
      have hq2 := hq.two_le
      have heq_p : q = q * (q * u) := by linear_combination hu
      nlinarith
  · refine ⟨fun h => ?_, fun h => by omega⟩
    exfalso
    exact Nat.squarefree_iff_prime_squarefree.mp h p hp ⟨p ^ j', by ring⟩

private lemma A048250_one : OMA.S_oeis_a345005.A048250 1 = 1 := by
  unfold OMA.S_oeis_a345005.A048250
  have h1 : (1 : ℕ).divisors = {1} := rfl
  rw [h1, Finset.filter_singleton, if_pos squarefree_one, Finset.sum_singleton]

private lemma A048250_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    OMA.S_oeis_a345005.A048250 (p ^ e) = p + 1 := by
  unfold OMA.S_oeis_a345005.A048250
  rw [Nat.divisors_prime_pow hp e]
  have hsum : ∑ d ∈ (Finset.map ⟨fun x => p ^ x, Nat.pow_right_injective hp.two_le⟩
      (Finset.range (e + 1))).filter Squarefree, d =
        ∑ j ∈ Finset.range (e + 1), if Squarefree (p ^ j) then p ^ j else 0 := by
    rw [Finset.sum_filter, Finset.sum_map]
    rfl
  rw [hsum]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have hsplit : Finset.range (d + 1 + 1) = insert 0 (insert 1 (Finset.Ico 2 (d + 2))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h0 : Squarefree (p ^ 0) := by simp
  have h1 : Squarefree (p ^ 1) := (squarefree_prime_pow_iff hp).mpr (Or.inr rfl)
  have hrest : ∑ j ∈ Finset.Ico 2 (d + 2), (if Squarefree (p ^ j) then p ^ j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hnsq : ¬ Squarefree (p ^ j) := by
      rw [squarefree_prime_pow_iff hp]
      omega
    simp [hnsq]
  rw [hrest, add_zero, if_pos h0, if_pos h1]
  ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (hab : a.Coprime b) (f : ℕ → ℕ) :
    ∑ d ∈ (a * b).divisors, f d =
      ∑ p ∈ a.divisors ×ˢ b.divisors, f (p.1 * p.2) := by
  rw [hab.divisors_mul, Finset.sum_map]
  exact Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p => f (p.1 * p.2))

private lemma A048250_mul_coprime {a b : ℕ} (hab : a.Coprime b) :
    OMA.S_oeis_a345005.A048250 (a * b) =
      OMA.S_oeis_a345005.A048250 a * OMA.S_oeis_a345005.A048250 b := by
  unfold OMA.S_oeis_a345005.A048250
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    sum_divisors_mul_coprime hab (fun d => if Squarefree d then d else 0),
    Finset.sum_mul_sum, ← Finset.sum_product']
  apply Finset.sum_congr rfl
  rintro ⟨d₁, d₂⟩ hd
  rw [Finset.mem_product] at hd
  have hcop_d : d₁.Coprime d₂ :=
    (hab.coprime_dvd_left (Nat.dvd_of_mem_divisors hd.1)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hd.2)
  dsimp
  by_cases hs1 : Squarefree d₁ <;> by_cases hs2 : Squarefree d₂
  · have hs : Squarefree (d₁ * d₂) := (coprime_squarefree_mul_iff hcop_d).mpr ⟨hs1, hs2⟩
    simp [hs1, hs2, hs]
  · have hns : ¬ Squarefree (d₁ * d₂) := fun hs => hs2 ((coprime_squarefree_mul_iff hcop_d).mp hs).2
    simp [hs1, hs2, hns]
  · have hns : ¬ Squarefree (d₁ * d₂) := fun hs => hs1 ((coprime_squarefree_mul_iff hcop_d).mp hs).1
    simp [hs1, hs2, hns]
  · have hns : ¬ Squarefree (d₁ * d₂) := fun hs => hs1 ((coprime_squarefree_mul_iff hcop_d).mp hs).1
    simp [hs1, hs2, hns]

private lemma sqfreeQuotSum_one : sqfreeQuotSum 1 = 1 := by
  unfold sqfreeQuotSum
  simp

private lemma sqfreeQuotSum_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    sqfreeQuotSum (p ^ e) = OMA.S_oeis_a345005.psi (p ^ e) := by
  unfold sqfreeQuotSum
  rw [psi_prime_pow hp he, Nat.divisors_prime_pow hp e, Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk]
  have hcong :
      ∑ j ∈ Finset.range (e + 1),
        (if Squarefree (p ^ e / p ^ j) then p ^ j else 0) =
      ∑ j ∈ Finset.range (e + 1),
        (if j = e - 1 ∨ j = e then p ^ j else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hdiv : p ^ e / p ^ j = p ^ (e - j) := Nat.pow_div (by omega) hp.pos
    rw [hdiv]
    by_cases hje : j = e - 1 ∨ j = e
    · have hsq : Squarefree (p ^ (e - j)) := by
        rw [squarefree_prime_pow_iff hp]
        omega
      simp [hje, hsq]
    · have hnsq : ¬ Squarefree (p ^ (e - j)) := by
        rw [squarefree_prime_pow_iff hp]
        omega
      simp [hje, hnsq]
  rw [hcong]
  have hsplit : Finset.range (e + 1) = insert e (insert (e - 1) (Finset.range (e - 1))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have hrest : ∑ j ∈ Finset.range (e - 1), (if j = e - 1 ∨ j = e then p ^ j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have hne : ¬ (j = e - 1 ∨ j = e) := by omega
    simp [hne]
  rw [hrest]
  simp only [or_true, true_or, ↓reduceIte, add_zero]
  have hsub : e = (e - 1) + 1 := by omega
  have hpe_eq : p ^ e = p * p ^ (e - 1) := by conv_lhs => rw [hsub, pow_succ']
  rw [hpe_eq]
  ring

private lemma sqfreeQuotSum_mul_coprime {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a.Coprime b) :
    sqfreeQuotSum (a * b) = sqfreeQuotSum a * sqfreeQuotSum b := by
  unfold sqfreeQuotSum
  rw [sum_divisors_mul_coprime hab (fun d => if Squarefree (a * b / d) then d else 0),
    Finset.sum_mul_sum, ← Finset.sum_product']
  apply Finset.sum_congr rfl
  rintro ⟨d₁, d₂⟩ hd
  rw [Finset.mem_product] at hd
  obtain ⟨q₁, hq₁⟩ := Nat.dvd_of_mem_divisors hd.1
  obtain ⟨q₂, hq₂⟩ := Nat.dvd_of_mem_divisors hd.2
  have hd₁_pos : 0 < d₁ := by rw [hq₁] at ha1; nlinarith
  have hd₂_pos : 0 < d₂ := by rw [hq₂] at hb1; nlinarith
  have hdiv_ab : (a * b) / (d₁ * d₂) = q₁ * q₂ := by
    rw [hq₁, hq₂, show d₁ * q₁ * (d₂ * q₂) = (d₁ * d₂) * (q₁ * q₂) by ring,
      Nat.mul_div_right _ (Nat.mul_pos hd₁_pos hd₂_pos)]
  have hdiv_a : a / d₁ = q₁ := by rw [hq₁, Nat.mul_div_right _ hd₁_pos]
  have hdiv_b : b / d₂ = q₂ := by rw [hq₂, Nat.mul_div_right _ hd₂_pos]
  have hcop_q : q₁.Coprime q₂ :=
    (hab.coprime_dvd_left ⟨d₁, by linarith [mul_comm d₁ q₁]⟩).coprime_dvd_right
      ⟨d₂, by linarith [mul_comm d₂ q₂]⟩
  dsimp
  rw [hdiv_ab, hdiv_a, hdiv_b]
  by_cases hs1 : Squarefree q₁ <;> by_cases hs2 : Squarefree q₂
  · have hs : Squarefree (q₁ * q₂) := (coprime_squarefree_mul_iff hcop_q).mpr ⟨hs1, hs2⟩
    simp [hs1, hs2, hs]
  · have hns : ¬ Squarefree (q₁ * q₂) := fun hs => hs2 ((coprime_squarefree_mul_iff hcop_q).mp hs).2
    simp [hs1, hs2, hns]
  · have hns : ¬ Squarefree (q₁ * q₂) := fun hs => hs1 ((coprime_squarefree_mul_iff hcop_q).mp hs).1
    simp [hs1, hs2, hns]
  · have hns : ¬ Squarefree (q₁ * q₂) := fun hs => hs1 ((coprime_squarefree_mul_iff hcop_q).mp hs).1
    simp [hs1, hs2, hns]

private lemma mult_identities :
    ∀ n : ℕ, 1 ≤ n →
      OMA.S_oeis_a345005.psi n = OMA.S_oeis_a345005.A003557 n * OMA.S_oeis_a345005.A048250 n ∧
      OMA.S_oeis_a345005.A003557 n ∣ OMA.S_oeis_a345005.ad n ∧
      sqfreeQuotSum n = OMA.S_oeis_a345005.psi n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    rcases eq_or_lt_of_le hn1 with rfl | hgt1
    · rw [psi_one, A003557_one, A048250_one, ad_one, sqfreeQuotSum_one]
      exact ⟨rfl, dvd_zero 1, rfl⟩
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      obtain ⟨e, m, hnem, hndvd⟩ := extract_prime_pow hp n hn1
      have he1 : 1 ≤ e := by
        rcases e with _ | e'
        · simp at hnem; exact False.elim (hndvd (hnem ▸ hp_dvd))
        · omega
      have hm1 : 1 ≤ m := by
        rcases m with _ | m'
        · simp at hnem; omega
        · omega
      have hm_lt : m < n := hnem ▸ lt_prime_pow_mul hp he1 hm1
      have hcop : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      obtain ⟨ih_psi, ih_dvd, ih_sqf⟩ := ih m hm_lt hm1
      have hpe1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
      rw [hnem]
      refine ⟨?_, ?_, ?_⟩
      · rw [psi_mul_coprime hpe1 hm1 hcop, A003557_mul_coprime hpe1 hm1 hcop,
          A048250_mul_coprime hcop, psi_prime_pow hp he1, A003557_prime_pow hp he1,
          A048250_prime_pow hp he1, ih_psi]
        ring
      · rw [A003557_mul_coprime hpe1 hm1 hcop, ad_mul_coprime hpe1 hm1 hcop,
          A003557_prime_pow hp he1, ad_prime_pow hp he1]
        have hd1 : p ^ (e - 1) * OMA.S_oeis_a345005.A003557 m ∣ e * p ^ (e - 1) * m := by
          obtain ⟨_, qm, hqm⟩ := (A003557_pos_and_dvd hm1).imp_right id
          exact ⟨e * qm, by linear_combination e * p ^ (e - 1) * hqm⟩
        have hd2 : p ^ (e - 1) * OMA.S_oeis_a345005.A003557 m ∣
            p ^ e * OMA.S_oeis_a345005.ad m := by
          obtain ⟨qad, hqad⟩ := ih_dvd
          have hsub : e = (e - 1) + 1 := by omega
          refine ⟨p * qad, ?_⟩
          conv_lhs => rw [hsub, pow_succ']
          rw [hqad]
          ring
        exact dvd_add hd1 hd2
      · rw [sqfreeQuotSum_mul_coprime hpe1 hm1 hcop, psi_mul_coprime hpe1 hm1 hcop,
          sqfreeQuotSum_prime_pow hp he1, ih_sqf]

private lemma A344753_add_two_mul {n : ℕ} (hn1 : 1 ≤ n) :
    OMA.S_oeis_a345005.A344753 n + 2 * n =
      ArithmeticFunction.sigma 1 n + OMA.S_oeis_a345005.psi n := by
  have hdiv_eq := Nat.insert_self_properDivisors (show n ≠ 0 by omega)
  have hnot_mem : n ∉ n.properDivisors := Nat.self_notMem_properDivisors
  have hsum_all :
      ∑ d ∈ n.divisors, (d + if Squarefree (n / d) then d else 0) =
        OMA.S_oeis_a345005.A344753 n + 2 * n := by
    rw [← hdiv_eq, Finset.sum_insert hnot_mem, Nat.div_self (by omega)]
    unfold OMA.S_oeis_a345005.A344753
    simp
    omega
  have hsum_split :
      ∑ d ∈ n.divisors, (d + if Squarefree (n / d) then d else 0) =
        ArithmeticFunction.sigma 1 n + sqfreeQuotSum n := by
    rw [Finset.sum_add_distrib, ArithmeticFunction.sigma_apply]
    simp [sqfreeQuotSum]
  rw [(mult_identities n hn1).2.2] at hsum_split
  omega

private lemma master_factorization {n : ℕ} (hn1 : 1 ≤ n) :
    (OMA.S_oeis_a345005.A003557 n : ℤ) *
        (OMA.S_oeis_a345005.A344998 n - OMA.S_oeis_a345005.A344999 n) =
      ((OMA.S_oeis_a345005.ad n : ℤ) - (OMA.S_oeis_a345005.psi n : ℤ)) *
        ((ArithmeticFunction.sigma 1 n : ℤ) - 2 * (n : ℤ)) := by
  obtain ⟨hpsi, hdvd_ad, _⟩ := mult_identities n hn1
  have had_mul : OMA.S_oeis_a345005.A003557 n * OMA.S_oeis_a345005.A342001 n =
      OMA.S_oeis_a345005.ad n := by
    unfold OMA.S_oeis_a345005.A342001
    exact Nat.mul_div_cancel' hdvd_ad
  have h753 := A344753_add_two_mul hn1
  have h753_z : (OMA.S_oeis_a345005.A344753 n : ℤ) =
      (ArithmeticFunction.sigma 1 n : ℤ) + (OMA.S_oeis_a345005.psi n : ℤ) - 2 * (n : ℤ) := by
    have hz : ((OMA.S_oeis_a345005.A344753 n + 2 * n : ℕ) : ℤ) =
        ((ArithmeticFunction.sigma 1 n + OMA.S_oeis_a345005.psi n : ℕ) : ℤ) := by
      exact_mod_cast h753
    push_cast at hz
    linarith
  have had_z : (OMA.S_oeis_a345005.A003557 n : ℤ) * (OMA.S_oeis_a345005.A342001 n : ℤ) =
      (OMA.S_oeis_a345005.ad n : ℤ) := by exact_mod_cast had_mul
  have hpsi_z : (OMA.S_oeis_a345005.A003557 n : ℤ) * (OMA.S_oeis_a345005.A048250 n : ℤ) =
      (OMA.S_oeis_a345005.psi n : ℤ) := by exact_mod_cast hpsi.symm
  unfold OMA.S_oeis_a345005.A344998 OMA.S_oeis_a345005.A344999 OMA.S_oeis_a345005.A345001
  linear_combination
    ((ArithmeticFunction.sigma 1 n : ℤ) + (OMA.S_oeis_a345005.psi n : ℤ) - 2 * (n : ℤ)) * had_z -
    ((ArithmeticFunction.sigma 1 n : ℤ) + (OMA.S_oeis_a345005.ad n : ℤ) - 2 * (n : ℤ)) * hpsi_z +
    (OMA.S_oeis_a345005.A003557 n : ℤ) * (OMA.S_oeis_a345005.A342001 n : ℤ) * h753_z

private lemma sigma_mul_coprime {a b : ℕ} (hab : a.Coprime b) :
    ArithmeticFunction.sigma 1 (a * b) =
      ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab

private lemma sigma_prime_pow_sum {p e : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ e) = ∑ j ∈ Finset.range (e + 1), p ^ j := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp e, Finset.sum_map]
  simp

private lemma sigma_prime_pow_parity {p e : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ArithmeticFunction.sigma 1 (p ^ e) % 2 = (e + 1) % 2 := by
  rw [sigma_prime_pow_sum hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have hpow_odd : p ^ (e + 1) % 2 = 1 := pow_mod2_of_odd hp_odd
    omega

private lemma sigma_prime_pow_mod4_of_odd_exp {p c : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (1 + p) ∣ ArithmeticFunction.sigma 1 (p ^ (2 * c + 1)) ∧
      (ArithmeticFunction.sigma 1 (p ^ (2 * c + 1)) % 4 = 2 → p % 4 = 1 ∧ c % 2 = 0) := by
  rw [sigma_prime_pow_sum hp]
  have hfact : ∑ j ∈ Finset.range (2 * c + 1 + 1), p ^ j =
      (1 + p) * ∑ i ∈ Finset.range (c + 1), p ^ (2 * i) := by
    induction c with
    | zero =>
      simp [Finset.sum_range_succ]
    | succ c ih =>
      have h1 : 2 * (c + 1) + 1 + 1 = (2 * c + 1 + 1) + 1 + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        show c + 1 + 1 = (c + 1) + 1 from rfl, Finset.sum_range_succ _ (c + 1)]
      ring
  rw [hfact]
  refine ⟨⟨∑ i ∈ Finset.range (c + 1), p ^ (2 * i), rfl⟩, ?_⟩
  intro hmod4
  have hp_mod4 : p % 4 = 1 := by
    by_contra hne1
    have hp3 : p % 4 = 3 := by omega
    have h4 : 4 ∣ 1 + p := ⟨(1 + p) / 4, by omega⟩
    obtain ⟨u, hu⟩ := h4
    have h0 : ((1 + p) * ∑ i ∈ Finset.range (c + 1), p ^ (2 * i)) % 4 = 0 := by
      rw [hu, show 4 * u * ∑ i ∈ Finset.range (c + 1), p ^ (2 * i) =
        4 * (u * ∑ i ∈ Finset.range (c + 1), p ^ (2 * i)) by ring]
      omega
    omega
  have hc_even : c % 2 = 0 := by
    by_contra hc_odd
    have hsum_even : (∑ i ∈ Finset.range (c + 1), p ^ (2 * i)) % 2 = 0 := by
      have hterm_odd : ∀ m : ℕ, p ^ (2 * m) % 2 = 1 := fun _ => pow_mod2_of_odd hp_odd
      have hsum_par : ∀ t : ℕ, (∑ i ∈ Finset.range t, p ^ (2 * i)) % 2 = t % 2 := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Finset.sum_range_succ]
          have := hterm_odd t
          omega
      rw [hsum_par (c + 1)]
      omega
    obtain ⟨u, hu⟩ : 2 ∣ 1 + p := ⟨(1 + p) / 2, by omega⟩
    obtain ⟨v, hv⟩ : 2 ∣ ∑ i ∈ Finset.range (c + 1), p ^ (2 * i) :=
      Nat.dvd_of_mod_eq_zero hsum_even
    rw [hu, hv, show 2 * u * (2 * v) = 4 * (u * v) by ring] at hmod4
    omega
  exact ⟨hp_mod4, hc_even⟩

private lemma euler_decomp_of_sigma_mod4_eq_two :
    ∀ k : ℕ, k % 2 = 1 → ArithmeticFunction.sigma 1 k % 4 = 2 →
      ∃ q e m : ℕ, q.Prime ∧ q % 4 = 1 ∧ 1 ≤ e ∧ e % 4 = 1 ∧ 1 ≤ m ∧ m % 2 = 1 ∧
        (q ^ e).Coprime (m * m) ∧ k = q ^ e * (m * m) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk_odd hsig_mod4
    have hk_gt1 : 1 < k := by
      rcases (show k = 0 ∨ k = 1 ∨ 1 < k by omega) with rfl | rfl | hgt
      · omega
      · have : ArithmeticFunction.sigma 1 1 = 1 := rfl
        omega
      · exact hgt
    set p := k.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ k := Nat.minFac_dvd k
    have hp_odd : p % 2 = 1 := by
      obtain ⟨u, hu⟩ := hp_dvd
      by_contra hev
      have hp0 : p % 2 = 0 := by omega
      rw [hu, Nat.mul_mod, hp0, zero_mul] at hk_odd
      omega
    obtain ⟨e, r, hker, hndvd⟩ := extract_prime_pow hp k (by omega)
    have he1 : 1 ≤ e := by
      rcases e with _ | e'
      · simp at hker; exact False.elim (hndvd (hker ▸ hp_dvd))
      · omega
    have hr1 : 1 ≤ r := by
      rcases r with _ | r'
      · simp at hker; omega
      · omega
    have hr_odd : r % 2 = 1 := by
      by_contra hrev
      have hr0 : r % 2 = 0 := by omega
      rw [hker, Nat.mul_mod, hr0, mul_zero] at hk_odd
      omega
    have hr_lt : r < k := hker ▸ lt_prime_pow_mul hp he1 hr1
    have hcop : (p ^ e).Coprime r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
    have hsig_mul : ArithmeticFunction.sigma 1 k =
        ArithmeticFunction.sigma 1 (p ^ e) * ArithmeticFunction.sigma 1 r := by
      rw [hker, sigma_mul_coprime hcop]
    by_cases he_even : e % 2 = 0
    · obtain ⟨c, he_eq⟩ : ∃ c, e = 2 * c := ⟨e / 2, by omega⟩
      have hpe_sig_odd : ArithmeticFunction.sigma 1 (p ^ e) % 2 = 1 := by
        rw [sigma_prime_pow_parity hp hp_odd]
        omega
      have hr_sig_mod4 : ArithmeticFunction.sigma 1 r % 4 = 2 := by
        have hpe_mod4 : ArithmeticFunction.sigma 1 (p ^ e) % 4 = 1 ∨
            ArithmeticFunction.sigma 1 (p ^ e) % 4 = 3 := by omega
        rw [hsig_mul, Nat.mul_mod] at hsig_mod4
        rcases hpe_mod4 with h1 | h3
        · rw [h1, one_mul, Nat.mod_mod] at hsig_mod4
          exact hsig_mod4
        · rw [h3] at hsig_mod4
          rcases (show ArithmeticFunction.sigma 1 r % 4 = 0 ∨
              ArithmeticFunction.sigma 1 r % 4 = 1 ∨
              ArithmeticFunction.sigma 1 r % 4 = 2 ∨
              ArithmeticFunction.sigma 1 r % 4 = 3 by omega) with r0 | r1 | r2 | r3
          · rw [r0] at hsig_mod4; omega
          · rw [r1] at hsig_mod4; omega
          · exact r2
          · rw [r3] at hsig_mod4; omega
      obtain ⟨q, eq, m₀, hq, hq4, heq1, heq4, hm₀1, hm₀_odd, hcop0, hr_eq⟩ :=
        ih r hr_lt hr_odd hr_sig_mod4
      have hndvd_q_p : q ≠ p := by
        rintro rfl
        apply hndvd
        rw [hr_eq]
        obtain ⟨d, rfl⟩ : ∃ d, eq = d + 1 := ⟨eq - 1, by omega⟩
        exact ⟨p ^ d * (m₀ * m₀), by rw [pow_succ']; ring⟩
      have hcop_qp : q.Coprime p :=
        hq.coprime_iff_not_dvd.mpr (fun hd => hndvd_q_p (by
          rcases hp.eq_one_or_self_of_dvd q hd with h1 | hself
          · exact False.elim (hq.ne_one h1)
          · exact hself))
      have hcop_new : (q ^ eq).Coprime ((p ^ c * m₀) * (p ^ c * m₀)) := by
        have h1 : (q ^ eq).Coprime (p ^ c) := (hcop_qp.pow_left eq).pow_right c
        have h2 : (q ^ eq).Coprime m₀ := hcop0.coprime_dvd_right ⟨m₀, rfl⟩
        have h3 : (q ^ eq).Coprime (p ^ c * m₀) := h1.mul_right h2
        exact h3.mul_right h3
      have hpc_odd : (p ^ c * m₀) % 2 = 1 := by
        rw [Nat.mul_mod, pow_mod2_of_odd hp_odd, hm₀_odd]
      refine ⟨q, eq, p ^ c * m₀, hq, hq4, heq1, heq4, ?_, hpc_odd, hcop_new, ?_⟩
      · have : 1 ≤ p ^ c := Nat.one_le_pow _ _ hp.pos
        nlinarith
      · rw [hker, hr_eq, he_eq]
        ring
    · obtain ⟨c, he_eq⟩ : ∃ c, e = 2 * c + 1 := ⟨e / 2, by omega⟩
      have hpe_even : ArithmeticFunction.sigma 1 (p ^ e) % 2 = 0 := by
        rw [sigma_prime_pow_parity hp hp_odd]
        omega
      have hr_sig_odd : ArithmeticFunction.sigma 1 r % 2 = 1 := by
        by_contra hrev
        obtain ⟨u, hu⟩ : 2 ∣ ArithmeticFunction.sigma 1 (p ^ e) :=
          Nat.dvd_of_mod_eq_zero hpe_even
        obtain ⟨v, hv⟩ : 2 ∣ ArithmeticFunction.sigma 1 r := by omega
        rw [hsig_mul, hu, hv, show 2 * u * (2 * v) = 4 * (u * v) by ring] at hsig_mod4
        omega
      have hr_sq : ∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ r = m * m := by
        clear * - hr1 hr_odd hr_sig_odd
        induction r using Nat.strong_induction_on with
        | h r ihr =>
          rcases eq_or_lt_of_le hr1 with rfl | hr_gt1
          · exact ⟨1, le_refl 1, rfl, rfl⟩
          · set p' := r.minFac
            have hp' : p'.Prime := Nat.minFac_prime (by omega)
            have hp'_dvd : p' ∣ r := Nat.minFac_dvd r
            have hp'_odd : p' % 2 = 1 := by
              obtain ⟨u, hu⟩ := hp'_dvd
              by_contra hev
              have hp'0 : p' % 2 = 0 := by omega
              rw [hu, Nat.mul_mod, hp'0, zero_mul] at hr_odd
              omega
            obtain ⟨e', r', hrer', hndvd'⟩ := extract_prime_pow hp' r hr1
            have he'1 : 1 ≤ e' := by
              rcases e' with _ | d'
              · simp at hrer'; exact False.elim (hndvd' (hrer' ▸ hp'_dvd))
              · omega
            have hr'1 : 1 ≤ r' := by
              rcases r' with _ | d'
              · simp at hrer'; omega
              · omega
            have hr'_odd : r' % 2 = 1 := by
              by_contra hev
              have hr'0 : r' % 2 = 0 := by omega
              rw [hrer', Nat.mul_mod, hr'0, mul_zero] at hr_odd
              omega
            have hr'_lt : r' < r := hrer' ▸ lt_prime_pow_mul hp' he'1 hr'1
            have hcop' : (p' ^ e').Coprime r' := (hp'.coprime_iff_not_dvd.mpr hndvd').pow_left e'
            have hsig' : ArithmeticFunction.sigma 1 r =
                ArithmeticFunction.sigma 1 (p' ^ e') * ArithmeticFunction.sigma 1 r' := by
              rw [hrer', sigma_mul_coprime hcop']
            rw [hsig', Nat.mul_mod] at hr_sig_odd
            have hpe'_odd : ArithmeticFunction.sigma 1 (p' ^ e') % 2 = 1 := by
              by_contra h0
              have he0 : ArithmeticFunction.sigma 1 (p' ^ e') % 2 = 0 := by omega
              rw [he0, zero_mul] at hr_sig_odd
              omega
            have hr'_sig_odd : ArithmeticFunction.sigma 1 r' % 2 = 1 := by
              by_contra h0
              have he0 : ArithmeticFunction.sigma 1 r' % 2 = 0 := by omega
              rw [he0, mul_zero] at hr_sig_odd
              omega
            rw [sigma_prime_pow_parity hp' hp'_odd] at hpe'_odd
            obtain ⟨c', he'_eq⟩ : ∃ c', e' = 2 * c' := ⟨e' / 2, by omega⟩
            obtain ⟨m', hm'1, hm'_odd, hr'_eq⟩ := ihr r' hr'_lt hr'1 hr'_odd hr'_sig_odd
            have hpc'_odd : (p' ^ c' * m') % 2 = 1 := by
              rw [Nat.mul_mod, pow_mod2_of_odd hp'_odd, hm'_odd]
            refine ⟨p' ^ c' * m', ?_, hpc'_odd, by rw [hrer', hr'_eq, he'_eq]; ring⟩
            have : 1 ≤ p' ^ c' := Nat.one_le_pow _ _ hp'.pos
            nlinarith
      obtain ⟨m, hm1, hm_odd, hr_eq⟩ := hr_sq
      have hpe_mod4 : ArithmeticFunction.sigma 1 (p ^ e) % 4 = 2 := by
        have hr_mod4 : ArithmeticFunction.sigma 1 r % 4 = 1 ∨
            ArithmeticFunction.sigma 1 r % 4 = 3 := by omega
        have hpe_cases : ArithmeticFunction.sigma 1 (p ^ e) % 4 = 0 ∨
            ArithmeticFunction.sigma 1 (p ^ e) % 4 = 2 := by omega
        rw [hsig_mul, Nat.mul_mod] at hsig_mod4
        rcases hpe_cases with h0 | h2
        · rw [h0, zero_mul] at hsig_mod4; omega
        · exact h2
      rw [he_eq] at hpe_mod4
      obtain ⟨hp4, hc_even⟩ := (sigma_prime_pow_mod4_of_odd_exp hp hp_odd).2 hpe_mod4
      refine ⟨p, e, m, hp, hp4, he1, by omega, hm1, hm_odd, ?_, ?_⟩
      · rwa [← hr_eq]
      · rw [hker, hr_eq]

private lemma odd_perfect_structure {k : ℕ}
    (hk_odd : Odd k) (hperf : ArithmeticFunction.sigma 1 k = 2 * k) :
    45 ≤ k ∧ ¬ Squarefree k ∧ OMA.S_oeis_a345005.ad k ≠ OMA.S_oeis_a345005.psi k ∧
      (k % 12 = 1 ∨ k % 36 = 9) := by
  have hk_mod2 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
  have hsig_mod4 : ArithmeticFunction.sigma 1 k % 4 = 2 := by omega
  obtain ⟨q, e, m, hq, hq4, he1, he4, hm1, hm_odd, hcop, hk_eq⟩ :=
    euler_decomp_of_sigma_mod4_eq_two k hk_mod2 hsig_mod4
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    omega
  have hm_ge3 : 3 ≤ m := by
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
    · exfalso
      simp only [mul_one] at hk_eq
      rw [hk_eq, sigma_prime_pow_sum hq] at hperf
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 5 := ⟨q - 5, by omega⟩
      have hgeom : (∑ j ∈ Finset.range (e + 1), (q' + 5) ^ j) * (q' + 4) + 1 =
          (q' + 5) ^ (e + 1) := by
        clear * -
        induction e with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ, add_mul, pow_succ]
          linear_combination ih
      rw [hperf, pow_succ'] at hgeom
      have hqe_pos : 1 ≤ (q' + 5) ^ e := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · omega
  have hqe_ge5 : 5 ≤ q ^ e := by
    have hp1 : q ^ 1 ≤ q ^ e := Nat.pow_le_pow_right (by omega) he1
    rw [pow_one] at hp1
    omega
  have hk45 : 45 ≤ k := by
    rw [hk_eq]
    nlinarith
  have hnsq : ¬ Squarefree k := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro hsq
    set p_m := m.minFac
    have hpm : p_m.Prime := Nat.minFac_prime (by omega)
    obtain ⟨u, hu⟩ : p_m ∣ m := Nat.minFac_dvd m
    exact hsq p_m hpm ⟨q ^ e * (u * u), by rw [hk_eq, hu]; ring⟩
  have had_ne_psi : OMA.S_oeis_a345005.ad k ≠ OMA.S_oeis_a345005.psi k := by
    intro heq
    have hmm_ge1 : 1 ≤ m * m := by nlinarith
    have had_mm_even : OMA.S_oeis_a345005.ad (m * m) % 2 = 0 := by
      unfold OMA.S_oeis_a345005.ad
      have hpf : (m * m).primeFactors = m.primeFactors := by
        rw [← sq, Nat.primeFactors_pow m (by omega)]
      rw [hpf]
      have hsum_ev : ∀ p ∈ m.primeFactors,
          (2 ∣ (m * m).factorization p * ((m * m) / p)) := by
        intro p hp
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
        exact ⟨m.factorization p * ((m * m) / p), by ring⟩
      have h2_dvd : 2 ∣ ∑ p ∈ m.primeFactors, (m * m).factorization p * ((m * m) / p) :=
        Finset.dvd_sum hsum_ev
      exact Nat.mod_eq_zero_of_dvd h2_dvd
    have had_k_odd : OMA.S_oeis_a345005.ad k % 2 = 1 := by
      rw [hk_eq, ad_mul_coprime (by omega) hmm_ge1 hcop, ad_prime_pow hq he1]
      have hq_odd : q % 2 = 1 := by omega
      have hqe1_odd : q ^ (e - 1) % 2 = 1 := pow_mod2_of_odd hq_odd
      have hmm_odd : (m * m) % 2 = 1 := by rw [Nat.mul_mod, hm_odd]
      have he_mod2 : e % 2 = 1 := by omega
      have hl : (e * q ^ (e - 1) * (m * m)) % 2 = 1 := by
        rw [Nat.mul_mod, hmm_odd, Nat.mul_mod e, he_mod2, hqe1_odd]
      have hr : (q ^ e * OMA.S_oeis_a345005.ad (m * m)) % 2 = 0 := by
        rw [Nat.mul_mod, had_mm_even, mul_zero]
        rfl
      omega
    have hpsi_k_even : OMA.S_oeis_a345005.psi k % 2 = 0 := by
      rw [hk_eq, psi_mul_coprime (by omega) hmm_ge1 hcop, psi_prime_pow hq he1]
      have h2 : 2 ∣ q + 1 := ⟨(q + 1) / 2, by omega⟩
      obtain ⟨w, hw⟩ := h2
      rw [hw, show q ^ (e - 1) * (2 * w) * OMA.S_oeis_a345005.psi (m * m) =
        2 * (q ^ (e - 1) * w * OMA.S_oeis_a345005.psi (m * m)) by ring]
      omega
    omega
  have htouchard : k % 12 = 1 ∨ k % 36 = 9 := by
    have hk_mod4 : k % 4 = 1 := by
      have hqe_mod4 : q ^ e % 4 = 1 := by
        clear * - hq4
        induction e with
        | zero => rfl
        | succ t iht => rw [pow_succ, Nat.mul_mod, iht, hq4]
      have hmm_mod4 : (m * m) % 4 = 1 := by
        rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h1 | h3
        · rw [Nat.mul_mod, h1]
        · rw [Nat.mul_mod, h3]
      rw [hk_eq, Nat.mul_mod, hqe_mod4, hmm_mod4]
    by_cases h3k : 3 ∣ k
    · right
      have hq_ne3 : q ≠ 3 := by omega
      have hn3_q : ¬ 3 ∣ q := fun hd => by
        rcases hq.eq_one_or_self_of_dvd 3 hd with h1 | hself <;> omega
      have hcop3_qe : (3 : ℕ).Coprime (q ^ e) :=
        ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr hn3_q).pow_right e
      rw [hk_eq] at h3k
      have h3_mm : 3 ∣ m * m := hcop3_qe.dvd_of_dvd_mul_left h3k
      have h3_m : 3 ∣ m := by
        rcases (by norm_num : Nat.Prime 3).dvd_mul.mp h3_mm with h | h <;> exact h
      obtain ⟨t, rfl⟩ := h3_m
      have h9_k : 9 ∣ k := ⟨q ^ e * (t * t), by rw [hk_eq]; ring⟩
      obtain ⟨u, hu⟩ := h9_k
      omega
    · left
      have hn3_m : ¬ 3 ∣ m := fun ⟨t, ht⟩ => h3k ⟨q ^ e * (3 * t * t), by rw [hk_eq, ht]; ring⟩
      have hmm_mod3 : (m * m) % 3 = 1 := by
        rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h0 | h1 | h2
        · exact False.elim (hn3_m (Nat.dvd_of_mod_eq_zero h0))
        · rw [Nat.mul_mod, h1]
        · rw [Nat.mul_mod, h2]
      have hq_mod3 : q % 3 = 1 := by
        rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with h0 | h1 | h2
        · rcases hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
        · exact h1
        · exfalso
          obtain ⟨c, he_eq⟩ : ∃ c, e = 2 * c + 1 := ⟨e / 2, by omega⟩
          have hdvd_1q : (1 + q) ∣ ArithmeticFunction.sigma 1 (q ^ e) := by
            rw [he_eq]
            exact (sigma_prime_pow_mod4_of_odd_exp hq (by omega)).1
          have h3_1q : 3 ∣ 1 + q := ⟨(1 + q) / 3, by omega⟩
          have h3_sig : 3 ∣ ArithmeticFunction.sigma 1 k := by
            rw [hk_eq, sigma_mul_coprime hcop]
            exact dvd_mul_of_dvd_left (dvd_trans h3_1q hdvd_1q) _
          rw [hperf] at h3_sig
          have hcop32 : (3 : ℕ).Coprime 2 := by decide
          exact h3k (hcop32.dvd_of_dvd_mul_left h3_sig)
      have hqe_mod3 : q ^ e % 3 = 1 := by
        clear * - hq_mod3
        induction e with
        | zero => rfl
        | succ t iht => rw [pow_succ, Nat.mul_mod, iht, hq_mod3]
      have hk_mod3 : k % 3 = 1 := by rw [hk_eq, Nat.mul_mod, hqe_mod3, hmm_mod3]
      omega
  exact ⟨hk45, hnsq, had_ne_psi, htouchard⟩

private lemma main_from_hyps
    (h1 : ∀ k : ℕ, 45 ≤ k → k % 12 = 1 → ¬ Squarefree k →
      ArithmeticFunction.sigma 1 k ≠ 2 * k)
    (h2 : ∀ k : ℕ, 45 ≤ k → k % 36 = 9 → ¬ Squarefree k →
      ArithmeticFunction.sigma 1 k ≠ 2 * k) :
    type_of% @OMA.S_oeis_a345005.main := by
  intro k hk_odd
  have hk1 : 1 ≤ k := by
    have := Nat.odd_iff.mp hk_odd
    omega
  have hfact := master_factorization hk1
  have hR_pos : (0 : ℤ) < (OMA.S_oeis_a345005.A003557 k : ℤ) := by
    exact_mod_cast (A003557_pos_and_dvd hk1).1
  constructor
  · intro had_eq_psi
    have h0 : (OMA.S_oeis_a345005.ad k : ℤ) - (OMA.S_oeis_a345005.psi k : ℤ) = 0 := by
      rw [had_eq_psi, sub_self]
    rw [h0, zero_mul] at hfact
    have hdiff0 : OMA.S_oeis_a345005.A344998 k - OMA.S_oeis_a345005.A344999 k = 0 := by
      rcases mul_eq_zero.mp hfact with hR0 | hd0
      · linarith
      · exact hd0
    linarith
  · intro heq98
    have hsub0 : OMA.S_oeis_a345005.A344998 k - OMA.S_oeis_a345005.A344999 k = 0 :=
      sub_eq_zero.mpr heq98
    rw [hsub0, mul_zero] at hfact
    rcases mul_eq_zero.mp hfact.symm with had_psi | hperf_z
    · have hz : (OMA.S_oeis_a345005.ad k : ℤ) = (OMA.S_oeis_a345005.psi k : ℤ) := by linarith
      exact_mod_cast hz
    · exfalso
      have hperf : ArithmeticFunction.sigma 1 k = 2 * k := by
        have hz : (ArithmeticFunction.sigma 1 k : ℤ) = ((2 * k : ℕ) : ℤ) := by
          push_cast
          linarith
        exact_mod_cast hz
      obtain ⟨hk45, hnsq, _, htouch⟩ := odd_perfect_structure hk_odd hperf
      rcases htouch with hm12 | hm36
      · exact h1 k hk45 hm12 hnsq hperf
      · exact h2 k hk45 hm36 hnsq hperf

namespace OMA.R_oeis_a345005_R1

/-- Non-existence of non-squarefree odd perfect numbers k ≥ 45 with k ≡ 1 (mod 12). -/
def H1 : Prop :=
  ∀ k : ℕ, 45 ≤ k → k % 12 = 1 → ¬ Squarefree k →
    ArithmeticFunction.sigma 1 k ≠ 2 * k

/-- Non-existence of non-squarefree odd perfect numbers k ≥ 45 with k ≡ 9 (mod 36). -/
def H2 : Prop :=
  ∀ k : ℕ, 45 ≤ k → k % 36 = 9 → ¬ Squarefree k →
    ArithmeticFunction.sigma 1 k ≠ 2 * k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345005.main :=
  main_from_hyps

private lemma necessity_aux
    (hmain : type_of% @OMA.S_oeis_a345005.main)
    {k : ℕ} (hk_odd : Odd k) (hperf : ArithmeticFunction.sigma 1 k = 2 * k) : False := by
  have hk1 : 1 ≤ k := by have := Nat.odd_iff.mp hk_odd; omega
  have hfact := master_factorization hk1
  have hsig0 : (ArithmeticFunction.sigma 1 k : ℤ) - 2 * (k : ℤ) = 0 := by
    have hz : (ArithmeticFunction.sigma 1 k : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hperf
    linarith
  rw [hsig0, mul_zero] at hfact
  have hR_pos : (0 : ℤ) < (OMA.S_oeis_a345005.A003557 k : ℤ) := by
    exact_mod_cast (A003557_pos_and_dvd hk1).1
  have heq98 : OMA.S_oeis_a345005.A344998 k = OMA.S_oeis_a345005.A344999 k := by
    rcases mul_eq_zero.mp hfact with hR0 | hd0 <;> linarith
  have had_eq_psi : OMA.S_oeis_a345005.ad k = OMA.S_oeis_a345005.psi k :=
    (hmain k hk_odd).mpr heq98
  exact (odd_perfect_structure hk_odd hperf).2.2.1 had_eq_psi

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a345005.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro k _ hm12 _ hperf
    exact necessity_aux hmain (Nat.odd_iff.mpr (by omega)) hperf
  · intro k _ hm36 _ hperf
    exact necessity_aux hmain (Nat.odd_iff.mpr (by omega)) hperf

end OMA.R_oeis_a345005_R1
