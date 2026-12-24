import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1

namespace OMA.Aux470

lemma sig_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ i ∈ (a * b).divisors, i = (∑ i ∈ a.divisors, i) * ∑ i ∈ b.divisors, i := by
  have := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_one_apply] using this

lemma mem4 {q p a b c e : ℕ} (hq : q.Prime) (hp : p.Prime) (h : q ∣ 3 ^ a * 5 ^ b * 7 ^ c * p ^ e) :
    q = 3 ∨ q = 5 ∨ q = 7 ∨ q = p := by
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h))))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h))))

lemma card4 (p a b c e : ℕ) (hp : p.Prime) : (3 ^ a * 5 ^ b * 7 ^ c * p ^ e).primeFactors.card ≤ 4 := by
  have hsub : (3 ^ a * 5 ^ b * 7 ^ c * p ^ e).primeFactors ⊆ ({3, 5, 7, p} : Finset ℕ) := by
    intro q hq
    have h := mem4 (Nat.prime_of_mem_primeFactors hq) hp (Nat.dvd_of_mem_primeFactors hq)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h
  refine (Finset.card_le_card hsub).trans ?_
  first
    | exact Finset.card_le_four
    | exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))

lemma contra {n d : ℕ} (hn : 0 < n) (hp : ∀ d ∈ n.properDivisors, d.Deficient)
    (hc : n.primeFactors.card = 9) (hd : d ∣ n) (hcard : d.primeFactors.card ≤ 4)
    (hs : 2 * d ≤ ∑ i ∈ d.divisors, i) : False := by
  have hne : d ≠ n := by
    rintro rfl
    omega
  have hdp : d ∈ n.properDivisors :=
    Nat.mem_properDivisors.2 ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne⟩
  have h := hp d hdp
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  omega

lemma foldr_ok (v : ℕ → ℕ) : ∀ (L : List ℕ) (c : ℕ), L.Pairwise (· < ·) →
    (∀ p ∈ L, c ≤ p ∧ p.Prime ∧ 2 < p ∧ 0 < v p) →
    (L.map (fun p => (p, v p))).foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) c
  | [], c, _, _ => by first | trivial | simp
  | p :: L, c, hpw, hall => by
    simp only [List.map_cons, List.foldr_cons]
    obtain ⟨h1, h2, h3, h4⟩ := hall p (by simp)
    have hodd : Odd p := h2.odd_of_ne_two (by omega)
    refine ⟨h1, h3, h2, hodd, h4, ?_⟩
    rw [List.pairwise_cons] at hpw
    apply foldr_ok v L (p + 2) hpw.2
    intro q hq
    obtain ⟨g1, g2, g3, g4⟩ := hall q (by simp [hq])
    have hpq := hpw.1 q hq
    have hoddq : Odd q := g2.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at hodd hoddq
    exact ⟨by omega, g2, g3, g4⟩

theorem solve : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1.H1]
  intro hcl n hn ho ha hp h3 hc h5 hlo hhi hmod h7
  by_contra hpp
  have hnpos : 0 < n := ho.pos
  have hn0 : n ≠ 0 := hnpos.ne'
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hv5 : 0 < n.factorization 5 := hp5.factorization_pos_of_dvd hn0 h5
  have hv7 : 0 < n.factorization 7 := hp7.factorization_pos_of_dvd hn0 h7
  have h9 : 3 ^ 2 ∣ n := (hp3.pow_dvd_iff_le_factorization hn0).2 hlo
  have hv3 : n.factorization 3 = 2 := by
    by_contra hne
    have h81 : 3 ^ 4 ∣ n := (hp3.pow_dvd_iff_le_factorization hn0).2 (by omega)
    have hd : 3 ^ 4 * 5 ^ 1 * 7 ^ 1 * 3 ^ 0 ∣ n := by
      rw [show (3 ^ 4 * 5 ^ 1 * 7 ^ 1 * 3 ^ 0 : ℕ) = 3 ^ 4 * 5 * 7 by norm_num]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by first | norm_num | decide)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by first | norm_num | decide) h81 h5) h7
    refine contra hnpos hp hc hd (card4 3 4 1 1 0 hp3) ?_
    rw [show (3 ^ 4 * 5 ^ 1 * 7 ^ 1 * 3 ^ 0 : ℕ) = 81 * 35 by norm_num,
      sig_mul (a := 81) (b := 35) (by first | norm_num | decide)]
    decide +kernel
  have hv5' : n.factorization 5 = 1 := by
    by_contra hne
    have h25 : 5 ^ 2 ∣ n := (hp5.pow_dvd_iff_le_factorization hn0).2 (by omega)
    have hd : 3 ^ 2 * 5 ^ 2 * 7 ^ 1 * 3 ^ 0 ∣ n := by
      rw [show (3 ^ 2 * 5 ^ 2 * 7 ^ 1 * 3 ^ 0 : ℕ) = 3 ^ 2 * 5 ^ 2 * 7 by norm_num]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by first | norm_num | decide)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by first | norm_num | decide) h9 h25) h7
    refine contra hnpos hp hc hd (card4 3 2 2 1 0 hp3) ?_
    rw [show (3 ^ 2 * 5 ^ 2 * 7 ^ 1 * 3 ^ 0 : ℕ) = 9 * 175 by norm_num,
      sig_mul (a := 9) (b := 175) (by first | norm_num | decide)]
    decide +kernel
  have hv7' : n.factorization 7 = 1 := by
    by_contra hne
    have h49 : 7 ^ 2 ∣ n := (hp7.pow_dvd_iff_le_factorization hn0).2 (by omega)
    have hd : 3 ^ 2 * 5 ^ 1 * 7 ^ 2 * 3 ^ 0 ∣ n := by
      rw [show (3 ^ 2 * 5 ^ 1 * 7 ^ 2 * 3 ^ 0 : ℕ) = 3 ^ 2 * 5 * 7 ^ 2 by norm_num]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by first | norm_num | decide)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by first | norm_num | decide) h9 h5) h49
    refine contra hnpos hp hc hd (card4 3 2 1 2 0 hp3) ?_
    rw [show (3 ^ 2 * 5 ^ 1 * 7 ^ 2 * 3 ^ 0 : ℕ) = 9 * 245 by norm_num,
      sig_mul (a := 9) (b := 245) (by first | norm_num | decide)]
    decide +kernel
  have hbig : ∀ p ∈ n.primeFactors, p ≠ 3 → p ≠ 5 → p ≠ 7 → 105 ≤ p := by
    intro p hpf h3' h5' h7'
    have hpp' := Nat.prime_of_mem_primeFactors hpf
    have hpd := Nat.dvd_of_mem_primeFactors hpf
    by_contra hlt
    have hcop : Nat.Coprime (3 ^ 2 * 5 * 7) p := by
      have a3 : Nat.Coprime 3 p := (Nat.coprime_primes hp3 hpp').2 (Ne.symm h3')
      have a5 : Nat.Coprime 5 p := (Nat.coprime_primes hp5 hpp').2 (Ne.symm h5')
      have a7 : Nat.Coprime 7 p := (Nat.coprime_primes hp7 hpp').2 (Ne.symm h7')
      exact Nat.Coprime.mul (Nat.Coprime.mul (Nat.Coprime.pow_left 2 a3) a5) a7
    have hd : 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * p ^ 1 ∣ n := by
      simp only [pow_one]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by first | norm_num | decide)
          (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by first | norm_num | decide) h9 h5) h7) hpd
    have e315 : (3 ^ 2 * 5 * 7 : ℕ) = 315 := by norm_num
    rw [e315] at hcop
    have hsp : ∑ i ∈ p.divisors, i = p + 1 := by
      first
        | exact Nat.Prime.sum_divisors hpp'
        | (rw [Nat.Prime.divisors hpp', Finset.sum_pair (by have := hpp'.two_le; omega)]; ring)
    have h315 : ∑ i ∈ Nat.divisors 315, i = 624 := by decide +kernel
    refine contra hnpos hp hc hd (card4 p 2 1 1 1 hpp') ?_
    rw [show (3 ^ 2 * 5 ^ 1 * 7 ^ 1 * p ^ 1 : ℕ) = 315 * p by ring, sig_mul hcop, hsp, h315]
    omega
  obtain ⟨L, hL⟩ : ∃ L : List ℕ, L = (List.range (n + 1)).filter
      (fun p => decide (p ∈ n.primeFactors ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7)) := ⟨_, rfl⟩
  have hLpw : L.Pairwise (· < ·) := by
    rw [hL]
    first
      | exact List.Pairwise.filter _ List.pairwise_lt_range
      | exact List.Pairwise.filter _ (List.pairwise_lt_range (n + 1))
      | exact List.Pairwise.filter _ (List.pairwise_lt_range (n := n + 1))
  have hLmem : ∀ p, p ∈ L ↔ p ∈ n.primeFactors ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 := by
    intro p
    rw [hL]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hnpos (Nat.dvd_of_mem_primeFactors h.1)), h⟩
  have hLnodup : L.Nodup := by
    unfold List.Nodup
    exact hLpw.imp (fun h => Nat.ne_of_lt h)
  have h3m : 3 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp3, h3, hn0⟩
  have h5m : 5 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp5, h5, hn0⟩
  have h7m : 7 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp7, h7, hn0⟩
  have hpfeq : n.primeFactors = insert 3 (insert 5 (insert 7 L.toFinset)) := by
    ext q
    simp only [Finset.mem_insert, List.mem_toFinset, hLmem]
    constructor
    · intro hq
      by_cases a : q = 3
      · exact Or.inl a
      by_cases b : q = 5
      · exact Or.inr (Or.inl b)
      by_cases c : q = 7
      · exact Or.inr (Or.inr (Or.inl c))
      exact Or.inr (Or.inr (Or.inr ⟨hq, a, b, c⟩))
    · rintro (rfl | rfl | rfl | ⟨hq, -⟩) <;> assumption
  have n3 : (3 : ℕ) ∉ insert 5 (insert 7 L.toFinset) := by simp [hLmem]
  have n5 : (5 : ℕ) ∉ insert 7 L.toFinset := by simp [hLmem]
  have n7 : (7 : ℕ) ∉ L.toFinset := by simp [hLmem]
  have e1 : ∀ (a : ℕ) (s : Finset ℕ), a ∉ s → (insert a s).card = s.card + 1 := by
    intro a s h
    simp [h]
  have hprodn : 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (L.map (fun p => p ^ n.factorization p)).prod)) = n := by
    have h := Nat.factorization_prod_pow_eq_self hn0
    simp only [Finsupp.prod, Nat.support_factorization] at h
    have hl : ∏ x ∈ L.toFinset, x ^ n.factorization x = (L.map (fun x => x ^ n.factorization x)).prod := by
      first | exact List.prod_toFinset _ hLnodup | exact List.prod_toFinset hLnodup
    rw [hpfeq, Finset.prod_insert n3, Finset.prod_insert n5, Finset.prod_insert n7, hl,
      hv3, hv5', hv7'] at h
    exact h
  have hall : ∀ F : ℕ × ℕ → ℕ, (∀ a b, F (a, b) = a ^ b) →
      ((([(3, 2), (5, 1), (7, 1)] : List (ℕ × ℕ)) ++
        L.map (fun p => (p, n.factorization p))).map F).prod = n := by
    intro F hF
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, hF,
      List.prod_append, List.prod_cons, List.prod_nil]
    calc _ = 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (L.map (fun p => p ^ n.factorization p)).prod)) := by ring
      _ = n := hprodn
  have hxs : ∀ x ∈ ([(3, 2), (5, 1), (7, 1)] : List (ℕ × ℕ)), x.1.Prime ∧ x.1 ≤ 7 := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  refine hcl [(3, 2), (5, 1), (7, 1)] (L.map (fun p => (p, n.factorization p)))
    ⟨?_, ?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ ?_
  · exact .cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
      (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩ .nil))
  · apply foldr_ok n.factorization L 105 hLpw
    intro p hpL
    obtain ⟨hpf, x3, x5, x7⟩ := (hLmem p).1 hpL
    have hb := hbig p hpf x3 x5 x7
    have hpr := Nat.prime_of_mem_primeFactors hpf
    exact ⟨hb, hpr, by omega, hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpf)⟩
  · rw [List.length_map, ← List.toFinset_card_of_nodup hLnodup]
    have hc' := hc
    rw [hpfeq, e1 _ _ n3, e1 _ _ n5, e1 _ _ n7] at hc'
    omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (hxs x hx).1
    · obtain ⟨p, hpL, rfl⟩ := List.mem_map.1 hx
      exact Nat.prime_of_mem_primeFactors ((hLmem p).1 hpL).1
  · rw [List.pairwise_append]
    refine ⟨by decide, ?_, ?_⟩
    · exact List.pairwise_map.2 (hLpw.imp (fun h => h))
    · intro a ha b hb
      obtain ⟨p, hpL, rfl⟩ := List.mem_map.1 hb
      have ha7 := (hxs a ha).2
      obtain ⟨hpf, x3, x5, x7⟩ := (hLmem p).1 hpL
      have := hbig p hpf x3 x5 x7
      show a.1 < p
      omega
  · rw [hall]
    · exact hn
    · intro a b
      rfl
  · rw [hall]
    · exact ⟨ha, hpp⟩
    · intro a b
      rfl
  · rw [hall]
    · exact hp
    · intro a b
      rfl

end OMA.Aux470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  exact OMA.Aux470.solve
