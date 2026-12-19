import OMAReductions.R_oeis_a326042_R1

-- Step oeis-a326042.R1.H1: hypothesis H1 of reduction oeis-a326042.R1
-- Credit: @shingokmg

open OMA.S_oeis_a326042

private noncomputable def nextP (p : ℕ) : ℕ :=
  Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)

private noncomputable def prevP (p : ℕ) : ℕ :=
  Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)

private lemma nextP_prime (p : ℕ) : (nextP p).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

private lemma nextP_gt {p : ℕ} (hp : p.Prime) : p < nextP p := by
  unfold nextP
  calc p = Nat.nth Nat.Prime (Nat.count Nat.Prime p) := (Nat.nth_count hp).symm
    _ < Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) :=
      Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self _)

private lemma nextP_ne_two (p : ℕ) : nextP p ≠ 2 := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hlt : Nat.nth Nat.Prime 0 < nextP p :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.succ_pos _)
  omega

private lemma nextP_odd (p : ℕ) : Odd (nextP p) :=
  (nextP_prime p).odd_of_ne_two (nextP_ne_two p)

private lemma nextP_inj_on_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : nextP p = nextP q) : p = q := by
  have h1 : Nat.count Nat.Prime p + 1 = Nat.count Nat.Prime q + 1 :=
    Nat.nth_injective Nat.infinite_setOf_prime h
  have h2 : Nat.count Nat.Prime p = Nat.count Nat.Prime q := by omega
  rw [← Nat.nth_count hp, ← Nat.nth_count hq, h2]

private lemma nextP_prevP {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    nextP (prevP q) = q := by
  have hgt : 2 < q := by have := hq.two_le; omega
  have hpos : 0 < Nat.count Nat.Prime q := by
    have h3 : Nat.count Nat.Prime 3 = 1 := by decide
    have hle : Nat.count Nat.Prime 3 ≤ Nat.count Nat.Prime q :=
      Nat.count_monotone Nat.Prime (by omega)
    omega
  unfold nextP prevP
  rw [Nat.count_nth_of_infinite Nat.infinite_setOf_prime, Nat.sub_add_cancel hpos,
    Nat.nth_count hq]

private lemma prevP_prime {q : ℕ} : (prevP q).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

private lemma nextP_two : nextP 2 = 3 := by
  have h2 : Nat.count Nat.Prime 2 = 0 := by decide
  unfold nextP
  rw [h2, zero_add]
  exact Nat.nth_prime_one_eq_three

private lemma nextP_three : nextP 3 = 5 := by
  have h3 : Nat.count Nat.Prime 3 = 1 := by
    have : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
    rw [← this, Nat.count_nth_of_infinite Nat.infinite_setOf_prime]
  unfold nextP
  rw [h3]
  exact Nat.nth_prime_two_eq_five

private lemma nextP_five : nextP 5 = 7 := by
  have h5 : Nat.count Nat.Prime 5 = 2 := by
    have : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
    rw [← this, Nat.count_nth_of_infinite Nat.infinite_setOf_prime]
  have h7 : Nat.nth Nat.Prime 3 = 7 := by
    have hcount : Nat.count Nat.Prime 7 = 3 := by decide
    rw [← hcount, Nat.nth_count (by decide : Nat.Prime 7)]
  unfold nextP; rw [h5]; exact h7

private lemma nextP_seven : nextP 7 = 11 := by
  have h7 : Nat.count Nat.Prime 7 = 3 := by decide
  have h11 : Nat.nth Nat.Prime 4 = 11 := by
    have hcount : Nat.count Nat.Prime 11 = 4 := by decide
    rw [← hcount, Nat.nth_count (by decide : Nat.Prime 11)]
  unfold nextP; rw [h7]; exact h11

private lemma nextP_eleven : nextP 11 = 13 := by
  have h11 : Nat.count Nat.Prime 11 = 4 := by decide
  have h13 : Nat.nth Nat.Prime 5 = 13 := by
    have hcount : Nat.count Nat.Prime 13 = 5 := by decide
    rw [← hcount, Nat.nth_count (by decide : Nat.Prime 13)]
  unfold nextP; rw [h11]; exact h13

private lemma A003961_eq_prod (n : ℕ) :
    A003961 n = ∏ p ∈ n.primeFactors, nextP p ^ n.factorization p := by
  unfold A003961 nextP
  rw [Finsupp.prod]
  rfl

private lemma A003961_one : A003961 1 = 1 := by
  simp [A003961_eq_prod]

private lemma A003961_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    A003961 (x * y) = A003961 x * A003961 y := by
  unfold A003961
  rw [Nat.factorization_mul hx hy, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private lemma A003961_prime_pow {p e : ℕ} (hp : p.Prime) :
    A003961 (p ^ e) = nextP p ^ e := by
  unfold A003961 nextP
  rw [hp.factorization_pow]
  exact Finsupp.prod_single_index (pow_zero _)

private lemma A003961_pos (n : ℕ) : 0 < A003961 n := by
  rw [A003961_eq_prod]
  exact Finset.prod_pos fun p _ => pow_pos (nextP_prime p).pos _

private lemma A003961_odd (n : ℕ) : Odd (A003961 n) := by
  rw [A003961_eq_prod]
  induction n.primeFactors using Finset.cons_induction with
  | empty => simp
  | cons p s hp ih =>
    rw [Finset.prod_cons]
    exact ((nextP_odd p).pow).mul ih

private lemma A003961_A064989_mul_two_pow {m : ℕ} (hm : m ≠ 0) :
    A003961 (A064989 m) * 2 ^ m.factorization 2 = m := by
  have hprod : A064989 m = ∏ p ∈ m.primeFactors, if p = 2 then 1 else prevP p ^ m.factorization p := by
    unfold A064989 prevP; rw [Finsupp.prod]; rfl
  have hmap : A003961 (A064989 m) = ∏ p ∈ m.primeFactors, if p = 2 then 1 else p ^ m.factorization p := by
    rw [hprod]
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        A003961 (∏ p ∈ s, if p = 2 then 1 else prevP p ^ m.factorization p) =
          ∏ p ∈ s, if p = 2 then 1 else p ^ m.factorization p := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp [A003961_one]
      | cons p s hp ih =>
        have hpp : p.Prime := hs p (Finset.mem_cons_self _ _)
        have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
        rw [Finset.prod_cons, Finset.prod_cons]
        have h1ne : (if p = 2 then 1 else prevP p ^ m.factorization p) ≠ 0 := by
          split_ifs
          · exact one_ne_zero
          · exact pow_ne_zero _ prevP_prime.ne_zero
        have h2ne : (∏ q ∈ s, if q = 2 then 1 else prevP q ^ m.factorization q) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun q _ => ?_
          split_ifs
          · exact one_ne_zero
          · exact pow_ne_zero _ prevP_prime.ne_zero
        rw [A003961_mul h1ne h2ne, ih hs']
        congr 1
        split_ifs with hp2
        · exact A003961_one
        · rw [A003961_prime_pow prevP_prime, nextP_prevP hpp hp2]
    exact haux m.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [hmap]
  by_cases h2 : 2 ∈ m.primeFactors
  · have := Finset.mul_prod_erase m.primeFactors (fun p => p ^ m.factorization p) h2
    have h1 : (∏ p ∈ m.primeFactors, if p = 2 then 1 else p ^ m.factorization p) =
        ∏ p ∈ m.primeFactors.erase 2, p ^ m.factorization p := by
      rw [← Finset.mul_prod_erase m.primeFactors _ h2, if_pos rfl, one_mul]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [if_neg (Finset.ne_of_mem_erase hp)]
    rw [h1, mul_comm, this]
    exact Nat.factorization_prod_pow_eq_self hm
  · have hf2 : m.factorization 2 = 0 := Finsupp.notMem_support_iff.mp h2
    rw [hf2, pow_zero, mul_one]
    have h1 : (∏ p ∈ m.primeFactors, if p = 2 then 1 else p ^ m.factorization p) =
        ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [if_neg (fun h : p = 2 => h2 (h ▸ hp))]
    rw [h1]
    exact Nat.factorization_prod_pow_eq_self hm

private lemma A003961_factorization_nextP {n p : ℕ} (hp : p.Prime) :
    (A003961 n).factorization (nextP p) = n.factorization p := by
  rw [A003961_eq_prod]
  have haux : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
      (∏ q ∈ s, nextP q ^ n.factorization q).factorization (nextP p) =
        if p ∈ s then n.factorization p else 0 := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons q s hq ih =>
      have hqp : q.Prime := hs q (Finset.mem_cons_self _ _)
      have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_cons_of_mem hr)
      rw [Finset.prod_cons, Nat.factorization_mul (pow_ne_zero _ (nextP_prime q).ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (nextP_prime r).ne_zero)]
      simp only [Finsupp.coe_add, Pi.add_apply, (nextP_prime q).factorization_pow,
        Finsupp.single_apply, ih hs', Finset.mem_cons]
      by_cases hpq : p = q
      · subst hpq
        simp [hq]
      · have hne : nextP q ≠ nextP p := fun h => hpq (nextP_inj_on_prime hqp hp h).symm
        simp [hne, hpq]
  rw [haux n.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq)]
  by_cases hmem : p ∈ n.primeFactors
  · simp [hmem]
  · have hns : p ∉ n.factorization.support := by simpa [Nat.support_factorization] using hmem
    simp [hmem, Finsupp.notMem_support_iff.mp hns]

private lemma A003961_primeFactors (n : ℕ) :
    (A003961 n).primeFactors = n.primeFactors.image nextP := by
  ext q
  simp only [Finset.mem_image]
  constructor
  · intro hq
    rw [A003961_eq_prod] at hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ ∏ p ∈ n.primeFactors, nextP p ^ n.factorization p :=
      Nat.dvd_of_mem_primeFactors hq
    obtain ⟨p, hp, hqp_dvd⟩ := (hqp.prime.dvd_finset_prod_iff _).mp hqdvd
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hqe : q = nextP p := (Nat.prime_dvd_prime_iff_eq hqp (nextP_prime p)).mp
      (hqp.dvd_of_dvd_pow hqp_dvd)
    exact ⟨p, hp, hqe.symm⟩
  · rintro ⟨p, hp, rfl⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.mem_primeFactors]
    refine ⟨nextP_prime p, ?_, (A003961_pos n).ne'⟩
    have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hfe : (A003961 n).factorization (nextP p) ≠ 0 := by
      rw [A003961_factorization_nextP hpp]; exact hne
    exact Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfe)

private lemma sigma_eq_prod_primeFactors (m : ℕ) (hm : m ≠ 0) :
    ArithmeticFunction.sigma 1 m =
      ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p ^ m.factorization p) := by
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm]
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ArithmeticFunction.sigma 1 (∏ p ∈ s, p ^ m.factorization p) =
        ∏ p ∈ s, ArithmeticFunction.sigma 1 (p ^ m.factorization p) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons p s hp ih =>
      have hpp : p.Prime := hs p (Finset.mem_cons_self _ _)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
      rw [Finset.prod_cons, Finset.prod_cons]
      have hcop : Nat.Coprime (p ^ m.factorization p) (∏ q ∈ s, q ^ m.factorization q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hqp : q.Prime := hs' q hq
        have hne : p ≠ q := fun h => hp (h ▸ hq)
        exact ((Nat.coprime_primes hpp hqp).2 hne).pow _ _
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs']
  exact haux m.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

private lemma sigma_prime_pow_rat_lt {p e : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.sigma 1 (p ^ e) : ℚ) < (p ^ e : ℚ) * ((p : ℚ) / (p - 1)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hsub : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr hp1
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hsum : (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 :=
    geom_sum_mul (p : ℚ) (e + 1)
  have hcast : ((∑ i ∈ Finset.range (e + 1), p ^ i : ℕ) : ℚ) = ∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i := by
    push_cast; rfl
  rw [hcast, ← mul_div_assoc, lt_div_iff₀ hsub]
  have h1 : (p : ℚ) ^ (e + 1) - 1 < (p : ℚ) ^ (e + 1) := by linarith
  have h2 : (p : ℚ) ^ e * (p : ℚ) = (p : ℚ) ^ (e + 1) := by rw [pow_succ]
  nlinarith [hsum]

private lemma sigma_one_pos {m : ℕ} (hm : 0 < m) : 0 < ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.sigma_apply]
  exact Finset.sum_pos (fun d hd => pow_pos (Nat.pos_of_mem_divisors hd) 1)
    ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩

private lemma sigma_rat_lt_prod {m : ℕ} (hm : 1 < m) :
    (ArithmeticFunction.sigma 1 m : ℚ) <
      (m : ℚ) * ∏ p ∈ m.primeFactors, ((p : ℚ) / (p - 1)) := by
  have hm0 : m ≠ 0 := by omega
  rw [sigma_eq_prod_primeFactors m hm0]
  have hmn : (m : ℚ) = ∏ p ∈ m.primeFactors, (p : ℚ) ^ m.factorization p := by
    have := Nat.factorization_prod_pow_eq_self hm0
    conv_lhs => rw [← this]
    push_cast; rfl
  rw [hmn, ← Finset.prod_mul_distrib]
  push_cast
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hm0⟩⟩
  exact Finset.prod_lt_prod_of_nonempty
    (fun p hp => by
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact_mod_cast sigma_one_pos (pow_pos hpp.pos _))
    (fun p hp => sigma_prime_pow_rat_lt (Nat.prime_of_mem_primeFactors hp))
    hne

private lemma rat_div_sub_one_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) / (b - 1)) ≤ ((a : ℚ) / (a - 1)) := by
  have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by
    have : (2 : ℚ) ≤ a := by exact_mod_cast ha
    linarith
  have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by
    have : (2 : ℚ) ≤ b := by exact_mod_cast (ha.trans hab)
    linarith
  rw [div_le_div_iff₀ hb1 ha1]
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  nlinarith

private lemma prod_primes_ge_of_card_ge_six {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hcard : 6 ≤ s.card) : 5000 < ∏ p ∈ s, p := by
  let small : Finset ℕ := {2, 3, 5, 7, 11}
  let s1 := s ∩ small
  let s2 := s \ small
  have hdisj : Disjoint s1 s2 :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : s1 ∪ s2 = s := by
    ext x; simp only [s1, s2, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hprod : ∏ p ∈ s, p = (∏ p ∈ s1, p) * (∏ p ∈ s2, p) := by
    rw [← Finset.prod_union hdisj, hunion]
  have hcards : s1.card + s2.card = s.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hs1_le : s1.card ≤ 5 := by
    calc s1.card ≤ small.card := Finset.card_le_card Finset.inter_subset_right
      _ = 5 := by decide
  have hs2_ge : ∀ p ∈ s2, 13 ≤ p := by
    intro p hp
    have hps : p ∈ s := (Finset.mem_sdiff.mp hp).1
    have hpns : p ∉ small := (Finset.mem_sdiff.mp hp).2
    have hpp : p.Prime := hs p hps
    by_contra hlt
    push_neg at hlt
    have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
      interval_cases p <;> norm_num at hpp <;> omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [small] at hpns
  have hprod2 : 13 ^ s2.card ≤ ∏ p ∈ s2, p := by
    calc 13 ^ s2.card = ∏ _p ∈ s2, 13 := by simp
      _ ≤ ∏ p ∈ s2, p := Finset.prod_le_prod' hs2_ge
  have hprod1_ge : 2 ^ s1.card ≤ ∏ p ∈ s1, p := by
    calc 2 ^ s1.card = ∏ _p ∈ s1, 2 := by simp
      _ ≤ ∏ p ∈ s1, p := Finset.prod_le_prod' fun p hp =>
        (hs p (Finset.mem_inter.mp hp).1).two_le
  rw [hprod]
  have hsmall_card : small.card = 5 := by decide
  by_cases h5 : s1.card = 5
  · have hs1_eq : s1 = small := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hp1 : ∏ p ∈ s1, p = 2310 := by rw [hs1_eq]; decide
    have h13 : 13 ≤ ∏ p ∈ s2, p :=
      le_trans (by norm_num : 13 ≤ 13 ^ 1) (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hprod2)
    nlinarith
  · by_cases h4 : s1.card = 4
    · have hp1 : 16 ≤ ∏ p ∈ s1, p := by rw [h4] at hprod1_ge; norm_num at hprod1_ge; exact hprod1_ge
      have h13 : 169 ≤ ∏ p ∈ s2, p :=
        le_trans (by norm_num : 169 ≤ 13 ^ 2) (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hprod2)
      -- actually 16 * 169 = 2704; tighten hp1: removing one element from {2,3,5,7,11} leaves product ≥ 210
      have hsub : (∏ p ∈ s1, p) * 11 ≥ 2310 := by
        obtain ⟨x, hx, hxs1⟩ : ∃ x ∈ small, x ∉ s1 := by
          by_contra hall
          push_neg at hall
          have : small ⊆ s1 := hall
          have := Finset.card_le_card this
          omega
        have hx_le : x ≤ 11 := by
          simp only [small, Finset.mem_insert, Finset.mem_singleton] at hx
          omega
        have hinsert : insert x s1 = small := by
          apply Finset.eq_of_subset_of_card_le
          · exact Finset.insert_subset hx Finset.inter_subset_right
          · rw [Finset.card_insert_of_notMem hxs1]; omega
        have hmul : x * ∏ p ∈ s1, p = 2310 := by
          rw [← Finset.prod_insert (f := fun p => p) hxs1, hinsert]; decide
        nlinarith
      nlinarith
    · by_cases h3 : s1.card = 3
      · have hp1 : 8 ≤ ∏ p ∈ s1, p := by rw [h3] at hprod1_ge; norm_num at hprod1_ge; exact hprod1_ge
        have h13 : 2197 ≤ ∏ p ∈ s2, p :=
          le_trans (by norm_num : 2197 ≤ 13 ^ 3) (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hprod2)
        nlinarith
      · have hp1 : 1 ≤ ∏ p ∈ s1, p :=
          Finset.one_le_prod' fun p hp => (hs p (Finset.mem_inter.mp hp).1).one_le
        have h13 : 28561 ≤ ∏ p ∈ s2, p :=
          le_trans (by norm_num : 28561 ≤ 13 ^ 4) (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hprod2)
        nlinarith

private lemma sigma_prime_pow_parity {q e : ℕ} (hq : q.Prime) (hodd : Odd q) :
    (Even e → Odd (ArithmeticFunction.sigma 1 (q ^ e))) ∧
    (Odd e → Even (ArithmeticFunction.sigma 1 (q ^ e))) ∧
    (Odd e → q % 4 = 3 → 4 ∣ ArithmeticFunction.sigma 1 (q ^ e)) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  induction e with
  | zero =>
    refine ⟨fun _ => by simp, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | succ k ih =>
    rw [Finset.sum_range_succ]
    refine ⟨fun he => ?_, fun ho => ?_, fun ho hq3 => ?_⟩
    · have hko : Odd k := by rcases he with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
      have hsum_even : Even (∑ i ∈ Finset.range (k + 1), q ^ i) := ih.2.1 hko
      exact hsum_even.add_odd hodd.pow
    · have hke : Even k := by rcases ho with ⟨t, ht⟩; exact ⟨t, by omega⟩
      have hsum_odd : Odd (∑ i ∈ Finset.range (k + 1), q ^ i) := ih.1 hke
      exact hsum_odd.add_odd hodd.pow
    · have hke : Even k := by rcases ho with ⟨t, ht⟩; exact ⟨t, by omega⟩
      -- Pair terms: ∑_{i=0}^{2t+1} q^i = (1 + q) * ∑_{j=0}^t q^(2j)
      rcases hke with ⟨t, rfl⟩
      clear ih ho
      induction t with
      | zero =>
        simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          pow_zero, pow_one]
        omega
      | succ m ihm =>
        have hsplit : ∑ i ∈ Finset.range (m + 1 + (m + 1) + 1 + 1), q ^ i =
            (∑ i ∈ Finset.range (m + m + 1 + 1), q ^ i) + (q ^ (m + m + 2) + q ^ (m + m + 3)) := by
          have h1 : m + 1 + (m + 1) + 1 + 1 = m + m + 3 + 1 := by omega
          have h2 : m + m + 3 = (m + m + 2) + 1 := by omega
          rw [h1, Finset.sum_range_succ, h2, Finset.sum_range_succ, add_assoc]
        rw [← Finset.sum_range_succ, hsplit]
        refine dvd_add (by rwa [Finset.sum_range_succ]) ?_
        have hfac : q ^ (m + m + 2) + q ^ (m + m + 3) = q ^ (m + m + 2) * (1 + q) := by
          rw [show m + m + 3 = (m + m + 2) + 1 by omega, pow_succ]; ring
        rw [hfac]
        exact dvd_mul_of_dvd_right (by omega : 4 ∣ 1 + q) _

private lemma sigma_eq_two_mul_of_fixed {n : ℕ} (hn2 : 2 ≤ n) (hn5000 : n ≤ 5000)
    (hfix : a n = n) : ArithmeticFunction.sigma 1 (A003961 n) = 2 * A003961 n := by
  set M := A003961 n
  have hMpos : 0 < M := A003961_pos n
  have hSpos : 0 < ArithmeticFunction.sigma 1 M := sigma_one_pos hMpos
  have hMgt1 : 1 < M := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
    have hqmem : nextP p ∈ M.primeFactors := by
      rw [A003961_primeFactors]; exact Finset.mem_image_of_mem _ hpmem
    have hqdvd : nextP p ∣ M := Nat.dvd_of_mem_primeFactors hqmem
    have hqge : 3 ≤ nextP p := by have := (nextP_prime p).two_le; have := nextP_ne_two p; omega
    have := Nat.le_of_dvd hMpos hqdvd
    omega
  have hMpow : M * 2 ^ (ArithmeticFunction.sigma 1 M).factorization 2 =
      ArithmeticFunction.sigma 1 M := by
    have h1 := A003961_A064989_mul_two_pow hSpos.ne'
    have h2 : A064989 (ArithmeticFunction.sigma 1 M) = n := hfix
    rw [h2] at h1
    exact h1
  -- Show M.primeFactors.card ≤ 5
  have hcard : M.primeFactors.card ≤ 5 := by
    rw [A003961_primeFactors]
    have hle : (n.primeFactors.image nextP).card ≤ n.primeFactors.card := Finset.card_image_le
    have hncard : n.primeFactors.card ≤ 5 := by
      by_contra hgt
      push_neg at hgt
      have hprod_lt : 5000 < ∏ p ∈ n.primeFactors, p :=
        prod_primes_ge_of_card_ge_six (fun p hp => Nat.prime_of_mem_primeFactors hp) hgt
      have hprod_dvd : (∏ p ∈ n.primeFactors, p) ∣ n :=
        Nat.prod_primeFactors_dvd n
      have hprod_le : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
      omega
    omega
  -- Bound ∏ q ∈ M.primeFactors, q/(q-1) ≤ (3/2) * (5/4)^4 < 4
  have hprod_bound : (∏ q ∈ M.primeFactors, ((q : ℚ) / (q - 1))) < 4 := by
    have hstep : (∏ q ∈ M.primeFactors, ((q : ℚ) / (q - 1))) ≤ (3 / 2 : ℚ) * (5 / 4 : ℚ) ^ 4 := by
      by_cases h3 : 3 ∈ M.primeFactors
      · rw [← Finset.mul_prod_erase M.primeFactors _ h3]
        have h3val : ((3 : ℕ) : ℚ) / ((3 : ℕ) - 1) = 3 / 2 := by norm_num
        rw [h3val]
        have herase_card : (M.primeFactors.erase 3).card ≤ 4 := by
          rw [Finset.card_erase_of_mem h3]; omega
        have herase_le : ∏ q ∈ M.primeFactors.erase 3, ((q : ℚ) / (q - 1)) ≤
            (5 / 4 : ℚ) ^ (M.primeFactors.erase 3).card := by
          calc ∏ q ∈ M.primeFactors.erase 3, ((q : ℚ) / (q - 1))
              ≤ ∏ _q ∈ M.primeFactors.erase 3, (5 / 4 : ℚ) := by
                refine Finset.prod_le_prod (fun q hq => by
                  have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
                  have hq2Q : (2 : ℚ) ≤ q := by exact_mod_cast hqp.two_le
                  exact div_nonneg (by linarith) (by linarith)) (fun q hq => ?_)
                have hqm : q ∈ M.primeFactors := Finset.mem_of_mem_erase hq
                have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
                have hqne3 : q ≠ 3 := Finset.ne_of_mem_erase hq
                have hqodd : Odd q := by
                  have hqdvd : q ∣ M := Nat.dvd_of_mem_primeFactors hqm
                  exact (A003961_odd n).of_dvd_nat hqdvd
                have hq5 : 5 ≤ q := by
                  have := hqp.two_le
                  rcases hqodd with ⟨t, ht⟩
                  omega
                have h54 : (5 / 4 : ℚ) = ((5 : ℕ) : ℚ) / ((5 : ℕ) - 1) := by norm_num
                rw [h54]
                exact rat_div_sub_one_anti (by norm_num) hq5
            _ = (5 / 4 : ℚ) ^ (M.primeFactors.erase 3).card := Finset.prod_const _
        have hpow_le : (5 / 4 : ℚ) ^ (M.primeFactors.erase 3).card ≤ (5 / 4 : ℚ) ^ 4 :=
          pow_le_pow_right₀ (by norm_num) herase_card
        linarith [mul_le_mul_of_nonneg_left (herase_le.trans hpow_le) (by norm_num : (0 : ℚ) ≤ 3 / 2)]
      · have hall_le : ∏ q ∈ M.primeFactors, ((q : ℚ) / (q - 1)) ≤
            (5 / 4 : ℚ) ^ M.primeFactors.card := by
          calc ∏ q ∈ M.primeFactors, ((q : ℚ) / (q - 1))
              ≤ ∏ _q ∈ M.primeFactors, (5 / 4 : ℚ) := by
                refine Finset.prod_le_prod (fun q hq => by
                  have hqp := Nat.prime_of_mem_primeFactors hq
                  have hq2Q : (2 : ℚ) ≤ q := by exact_mod_cast hqp.two_le
                  exact div_nonneg (by linarith) (by linarith)) (fun q hq => ?_)
                have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
                have hqne3 : q ≠ 3 := fun h => h3 (h ▸ hq)
                have hqodd : Odd q := (A003961_odd n).of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
                have hq5 : 5 ≤ q := by
                  have := hqp.two_le
                  rcases hqodd with ⟨t, ht⟩
                  omega
                have h54 : (5 / 4 : ℚ) = ((5 : ℕ) : ℚ) / ((5 : ℕ) - 1) := by norm_num
                rw [h54]
                exact rat_div_sub_one_anti (by norm_num) hq5
            _ = (5 / 4 : ℚ) ^ M.primeFactors.card := Finset.prod_const _
        have hpow_le : (5 / 4 : ℚ) ^ M.primeFactors.card ≤ (5 / 4 : ℚ) ^ 5 :=
          pow_le_pow_right₀ (by norm_num) hcard
        linarith [hall_le.trans hpow_le, show (5 / 4 : ℚ) ^ 5 ≤ (3 / 2 : ℚ) * (5 / 4 : ℚ) ^ 4 by norm_num]
    linarith [hstep, show (3 / 2 : ℚ) * (5 / 4 : ℚ) ^ 4 < 4 by norm_num]
  have hSlt4M : ArithmeticFunction.sigma 1 M < 4 * M := by
    have h1 := sigma_rat_lt_prod hMgt1
    have hMposQ : (0 : ℚ) < M := by exact_mod_cast hMpos
    have h2 : (ArithmeticFunction.sigma 1 M : ℚ) < (M : ℚ) * 4 :=
      lt_trans h1 (mul_lt_mul_of_pos_left hprod_bound hMposQ)
    have h3 : (ArithmeticFunction.sigma 1 M : ℚ) < ((4 * M : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast h3
  have hSgtM : M < ArithmeticFunction.sigma 1 M := by
    rw [ArithmeticFunction.sigma_apply]
    have h1mem : 1 ∈ M.divisors := Nat.one_mem_divisors.mpr hMpos.ne'
    have hMmem : M ∈ M.divisors := Nat.mem_divisors_self M hMpos.ne'
    have hsub : ({1, M} : Finset ℕ) ⊆ M.divisors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset (f := fun d => d ^ 1) hsub
    rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ M)] at hle
    simp only [pow_one] at hle ⊢
    omega
  set k := (ArithmeticFunction.sigma 1 M).factorization 2
  have hk1 : k = 1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, mul_one] at hMpow
      omega
    · have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
  rw [hk1, pow_one] at hMpow
  linarith

private lemma odd_perfect_euler {M : ℕ} (hMpos : 0 < M) (hModd : Odd M)
    (hperf : ArithmeticFunction.sigma 1 M = 2 * M) :
    ∃ q0 ∈ M.primeFactors,
      Odd (M.factorization q0) ∧ q0 % 4 = 1 ∧
      ∀ q ∈ M.primeFactors, q ≠ q0 → Even (M.factorization q) := by
  have hS := sigma_eq_prod_primeFactors M hMpos.ne'
  have h2dvd : 2 ∣ ArithmeticFunction.sigma 1 M := by rw [hperf]; exact dvd_mul_right 2 M
  have h4ndvd : ¬ 4 ∣ ArithmeticFunction.sigma 1 M := by
    rw [hperf]
    rcases hModd with ⟨t, ht⟩
    omega
  -- At least one prime has odd exponent
  have hex : ∃ q0 ∈ M.primeFactors, Odd (M.factorization q0) := by
    by_contra hall
    push_neg at hall
    have hoddS : Odd (ArithmeticFunction.sigma 1 M) := by
      rw [hS]
      have haux : ∀ s : Finset ℕ, (∀ q ∈ s, q ∈ M.primeFactors) →
          Odd (∏ q ∈ s, ArithmeticFunction.sigma 1 (q ^ M.factorization q)) := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => simp
        | cons q s hq ih =>
          rw [Finset.prod_cons]
          have hqm := hs q (Finset.mem_cons_self _ _)
          have hqp := Nat.prime_of_mem_primeFactors hqm
          have hqo := hModd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hqm)
          have hqe : Even (M.factorization q) := Nat.not_odd_iff_even.mp (hall q hqm)
          exact ((sigma_prime_pow_parity hqp hqo).1 hqe).mul
            (ih fun r hr => hs r (Finset.mem_cons_of_mem hr))
      exact haux M.primeFactors fun _ h => h
    rcases hoddS with ⟨t, ht⟩
    omega
  obtain ⟨q0, hq0m, hq0o⟩ := hex
  have hq0p : q0.Prime := Nat.prime_of_mem_primeFactors hq0m
  have hq0odd : Odd q0 := hModd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq0m)
  have hq0_mod : q0 % 4 = 1 := by
    by_contra hne
    have hq03 : q0 % 4 = 3 := by rcases hq0odd with ⟨t, ht⟩; omega
    have h4q0 : 4 ∣ ArithmeticFunction.sigma 1 (q0 ^ M.factorization q0) :=
      (sigma_prime_pow_parity hq0p hq0odd).2.2 hq0o hq03
    have hdvd : ArithmeticFunction.sigma 1 (q0 ^ M.factorization q0) ∣ ArithmeticFunction.sigma 1 M := by
      rw [hS]; exact Finset.dvd_prod_of_mem _ hq0m
    exact h4ndvd (h4q0.trans hdvd)
  refine ⟨q0, hq0m, hq0o, hq0_mod, ?_⟩
  intro q hqm hqne
  by_contra hne
  have hqo : Odd (M.factorization q) := Nat.not_even_iff_odd.mp hne
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hqodd : Odd q := hModd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hqm)
  have h2q0 : 2 ∣ ArithmeticFunction.sigma 1 (q0 ^ M.factorization q0) :=
    even_iff_two_dvd.mp ((sigma_prime_pow_parity hq0p hq0odd).2.1 hq0o)
  have h2q : 2 ∣ ArithmeticFunction.sigma 1 (q ^ M.factorization q) :=
    even_iff_two_dvd.mp ((sigma_prime_pow_parity hqp hqodd).2.1 hqo)
  have hpair : ArithmeticFunction.sigma 1 (q0 ^ M.factorization q0) *
      ArithmeticFunction.sigma 1 (q ^ M.factorization q) ∣ ArithmeticFunction.sigma 1 M := by
    rw [hS, ← Finset.mul_prod_erase _ _ hq0m,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hqne, hqm⟩), ← mul_assoc]
    exact dvd_mul_right _ _
  have h4 : 4 ∣ ArithmeticFunction.sigma 1 (q0 ^ M.factorization q0) *
      ArithmeticFunction.sigma 1 (q ^ M.factorization q) := by
    rcases h2q0 with ⟨a, ha⟩; rcases h2q with ⟨b, hb⟩; exact ⟨a * b, by rw [ha, hb]; ring⟩
  exact h4ndvd (h4.trans hpair)

private lemma not_sigma_eq_two_mul_three_primes {a b c q : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hq : q ∈ ({7, 11, 13} : Finset ℕ))
    (hbound : 2 ^ a * 3 ^ b * (if q = 7 then 5 else if q = 11 then 7 else 11) ^ c ≤ 5000)
    (heven_a : Even a)
    (hbc : (Odd b ∧ Even c) ∨ (Even b ∧ Odd c ∧ q = 13)) :
    ArithmeticFunction.sigma 1 (3 ^ a * 5 ^ b * q ^ c) ≠ 2 * (3 ^ a * 5 ^ b * q ^ c) := by
  have hqp : q.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  have hcop1 : Nat.Coprime (3 ^ a) (5 ^ b) :=
    ((Nat.coprime_primes (by norm_num) (by norm_num)).2 (by norm_num)).pow a b
  have hq3 : 3 ≠ q := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega
  have hq5 : 5 ≠ q := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega
  have hcop2 : Nat.Coprime (3 ^ a * 5 ^ b) (q ^ c) :=
    (((Nat.coprime_primes (by norm_num) hqp).2 hq3).pow a c).mul_left
      (((Nat.coprime_primes (by norm_num) hqp).2 hq5).pow b c)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
    ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3),
    ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5),
    ArithmeticFunction.sigma_one_apply_prime_pow hqp]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · -- q = 7, p = 5
    simp only [if_true] at hbound
    have hbc1 : Odd b ∧ Even c := by rcases hbc with h | ⟨_, _, h⟩; exact h; omega
    have hc2 : 2 ≤ c := by rcases hbc1.2 with ⟨t, ht⟩; omega
    have ha_le : a ≤ 6 := by
      by_contra h; push_neg at h
      have : 2 ^ 7 * 3 ^ 1 * 5 ^ 2 ≤ 2 ^ a * 3 ^ b * 5 ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h)
          (Nat.pow_le_pow_right (by norm_num) hb)) (Nat.pow_le_pow_right (by norm_num) hc2)
      omega
    have hb_le : b ≤ 3 := by
      by_contra h; push_neg at h
      have : 2 ^ 2 * 3 ^ 4 * 5 ^ 2 ≤ 2 ^ a * 3 ^ b * 5 ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
          (Nat.pow_le_pow_right (by norm_num) h)) (Nat.pow_le_pow_right (by norm_num) hc2)
      omega
    have hc_le : c ≤ 3 := by
      by_contra h; push_neg at h
      have : 2 ^ 2 * 3 ^ 1 * 5 ^ 4 ≤ 2 ^ a * 3 ^ b * 5 ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
          (Nat.pow_le_pow_right (by norm_num) hb)) (Nat.pow_le_pow_right (by norm_num) h)
      omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | (norm_num at hbound; omega) | (rcases heven_a with ⟨_, _⟩; omega) |
        (rcases hbc1.1 with ⟨_, _⟩; omega) | (rcases hbc1.2 with ⟨_, _⟩; omega) | decide
  · -- q = 11, p = 7
    simp only [show (11 : ℕ) ≠ 7 by decide, if_false, if_true] at hbound
    have hbc1 : Odd b ∧ Even c := by rcases hbc with h | ⟨_, _, h⟩; exact h; omega
    have hc2 : 2 ≤ c := by rcases hbc1.2 with ⟨t, ht⟩; omega
    have ha_le : a ≤ 5 := by
      by_contra h; push_neg at h
      have : 2 ^ 6 * 3 ^ 1 * 7 ^ 2 ≤ 2 ^ a * 3 ^ b * 7 ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h)
          (Nat.pow_le_pow_right (by norm_num) hb)) (Nat.pow_le_pow_right (by norm_num) hc2)
      omega
    have hb_le : b ≤ 2 := by
      by_contra h; push_neg at h
      have : 2 ^ 2 * 3 ^ 3 * 7 ^ 2 ≤ 2 ^ a * 3 ^ b * 7 ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
          (Nat.pow_le_pow_right (by norm_num) h)) (Nat.pow_le_pow_right (by norm_num) hc2)
      omega
    have hc_le : c ≤ 3 := by
      by_contra h; push_neg at h
      have : 2 ^ 2 * 3 ^ 1 * 7 ^ 4 ≤ 2 ^ a * 3 ^ b * 7 ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
          (Nat.pow_le_pow_right (by norm_num) hb)) (Nat.pow_le_pow_right (by norm_num) h)
      omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | (norm_num at hbound; omega) | (rcases heven_a with ⟨_, _⟩; omega) |
        (rcases hbc1.1 with ⟨_, _⟩; omega) | (rcases hbc1.2 with ⟨_, _⟩; omega) | decide
  · -- q = 13, p = 11
    simp only [show (13 : ℕ) ≠ 7 by decide, show (13 : ℕ) ≠ 11 by decide, if_false] at hbound
    have ha_le : a ≤ 7 := by
      by_contra h; push_neg at h
      have : 2 ^ 8 * 3 ^ 1 * 11 ^ 1 ≤ 2 ^ a * 3 ^ b * 11 ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h)
          (Nat.pow_le_pow_right (by norm_num) hb)) (Nat.pow_le_pow_right (by norm_num) hc)
      omega
    have hb_le : b ≤ 4 := by
      by_contra h; push_neg at h
      have : 2 ^ 2 * 3 ^ 5 * 11 ^ 1 ≤ 2 ^ a * 3 ^ b * 11 ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
          (Nat.pow_le_pow_right (by norm_num) h)) (Nat.pow_le_pow_right (by norm_num) hc)
      omega
    have hc_le : c ≤ 2 := by
      by_contra h; push_neg at h
      have : 2 ^ 2 * 3 ^ 1 * 11 ^ 3 ≤ 2 ^ a * 3 ^ b * 11 ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
          (Nat.pow_le_pow_right (by norm_num) hb)) (Nat.pow_le_pow_right (by norm_num) h)
      omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | (norm_num at hbound; omega) | (rcases heven_a with ⟨_, _⟩; omega) |
        (rcases hbc with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ <;> omega) | decide

private lemma prod_two_odd_primes_ge {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hx3 : 3 ≤ x) (hy3 : 3 ≤ y) (hxy : x ≠ y) : 15 ≤ x * y := by
  have hx4 : x ≠ 4 := by rintro rfl; norm_num at hx
  have hy4 : y ≠ 4 := by rintro rfl; norm_num at hy
  by_cases h1 : x = 3
  · have : 5 ≤ y := by omega
    nlinarith
  · have : 5 ≤ x := by omega
    nlinarith

private lemma prod_three_odd_primes_ge {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (ha3 : 3 ≤ a) (hb3 : 3 ≤ b) (hc3 : 3 ≤ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 105 ≤ a * b * c := by
  have h15ab := prod_two_odd_primes_ge ha hb ha3 hb3 hab
  have h15ac := prod_two_odd_primes_ge ha hc ha3 hc3 hac
  have h15bc := prod_two_odd_primes_ge hb hc hb3 hc3 hbc
  have hnot : ∀ x : ℕ, x.Prime → 3 ≤ x → x ≠ 4 ∧ x ≠ 6 := by
    intro x hx _; exact ⟨by rintro rfl; norm_num at hx, by rintro rfl; norm_num at hx⟩
  have := hnot a ha ha3; have := hnot b hb hb3; have := hnot c hc hc3
  by_cases ha7 : 7 ≤ a
  · nlinarith
  · by_cases hb7 : 7 ≤ b
    · nlinarith
    · by_cases hc7 : 7 ≤ c
      · nlinarith
      · omega

theorem OMA.solution : OMA.R_oeis_a326042_R1.H1 := by
  intro n hn1 hn5000 hfix
  by_contra hne1
  have hn2 : 2 ≤ n := by omega
  set M := A003961 n
  have hMpos : 0 < M := A003961_pos n
  have hModd : Odd M := A003961_odd n
  have hperf : ArithmeticFunction.sigma 1 M = 2 * M :=
    sigma_eq_two_mul_of_fixed hn2 hn5000 hfix
  have hMgt1 : 1 < M := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hqmem : nextP p ∈ M.primeFactors := by
      rw [A003961_primeFactors]
      exact Finset.mem_image_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
    have := Nat.le_of_dvd hMpos (Nat.dvd_of_mem_primeFactors hqmem)
    have := (nextP_prime p).two_le
    omega
  have hprod_gt2 : (2 : ℚ) < ∏ q ∈ M.primeFactors, ((q : ℚ) / (q - 1)) := by
    have h1 := sigma_rat_lt_prod hMgt1
    rw [hperf] at h1
    push_cast at h1
    have hMposQ : (0 : ℚ) < M := by exact_mod_cast hMpos
    nlinarith
  -- Euler structure on M, pulled back to n
  obtain ⟨q0, hq0m, hq0o, hq0mod, hq_even⟩ := odd_perfect_euler hMpos hModd hperf
  rw [A003961_primeFactors] at hq0m
  obtain ⟨p0, hp0m, rfl⟩ := Finset.mem_image.mp hq0m
  have hp0p : p0.Prime := Nat.prime_of_mem_primeFactors hp0m
  have hp0_ne2 : p0 ≠ 2 := by
    rintro rfl; rw [nextP_two] at hq0mod; omega
  have hp_even : ∀ p ∈ n.primeFactors, p ≠ p0 → Even (n.factorization p) := by
    intro p hpm hpne
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hqm : nextP p ∈ M.primeFactors := by
      rw [A003961_primeFactors]; exact Finset.mem_image_of_mem _ hpm
    have hqne : nextP p ≠ nextP p0 := fun h => hpne (nextP_inj_on_prime hpp hp0p h)
    have hev := hq_even (nextP p) hqm hqne
    rwa [A003961_factorization_nextP hpp] at hev
  have hp0_odd : Odd (n.factorization p0) := by
    rwa [A003961_factorization_nextP hp0p] at hq0o
  -- Step 1: 2 ∈ n.primeFactors
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2n
    -- Every prime factor of n is ≥ 3, and at most 3 of them (else n ≥ 3*5^2*7^2*... wait:
    -- 3 distinct odd primes with even exp ≥ 2 give product ≥ 3^2 * 5^2 * 7^2 = 11025 > 5000)
    have hncard : n.primeFactors.card ≤ 3 := by
      by_contra hgt; push_neg at hgt
      have hcard_er : 3 ≤ (n.primeFactors.erase p0).card := by
        rw [Finset.card_erase_of_mem hp0m]; omega
      -- Pick 3 distinct odd primes from n.primeFactors.erase p0
      have hsq_dvd : (∏ p ∈ n.primeFactors.erase p0, p ^ 2) ∣ n := by
        conv_rhs => rw [← Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0)]
        have hsub : n.primeFactors.erase p0 ⊆ n.primeFactors := Finset.erase_subset _ _
        refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
          (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
        have hpm : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
        have hge2 : 2 ≤ n.factorization p := by
          have hne0 : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hpm
          rcases hp_even p hpm (Finset.ne_of_mem_erase hp) with ⟨t, ht⟩
          omega
        exact Nat.pow_dvd_pow p hge2
      have hprod_ge : 105 ≤ ∏ p ∈ n.primeFactors.erase p0, p := by
        -- 3 distinct odd primes have product ≥ 3 * 5 * 7 = 105
        let s := n.primeFactors.erase p0
        have hscard : 3 ≤ s.card := hcard_er
        have hs_odd : ∀ p ∈ s, p.Prime ∧ 3 ≤ p := by
          intro p hp
          have hpm := Finset.mem_of_mem_erase hp
          have hpp := Nat.prime_of_mem_primeFactors hpm
          have hne2 : p ≠ 2 := fun h => h2n (h ▸ hpm)
          exact ⟨hpp, by have := hpp.two_le; omega⟩
        obtain ⟨a, ha, s1, hs1, hcard1⟩ : ∃ a ∈ s, ∃ s1, s1 = s.erase a ∧ 2 ≤ s1.card := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
          exact ⟨a, ha, s.erase a, rfl, by rw [Finset.card_erase_of_mem ha]; omega⟩
        obtain ⟨b, hb, s2, hs2, hcard2⟩ : ∃ b ∈ s1, ∃ s2, s2 = s1.erase b ∧ 1 ≤ s2.card := by
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < s1.card)
          exact ⟨b, hb, s1.erase b, rfl, by rw [Finset.card_erase_of_mem hb]; omega⟩
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < s2.card)
        have hbm : b ∈ s := by rw [hs1] at hb; exact Finset.mem_of_mem_erase hb
        have hcm : c ∈ s := by
          rw [hs2] at hc; have := Finset.mem_of_mem_erase hc; rw [hs1] at this
          exact Finset.mem_of_mem_erase this
        have hab : a ≠ b := by rw [hs1] at hb; exact (Finset.ne_of_mem_erase hb).symm
        have hac : a ≠ c := by
          rw [hs2] at hc; have := Finset.mem_of_mem_erase hc; rw [hs1] at this
          exact (Finset.ne_of_mem_erase this).symm
        have hbc : b ≠ c := by rw [hs2] at hc; exact (Finset.ne_of_mem_erase hc).symm
        have hsub3 : ({a, b, c} : Finset ℕ) ⊆ s := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hle3 : a * b * c ≤ ∏ p ∈ s, p := by
          have h1 : ∏ p ∈ ({a, b, c} : Finset ℕ), p = a * (b * c) := by
            rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
          have h2 : ∏ p ∈ ({a, b, c} : Finset ℕ), p ≤ ∏ p ∈ s, p :=
            Finset.prod_le_prod_of_subset_of_one_le' hsub3 fun p hp _ => (hs_odd p hp).1.one_le
          linarith [mul_assoc a b c]
        have ha3 := (hs_odd a ha).2; have hb3 := (hs_odd b hbm).2; have hc3 := (hs_odd c hcm).2
        have haP := (hs_odd a ha).1; have hbP := (hs_odd b hbm).1; have hcP := (hs_odd c hcm).1
        have h105 := prod_three_odd_primes_ge haP hbP hcP ha3 hb3 hc3 hab hac hbc
        exact h105.trans hle3
      have hsq_eq : ∏ p ∈ n.primeFactors.erase p0, p ^ 2 = (∏ p ∈ n.primeFactors.erase p0, p) ^ 2 := by
        rw [Finset.prod_pow]
      have hle_n : (∏ p ∈ n.primeFactors.erase p0, p ^ 2) ≤ n := Nat.le_of_dvd (by omega) hsq_dvd
      nlinarith
    -- Every q ∈ M.primeFactors is ≥ 5
    have hMcard : M.primeFactors.card ≤ 3 := by
      rw [A003961_primeFactors]; exact Finset.card_image_le.trans hncard
    have hle2 : ∏ q ∈ M.primeFactors, ((q : ℚ) / (q - 1)) ≤ (5 / 4 : ℚ) ^ 3 := by
      calc ∏ q ∈ M.primeFactors, ((q : ℚ) / (q - 1))
          ≤ ∏ _q ∈ M.primeFactors, (5 / 4 : ℚ) := by
            refine Finset.prod_le_prod (fun q hq => by
              have hqp := Nat.prime_of_mem_primeFactors hq
              have hq2Q : (2 : ℚ) ≤ q := by exact_mod_cast hqp.two_le
              exact div_nonneg (by linarith) (by linarith)) (fun q hq => ?_)
            rw [A003961_primeFactors] at hq
            obtain ⟨p, hpm, rfl⟩ := Finset.mem_image.mp hq
            have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
            have hpne2 : p ≠ 2 := fun h => h2n (h ▸ hpm)
            have hp3 : 3 ≤ p := by have := hpp.two_le; omega
            have hq5 : 5 ≤ nextP p := by
              have hlt := nextP_gt hpp
              have hqp := nextP_prime p
              have hne4 : nextP p ≠ 4 := by intro h; rw [h] at hqp; norm_num at hqp
              omega
            have h54 : (5 / 4 : ℚ) = ((5 : ℕ) : ℚ) / ((5 : ℕ) - 1) := by norm_num
            rw [h54]
            exact rat_div_sub_one_anti (by norm_num) hq5
        _ = (5 / 4 : ℚ) ^ M.primeFactors.card := Finset.prod_const _
        _ ≤ (5 / 4 : ℚ) ^ 3 := pow_le_pow_right₀ (by norm_num) hMcard
    linarith [show (5 / 4 : ℚ) ^ 3 < 2 by norm_num]
  -- Step 2: n.primeFactors.card ≤ 3
  have h2_ge2 : 2 ≤ n.factorization 2 := by
    have hne0 : n.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp h2mem
    rcases hp_even 2 h2mem hp0_ne2.symm with ⟨t, ht⟩
    omega
  have hncard3 : n.primeFactors.card ≤ 3 := by
    by_contra hgt; push_neg at hgt
    let oddS := n.primeFactors.erase 2
    have hodd_card : 3 ≤ oddS.card := by rw [Finset.card_erase_of_mem h2mem]; omega
    have hp0_oddS : p0 ∈ oddS := Finset.mem_erase.mpr ⟨hp0_ne2, hp0m⟩
    let evenOddS := oddS.erase p0
    have heven_card : 2 ≤ evenOddS.card := by rw [Finset.card_erase_of_mem hp0_oddS]; omega
    -- Product 2^2 * p0 * ∏_{p ∈ evenOddS} p^2 divides n
    have hdvd_n : 4 * p0 * (∏ p ∈ evenOddS, p ^ 2) ∣ n := by
      conv_rhs => rw [← Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0), Finsupp.prod]
      have h1 : n.primeFactors = insert 2 (insert p0 evenOddS) := by
        ext x
        simp only [evenOddS, oddS, Finset.mem_insert, Finset.mem_erase]
        by_cases hx2 : x = 2
        · subst hx2; simp [h2mem]
        · by_cases hxp0 : x = p0
          · subst hxp0; simp [hp0m]
          · simp [hx2, hxp0]
      have h2ni : 2 ∉ insert p0 evenOddS := by simp [evenOddS, oddS, hp0_ne2.symm]
      have hp0ni : p0 ∉ evenOddS := Finset.notMem_erase p0 oddS
      rw [Nat.support_factorization, h1, Finset.prod_insert h2ni, Finset.prod_insert hp0ni, ← mul_assoc]
      refine Nat.mul_dvd_mul (Nat.mul_dvd_mul ?_ ?_) ?_
      · exact (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_dvd_pow 2 h2_ge2
      · have hp0ge1 : 1 ≤ n.factorization p0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp0m)
        simpa using Nat.pow_dvd_pow p0 hp0ge1
      · refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        have hpm : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
        have hne0 : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hpm
        have hpne : p ≠ p0 := Finset.ne_of_mem_erase hp
        have hge2 : 2 ≤ n.factorization p := by
          rcases hp_even p hpm hpne with ⟨t, ht⟩; omega
        exact Nat.pow_dvd_pow p hge2
    -- Pick a, b distinct in evenOddS; then a, b, p0 are 3 distinct odd primes
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < evenOddS.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (evenOddS.erase a).card)
    have hbm : b ∈ evenOddS := Finset.mem_of_mem_erase hb
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have haP : a.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))
    have hbP : b.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hbm))
    have ha3 : 3 ≤ a := by
      have hne2 : a ≠ 2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
      have := haP.two_le; omega
    have hb3 : 3 ≤ b := by
      have hne2 : b ≠ 2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hbm)
      have := hbP.two_le; omega
    have hp03 : 3 ≤ p0 := by have := hp0p.two_le; omega
    have hap0 : a ≠ p0 := Finset.ne_of_mem_erase ha
    have hbp0 : b ≠ p0 := Finset.ne_of_mem_erase hbm
    have hprod_ab : a ^ 2 * b ^ 2 ≤ ∏ p ∈ evenOddS, p ^ 2 := by
      have hsub : ({a, b} : Finset ℕ) ⊆ evenOddS := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h1 := Finset.prod_le_prod_of_subset_of_one_le' (f := fun p => p ^ 2) hsub
        (fun p hp _ => Nat.one_le_pow 2 p (Nat.prime_of_mem_primeFactors
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).pos)
      rwa [Finset.prod_pair hab] at h1
    have hle_n : 4 * p0 * (a ^ 2 * b ^ 2) ≤ n :=
      (Nat.mul_le_mul_left _ hprod_ab).trans (Nat.le_of_dvd (by omega) hdvd_n)
    -- 4 * p0 * a^2 * b^2 ≥ 4 * 7 * 9 * 25 = 6300 > 5000
    have hge15 : 15 ≤ a * b := prod_two_odd_primes_ge haP hbP ha3 hb3 hab
    have hge105 : 105 ≤ p0 * a * b :=
      prod_three_odd_primes_ge hp0p haP hbP hp03 ha3 hb3 hap0.symm hbp0.symm hab
    have h6300 : 6300 ≤ 4 * p0 * (a ^ 2 * b ^ 2) := by
      have : 4 * (p0 * a * b) * (a * b) = 4 * p0 * (a ^ 2 * b ^ 2) := by ring
      nlinarith
    omega
  -- Step 3: 3 ∈ n.primeFactors
  have h3mem : 3 ∈ n.primeFactors := by
    by_contra h3n
    -- M.primeFactors has 3 = nextP 2, and at most 2 other primes, all ≥ 7 (so if 2, one ≥ 7 and one ≥ 11)
    have h3M : 3 ∈ M.primeFactors := by
      rw [A003961_primeFactors]
      exact Finset.mem_image.mpr ⟨2, h2mem, nextP_two⟩
    have hMcard3 : M.primeFactors.card ≤ 3 := by
      rw [A003961_primeFactors]; exact Finset.card_image_le.trans hncard3
    let rest := M.primeFactors.erase 3
    have hrest_card : rest.card ≤ 2 := by rw [Finset.card_erase_of_mem h3M]; omega
    have hrest_ge7 : ∀ q ∈ rest, 7 ≤ q := by
      intro q hq
      have hqm := Finset.mem_of_mem_erase hq
      have hqne3 : q ≠ 3 := Finset.ne_of_mem_erase hq
      rw [A003961_primeFactors] at hqm
      obtain ⟨p, hpm, rfl⟩ := Finset.mem_image.mp hqm
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hpne2 : p ≠ 2 := fun h => hqne3 (by rw [h, nextP_two])
      have hpne3 : p ≠ 3 := fun h => h3n (h ▸ hpm)
      have hp5 : 5 ≤ p := by
        have := hpp.two_le
        have hne4 : p ≠ 4 := by rintro rfl; norm_num at hpp
        omega
      have hlt := nextP_gt hpp
      have hqp := nextP_prime p
      have hne6 : nextP p ≠ 6 := by intro h; rw [h] at hqp; norm_num at hqp
      omega
    have hrest_bound : ∏ q ∈ rest, ((q : ℚ) / (q - 1)) ≤ (7 / 6 : ℚ) * (11 / 10 : ℚ) := by
      by_cases hrc2 : rest.card = 2
      · obtain ⟨q1, q2, hq12, hreq⟩ := Finset.card_eq_two.mp hrc2
        rw [hreq, Finset.prod_pair hq12]
        have hq1_7 : 7 ≤ q1 := hrest_ge7 q1 (by rw [hreq]; simp)
        have hq2_7 : 7 ≤ q2 := hrest_ge7 q2 (by rw [hreq]; simp)
        have hq1m : q1 ∈ rest := by rw [hreq]; simp
        have hq2m : q2 ∈ rest := by rw [hreq]; simp
        have hq1p : q1.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq1m)
        have hq2p : q2.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq2m)
        have hmax11 : 11 ≤ q1 ∨ 11 ≤ q2 := by
          by_contra hlt; push_neg at hlt
          rcases hlt with ⟨hq1lt, hq2lt⟩
          interval_cases q1 <;> interval_cases q2 <;>
            first | omega | (norm_num at hq1p; done) | (norm_num at hq2p; done)
        have h76 : (7 / 6 : ℚ) = ((7 : ℕ) : ℚ) / ((7 : ℕ) - 1) := by norm_num
        have h1110 : (11 / 10 : ℚ) = ((11 : ℕ) : ℚ) / ((11 : ℕ) - 1) := by norm_num
        rcases hmax11 with h11 | h11
        · have h1 := rat_div_sub_one_anti (by norm_num) h11
          have h2 := rat_div_sub_one_anti (by norm_num) hq2_7
          rw [← h1110] at h1; rw [← h76] at h2
          have hpos2 : (0 : ℚ) ≤ (q2 : ℚ) / (q2 - 1) := by
            have hq2Q : (7 : ℚ) ≤ q2 := by exact_mod_cast hq2_7
            exact div_nonneg (by linarith) (by linarith)
          nlinarith
        · have h1 := rat_div_sub_one_anti (by norm_num) hq1_7
          have h2 := rat_div_sub_one_anti (by norm_num) h11
          rw [← h76] at h1; rw [← h1110] at h2
          have hpos1 : (0 : ℚ) ≤ (q1 : ℚ) / (q1 - 1) := by
            have hq1Q : (7 : ℚ) ≤ q1 := by exact_mod_cast hq1_7
            exact div_nonneg (by linarith) (by linarith)
          nlinarith
      · have hrc1 : rest.card ≤ 1 := by omega
        calc ∏ q ∈ rest, ((q : ℚ) / (q - 1))
            ≤ ∏ _q ∈ rest, (7 / 6 : ℚ) := by
              refine Finset.prod_le_prod (fun q hq => by
                have hq7 : (7 : ℚ) ≤ q := by exact_mod_cast hrest_ge7 q hq
                exact div_nonneg (by linarith) (by linarith)) (fun q hq => ?_)
              have h76 : (7 / 6 : ℚ) = ((7 : ℕ) : ℚ) / ((7 : ℕ) - 1) := by norm_num
              rw [h76]; exact rat_div_sub_one_anti (by norm_num) (hrest_ge7 q hq)
          _ = (7 / 6 : ℚ) ^ rest.card := Finset.prod_const _
          _ ≤ (7 / 6 : ℚ) ^ 1 := pow_le_pow_right₀ (by norm_num) hrc1
          _ ≤ (7 / 6 : ℚ) * (11 / 10 : ℚ) := by norm_num
    rw [← Finset.mul_prod_erase M.primeFactors _ h3M] at hprod_gt2
    have h3val : ((3 : ℕ) : ℚ) / ((3 : ℕ) - 1) = 3 / 2 := by norm_num
    rw [h3val] at hprod_gt2
    linarith [hrest_bound, show (3 / 2 : ℚ) * ((7 / 6 : ℚ) * (11 / 10 : ℚ)) < 2 by norm_num]
  -- Step 4: n has a 3rd prime p ∈ {5, 7, 11}
  have hcard_eq3 : n.primeFactors.card = 3 := by
    have hsub23 : ({2, 3} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hge2 : 2 ≤ n.primeFactors.card :=
      (show ({2, 3} : Finset ℕ).card = 2 by decide) ▸ Finset.card_le_card hsub23
    by_contra hne3
    have hcard2 : n.primeFactors.card = 2 := by omega
    have hne : n.primeFactors = {2, 3} :=
      (Finset.eq_of_subset_of_card_le hsub23 (by rw [hcard2]; decide)).symm
    have hMeq : M.primeFactors = {3, 5} := by
      rw [A003961_primeFactors, hne]
      simp [nextP_two, nextP_three]
    rw [hMeq, Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)] at hprod_gt2
    norm_num at hprod_gt2
  have hex_p : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 := by
    have hcard_er : (n.primeFactors.erase 2 |>.erase 3).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, h3mem⟩),
        Finset.card_erase_of_mem h2mem, hcard_eq3]
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < ((n.primeFactors.erase 2).erase 3).card)
    exact ⟨p, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp),
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp), Finset.ne_of_mem_erase hp⟩
  obtain ⟨p, hpm, hp2, hp3⟩ := hex_p
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hne_set : n.primeFactors = {2, 3, p} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hcard_eq3, Finset.card_insert_of_notMem (by simp [hp2.symm]),
        Finset.card_pair hp3.symm]
  have hMeq : M.primeFactors = {3, 5, nextP p} := by
    rw [A003961_primeFactors, hne_set]
    simp [nextP_two, nextP_three]
  have hq_ne3 : nextP p ≠ 3 := fun h => hp2 (nextP_inj_on_prime hpp Nat.prime_two (h.trans nextP_two.symm))
  have hq_ne5 : nextP p ≠ 5 := fun h => hp3 (nextP_inj_on_prime hpp Nat.prime_three (h.trans nextP_three.symm))
  have hp_lt13 : p < 13 := by
    by_contra hge; push_neg at hge
    have hq17 : 17 ≤ nextP p := by
      have hlt := nextP_gt hpp
      have hqp := nextP_prime p
      by_contra hlt17; push_neg at hlt17
      interval_cases h : nextP p <;> first | omega | norm_num at hqp
    rw [hMeq, Finset.prod_insert (by simp [hq_ne3.symm]), Finset.prod_pair hq_ne5.symm] at hprod_gt2
    have h17 : ((nextP p : ℚ) / (nextP p - 1)) ≤ 17 / 16 := by
      have h1716 : (17 / 16 : ℚ) = ((17 : ℕ) : ℚ) / ((17 : ℕ) - 1) := by norm_num
      rw [h1716]; exact rat_div_sub_one_anti (by norm_num) hq17
    have h35 : ((3 : ℕ) : ℚ) / ((3 : ℕ) - 1) * (((5 : ℕ) : ℚ) / ((5 : ℕ) - 1)) = 15 / 8 := by norm_num
    nlinarith
  have hp_in : p = 5 ∨ p = 7 ∨ p = 11 := by
    have := hpp.two_le
    interval_cases p <;> first | omega | (norm_num at hpp)
  -- Express n = 2^a * 3^b * p^c and M = 3^a * 5^b * (nextP p)^c
  set a := n.factorization 2
  set b := n.factorization 3
  set c := n.factorization p
  have ha_ge : 2 ≤ a := h2_ge2
  have hb_ge : 1 ≤ b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h3mem)
  have hc_ge : 1 ≤ c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpm)
  have hn_eq : n = 2 ^ a * 3 ^ b * p ^ c := by
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0), Finsupp.prod]
    rw [Nat.support_factorization, hne_set, Finset.prod_insert (by simp [hp2.symm]),
      Finset.prod_pair hp3.symm, mul_assoc]
  have hM_eq : M = 3 ^ a * 5 ^ b * (nextP p) ^ c := by
    show A003961 n = _
    rw [hn_eq, A003961_mul (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ hpp.ne_zero),
      A003961_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
      A003961_prime_pow Nat.prime_two, A003961_prime_pow Nat.prime_three,
      A003961_prime_pow hpp, nextP_two, nextP_three]
  have heven_a : Even a := hp_even 2 h2mem hp0_ne2.symm
  have hp0_3p : p0 = 3 ∨ p0 = p := by
    rw [hne_set] at hp0m
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp0m
    rcases hp0m with rfl | rfl | rfl
    · exact absurd rfl hp0_ne2
    · left; rfl
    · right; rfl
  have hq_val : nextP p ∈ ({7, 11, 13} : Finset ℕ) ∧
      (if nextP p = 7 then 5 else if nextP p = 11 then 7 else 11) = p := by
    rcases hp_in with rfl | rfl | rfl
    · rw [nextP_five]; simp
    · rw [nextP_seven]; simp
    · rw [nextP_eleven]; simp
  have hbc : (Odd b ∧ Even c) ∨ (Even b ∧ Odd c ∧ nextP p = 13) := by
    rcases hp0_3p with rfl | rfl
    · left; exact ⟨hp0_odd, hp_even p hpm hp3⟩
    · right
      refine ⟨hp_even 3 h3mem hp3.symm, hp0_odd, ?_⟩
      rcases hp_in with rfl | rfl | rfl
      · rw [nextP_five] at hq0mod; omega
      · rw [nextP_seven] at hq0mod; omega
      · exact nextP_eleven
  have hbound : 2 ^ a * 3 ^ b * (if nextP p = 7 then 5 else if nextP p = 11 then 7 else 11) ^ c ≤ 5000 := by
    rw [hq_val.2, ← hn_eq]; exact hn5000
  rw [hM_eq] at hperf
  exact not_sigma_eq_two_mul_three_primes ha_ge hb_ge hc_ge hq_val.1 hbound heven_a hbc hperf
