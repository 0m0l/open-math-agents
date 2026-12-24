import OMAReductions.R_OeisA76495_conjecture_R1_H1_R1

/-!
# No odd nonsquare with eight distinct primes has divisor-sum remainder five

By the parity and large-divisor lemmas of the first reduction, the
quotient is odd and at least 3. Compare the abundancy with the Euler
product on the smallest available odd primes. In the eight-prime case
the support must be 3,5,7,11,13,17,19 and one of 23,29,31,37. The quotient
must equal 3. The product is strictly between 3 and 3.00001.

Any common divisor of n and a geometric sum from its factorization must
divide 5. This excludes small prime exponents, after which exact upper
and lower products contradict the narrow interval on all four supports.
Theorem eight does not assume the local conditions of the parent step.

The remaining cases concern a quotient of three with or without 3 in
the support, and odd quotients at least five. The last require at least
54 distinct primes. These nonexistence assertions remain open.
-/

namespace OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1

open ArithmeticFunction Finset SigmaFive

theorem ratio {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (((p:ℚ) - ((p:ℚ)^n.factorization p)⁻¹) / (p-1))) =
      (sigma 1 n:ℚ) / n := by
  have h := SigmaFive.Four.ratio_prod_of_factorization hn
  rw [← show _ = (sigma 1 n : ℚ) / n from
    (show _ = (sigma 1 (n^1) : ℚ) / (n:ℚ)^1 from h).trans (by simp)]
  apply prod_congr rfl
  intro p hp
  exact (SigmaFive.Four.ratio_eq (Nat.prime_of_mem_primeFactors hp) _).symm

theorem lower_factor {p e u : ℕ} (hp : 2 ≤ p) (h : u ≤ e) :
    ((p:ℚ) - ((p:ℚ)^u)⁻¹) / (p-1) ≤ ((p:ℚ) - ((p:ℚ)^e)⁻¹) / (p-1) := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact sub_le_sub_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp'.le h)) _

theorem upper_factor {p e : ℕ} (hp : 2 ≤ p) :
    ((p:ℚ) - ((p:ℚ)^e)⁻¹) / (p-1) ≤ (p:ℚ) / (p-1) := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact sub_le_self _ (by positivity)

theorem ge_one {p e : ℕ} (hp : 2 ≤ p) :
    1 ≤ ((p:ℚ) - ((p:ℚ)^e)⁻¹) / (p-1) := by
  apply le_trans _ (lower_factor hp (Nat.zero_le e))
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  simp [sub_ne_zero.mpr hp'.ne']

theorem compare {s t : Finset ℕ} {L : ℕ}
    (hL : 2 ≤ L) (hs : s.card ≤ t.card)
    (low : ∀ p ∈ s, 2 ≤ p) (high : ∀ p ∈ t, 2 ≤ p ∧ p ≤ L)
    (outside : ∀ p ∈ s, p ∉ t → L ≤ p) :
    (∏ p ∈ s, (p:ℚ)/(p-1)) ≤ ∏ p ∈ t, (p:ℚ)/(p-1) := by
  let f := fun p : ℕ => (p:ℚ)/(p-1)
  have anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : f b ≤ f a := by
    have h1 : (1:ℚ) < a := by exact_mod_cast ha
    have h2 : (a:ℚ) ≤ b := by exact_mod_cast hab
    dsimp [f]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have pos {a : ℕ} (ha : 2 ≤ a) : 1 ≤ f a := by
    have h1 : (1:ℚ) < a := by exact_mod_cast ha
    rw [show f a = (a:ℚ)/(a-1) from rfl, le_div_iff₀ (by linarith)]
    linarith
  have hd : (s \ t).card ≤ (t \ s).card := by
    rw [card_sdiff, card_sdiff, inter_comm t s]
    omega
  change s.prod f ≤ t.prod f
  rw [← prod_inter_mul_prod_sdiff s t, ← prod_inter_mul_prod_sdiff t s, inter_comm t s]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p hp =>
    zero_le_one.trans (pos (low p (mem_inter.mp hp).1)))
  calc
    _ ≤ ∏ _ ∈ s \ t, f L :=
      prod_le_prod (fun p hp => zero_le_one.trans (pos (low p (mem_sdiff.mp hp).1)))
        (fun p hp => anti hL (outside p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2))
    _ ≤ ∏ _ ∈ t \ s, f L := by rw [prod_const,prod_const]; exact pow_le_pow_right₀ (pos hL) hd
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one.trans (pos hL))
      (fun p hp => (high p (mem_sdiff.mp hp).1).elim fun h₁ h₂ => anti h₁ h₂)

theorem euler_upper {n : ℕ} (hn : n ≠ 0) :
    (sigma 1 n:ℚ)/n ≤ ∏ p ∈ n.primeFactors, (p:ℚ)/(p-1) := by
  rw [←ratio hn]
  exact prod_le_prod (fun _ hp => zero_le_one.trans (ge_one (Nat.prime_of_mem_primeFactors hp).two_le))
    (fun _ hp => upper_factor (Nat.prime_of_mem_primeFactors hp).two_le)

theorem omitted {n L q : ℕ} {t : Finset ℕ}
    (hn : Odd n) (hi : 3 < (sigma 1 n:ℚ)/n) (hs : n.primeFactors.card ≤ t.card)
    (hL : 2 ≤ L) (ht : ∀ p ∈ t, 2 ≤ p ∧ p ≤ L)
    (hall : ∀ p : Fin L, 3 ≤ p.val → p.val.Prime → p.val ≠ q → p.val ∈ t)
    (hh : (∏ p ∈ t, (p:ℚ)/(p-1)) ≤ 3) : q ∈ n.primeFactors := by
  by_contra hq
  have low : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have ht0 := (Nat.prime_of_mem_primeFactors hp).two_le
    by_contra! he
    exact hn.not_two_dvd_nat (by rw [show 2=p by omega]; exact Nat.dvd_of_mem_primeFactors hp)
  have h0 : n ≠ 0 := by obtain ⟨x,hx⟩ := hn; omega
  apply (not_le_of_gt hi)
  refine (euler_upper h0).trans ((compare hL hs (fun p hp => by have := low p hp; omega) ht ?_).trans hh)
  intro p hp h
  by_contra! hlt
  exact h (hall ⟨p,hlt⟩ (low p hp) (Nat.prime_of_mem_primeFactors hp)
    (by change p ≠ q; intro he; exact hq (he ▸ hp)))

set_option maxHeartbeats 1000000 in
theorem need_3 {n : ℕ} (hn : Odd n) (hi : 3 < (sigma 1 n:ℚ)/n)
    (hs : n.primeFactors.card ≤ 32) : 3 ∈ n.primeFactors := by
  refine omitted (L := 139) (t := {5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139}) hn hi ?_ (by decide) ?_ ?_ ?_
  · exact hs.trans (by decide)
  · simp
  · decide +kernel
  · norm_num [prod_insert]

set_option maxHeartbeats 1000000 in
theorem need_5 {n : ℕ} (hn : Odd n) (hi : 3 < (sigma 1 n:ℚ)/n)
    (hs : n.primeFactors.card ≤ 15) : 5 ∈ n.primeFactors := by
  refine omitted (L := 59) (t := {3,7,11,13,17,19,23,29,31,37,41,43,47,53,59}) hn hi ?_ (by decide) ?_ ?_ ?_
  · exact hs.trans (by decide)
  · simp
  · decide +kernel
  · norm_num [prod_insert]

set_option maxHeartbeats 1000000 in
theorem need_7 {n : ℕ} (hn : Odd n) (hi : 3 < (sigma 1 n:ℚ)/n)
    (hs : n.primeFactors.card ≤ 11) : 7 ∈ n.primeFactors := by
  refine omitted (L := 41) (t := {3,5,11,13,17,19,23,29,31,37,41}) hn hi ?_ (by decide) ?_ ?_ ?_
  · exact hs.trans (by decide)
  · simp
  · decide +kernel
  · norm_num [prod_insert]

set_option maxHeartbeats 1000000 in
theorem need_11 {n : ℕ} (hn : Odd n) (hi : 3 < (sigma 1 n:ℚ)/n)
    (hs : n.primeFactors.card ≤ 9) : 11 ∈ n.primeFactors := by
  refine omitted (L := 31) (t := {3,5,7,13,17,19,23,29,31}) hn hi ?_ (by decide) ?_ ?_ ?_
  · exact hs.trans (by decide)
  · simp
  · decide +kernel
  · norm_num [prod_insert]

set_option maxHeartbeats 1000000 in
theorem need_13 {n : ℕ} (hn : Odd n) (hi : 3 < (sigma 1 n:ℚ)/n)
    (hs : n.primeFactors.card ≤ 8) : 13 ∈ n.primeFactors := by
  refine omitted (L := 29) (t := {3,5,7,11,17,19,23,29}) hn hi ?_ (by decide) ?_ ?_ ?_
  · exact hs.trans (by decide)
  · simp
  · decide +kernel
  · norm_num [prod_insert]

set_option maxHeartbeats 1000000 in
theorem need_17 {n : ℕ} (hn : Odd n) (hi : 3 < (sigma 1 n:ℚ)/n)
    (hs : n.primeFactors.card ≤ 8) : 17 ∈ n.primeFactors := by
  refine omitted (L := 29) (t := {3,5,7,11,13,19,23,29}) hn hi ?_ (by decide) ?_ ?_ ?_
  · exact hs.trans (by decide)
  · simp
  · decide +kernel
  · norm_num [prod_insert]

set_option maxHeartbeats 1000000 in
theorem need_19 {n : ℕ} (hn : Odd n) (hi : 3 < (sigma 1 n:ℚ)/n)
    (hs : n.primeFactors.card ≤ 8) : 19 ∈ n.primeFactors := by
  refine omitted (L := 29) (t := {3,5,7,11,13,17,23,29}) hn hi ?_ (by decide) ?_ ?_ ?_
  · exact hs.trans (by decide)
  · simp
  · decide +kernel
  · norm_num [prod_insert]

theorem support {n : ℕ} (hn : Odd n) (hi : 3 < (sigma 1 n:ℚ)/n)
    (hs : n.primeFactors.card = 8) :
    ∃ q : ℕ, (q=23 ∨ q=29 ∨ q=31 ∨ q=37) ∧
      n.primeFactors = {3,5,7,11,13,17,19,q} := by
  let s : Finset ℕ := {3,5,7,11,13,17,19}
  have hsub : s ⊆ n.primeFactors := by
    simp only [s, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    simp [need_3 hn hi (by omega),need_5 hn hi (by omega),need_7 hn hi (by omega),
      need_11 hn hi (by omega),need_13 hn hi (by omega),need_17 hn hi (by omega),need_19 hn hi (by omega)]
  have hc : s.card = 7 := by decide
  obtain ⟨q,hq⟩ := card_eq_one.mp (show (n.primeFactors \ s).card = 1 by
    rw [card_sdiff_of_subset hsub]; omega)
  have hq' : q ∈ n.primeFactors \ s := by simp [hq]
  have hq1 := (mem_sdiff.mp hq').1
  have hq2 := (mem_sdiff.mp hq').2
  have hq3 := Nat.prime_of_mem_primeFactors hq1
  have hq4 : 3 ≤ q := by
    have := hq3.two_le
    by_contra! h
    exact hn.not_two_dvd_nat (by rw [show 2=q by omega]; exact Nat.dvd_of_mem_primeFactors hq1)
  have H := sdiff_union_of_subset hsub
  rw [hq] at H
  have he : n.primeFactors = {3,5,7,11,13,17,19,q} := by
    rw [←H]
    ext x
    simp [s]
    tauto
  refine ⟨q,?_,he⟩
  by_cases h : q < 41
  · have hh : ∀ j : Fin 41, 3 ≤ j.val → j.val.Prime → j.val ∉ s →
        j.val=23 ∨ j.val=29 ∨ j.val=31 ∨ j.val=37 := by decide +kernel
    exact hh ⟨q,h⟩ hq4 hq3 hq2
  have h0 : n ≠ 0 := by obtain ⟨x,hx⟩ := hn; omega
  exfalso
  apply (not_le_of_gt hi)
  refine (euler_upper h0).trans ((compare (L:=41) (t:={3,5,7,11,13,17,19,41}) (by decide)
    (hs.le.trans (by decide)) (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    (by simp) ?_).trans (by norm_num [prod_insert]))
  intro p hp hp'
  rw [he] at hp
  simp at hp hp'
  omega

theorem obstruction {n p d e : ℕ} (hn : n ≠ 0) (hmod : sigma 1 n % n = 5)
    (hp : p ∈ n.primeFactors) (hd : d ∈ n.primeFactors)
    (h5 : ¬ d ∣ 5) (hs : d ∣ ∑ i ∈ range (e+1), p^i) :
    n.factorization p ≠ e := by
  intro he
  have hh : d ∣ sigma 1 n := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp only [Nat.mul_one]
    exact dvd_trans (by rw [←he] at hs; exact hs) (dvd_prod_of_mem _ hp)
  have hdiv := Nat.dvd_of_mem_primeFactors hd
  apply h5
  rw [←hmod, Nat.mod_eq_sub_mul_div]
  exact Nat.dvd_sub hh (dvd_mul_of_dvd_left hdiv _)

theorem quot_bound {n : ℕ} (hn : Odd n) (hns : ¬ IsSquare n)
    (hc : 8 ≤ n.primeFactors.card) (hmod : sigma 1 n % n = 5) :
    3 < (sigma 1 n:ℚ)/n := by
  have hn0 : n ≠ 0 := by obtain ⟨x,hx⟩ := hn; omega
  have ho := odd_quotient_of_even_sigma hn hmod (even_sigma_of_odd_nonsquare hn0 hn hns)
  have hb := large_sigma_of_four_odd_factors hn (by omega)
  have h := Nat.mod_add_div (sigma 1 n) n
  rw [hmod] at h
  obtain ⟨k,hk⟩ := ho
  have hv : 3 ≤ sigma 1 n/n := by
    by_contra! ht
    have := Nat.mul_le_mul_left n (show sigma 1 n/n ≤ 1 by omega)
    omega
  have hl := Nat.mul_le_mul_left n hv
  rw [lt_div_iff₀ (by positivity)]
  exact_mod_cast (show 3*n < sigma 1 n by omega)

theorem narrow {n q : ℕ} (hn : n ≠ 0) (hmod : sigma 1 n % n = 5)
    (hq : q=23 ∨ q=29 ∨ q=31 ∨ q=37)
    (he : n.primeFactors = {3,5,7,11,13,17,19,q}) :
    (sigma 1 n:ℚ)/n < 300001/100000 := by
  have hd := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  have hu := euler_upper hn
  rw [he] at hd hu
  have hb : 1000000 ≤ (∏ p ∈ ({3,5,7,11,13,17,19,q} : Finset ℕ), p) ∧
      (∏ p ∈ ({3,5,7,11,13,17,19,q} : Finset ℕ), (p:ℚ)/(p-1)) < 4 := by
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num [prod_insert]
  have h1 := hb.1.trans hd
  have h2 := hu.trans_lt hb.2
  rw [div_lt_iff₀ (by positivity)] at h2 ⊢
  have h3 : sigma 1 n < 4*n := by exact_mod_cast h2
  have h := Nat.mod_add_div (sigma 1 n) n
  rw [hmod] at h
  have h4 : sigma 1 n / n ≤ 3 := by
    by_contra! h5
    have := Nat.mul_le_mul_left n (show 4 ≤ sigma 1 n/n by omega)
    omega
  have hle : sigma 1 n ≤ 3*n+5 := by
    have := Nat.mul_le_mul_left n h4
    omega
  have hu' : (sigma 1 n:ℚ) ≤ 3*n+5 := by exact_mod_cast hle
  have hv : (1000000:ℚ) ≤ n := by exact_mod_cast h1
  linarith

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2600000 in
theorem need_54 {n : ℕ} (hn : Odd n) (hi : 5 < (sigma 1 n:ℚ)/n) :
    54 ≤ n.primeFactors.card := by
  let s : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251}
  have hc : s.card = 53 := by decide
  have hq : ∀ p ∈ s, 2 ≤ p ∧ p ≤ 251 := by
    simp only [s,Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    repeat' apply And.intro
    all_goals decide
  have hall : ∀ p : Fin 251, 3 ≤ p.val → p.val.Prime → p.val ∈ s := by decide +kernel
  have hh : (∏ p ∈ s, (p:ℚ)/(p-1)) ≤ 5 := by norm_num (config := {maxSteps := 130000}) [s,prod_insert]
  have h0 : n ≠ 0 := by obtain ⟨x,hx⟩ := hn; omega
  by_contra! hs
  apply (not_le_of_gt hi)
  refine (euler_upper h0).trans ((compare (by decide : 2 ≤ 251)
    (show n.primeFactors.card ≤ s.card by omega) (fun _ hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le) hq ?_).trans hh)
  intro p hp h
  by_contra! hlt
  refine h (hall ⟨p,hlt⟩ ?_ (Nat.prime_of_mem_primeFactors hp))
  change 3 ≤ p
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra! he
  exact hn.not_two_dvd_nat (by rw [show 2=p by omega]; exact Nat.dvd_of_mem_primeFactors hp)

theorem ceiling_eight (q : ℕ) (hq : 2 ≤ q) (E : ℕ → ℕ) (R : ℕ → ℚ)
    (he : ∀ p, R p = (((p:ℚ) - ((p:ℚ)^(E p))⁻¹) / (p-1)))
    (h : 3 < R 3 * (R 5 * (R 7 * (R 11 * (R 13 * (R 17 * (R 19 * (R q))))))))
    (a b c d e f g h' : ℕ)
    (hu : (a=0 ∨ E 3 ≤ a) ∧ (b=0 ∨ E 5 ≤ b) ∧ (c=0 ∨ E 7 ≤ c) ∧ (d=0 ∨ E 11 ≤ d) ∧ (e=0 ∨ E 13 ≤ e) ∧ (f=0 ∨ E 17 ≤ f) ∧ (g=0 ∨ E 19 ≤ g) ∧ (h'=0 ∨ E q ≤ h')) :
    3 < (if a=0 then (3:ℚ)/(3-1) else (((3:ℚ) - ((3:ℚ)^a)⁻¹) / (3-1))) *
      ((if b=0 then (5:ℚ)/(5-1) else (((5:ℚ) - ((5:ℚ)^b)⁻¹) / (5-1))) *
      ((if c=0 then (7:ℚ)/(7-1) else (((7:ℚ) - ((7:ℚ)^c)⁻¹) / (7-1))) *
      ((if d=0 then (11:ℚ)/(11-1) else (((11:ℚ) - ((11:ℚ)^d)⁻¹) / (11-1))) *
      ((if e=0 then (13:ℚ)/(13-1) else (((13:ℚ) - ((13:ℚ)^e)⁻¹) / (13-1))) *
      ((if f=0 then (17:ℚ)/(17-1) else (((17:ℚ) - ((17:ℚ)^f)⁻¹) / (17-1))) *
      ((if g=0 then (19:ℚ)/(19-1) else (((19:ℚ) - ((19:ℚ)^g)⁻¹) / (19-1))) *
      ((if h'=0 then (q:ℚ)/(q-1) else (((q:ℚ) - ((q:ℚ)^h')⁻¹) / (q-1)))))))))) := by
  have pos (p : ℕ) (hp : 2 ≤ p) : 0 ≤ R p := by
    rw [he]; exact zero_le_one.trans (ge_one hp)
  have cap (p u : ℕ) (hp : 2 ≤ p) (h : u=0 ∨ E p ≤ u) : R p ≤ (if u=0 then (p:ℚ)/(p-1) else (((p:ℚ) - ((p:ℚ)^u)⁻¹) / (p-1))) := by
    rw [he]; split_ifs with h'
    · exact upper_factor hp
    · exact lower_factor hp (h.resolve_left h')
  obtain ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩ := hu
  have h0 := cap 3 a (by decide) u0
  have h1 := cap 5 b (by decide) u1
  have h2 := cap 7 c (by decide) u2
  have h3 := cap 11 d (by decide) u3
  have h4 := cap 13 e (by decide) u4
  have h5 := cap 17 f (by decide) u5
  have h6 := cap 19 g (by decide) u6
  have h7 := cap q h' hq u7
  have v0 := pos 3 (by decide)
  have w0 := v0.trans h0
  have v1 := pos 5 (by decide)
  have w1 := v1.trans h1
  have v2 := pos 7 (by decide)
  have w2 := v2.trans h2
  have v3 := pos 11 (by decide)
  have w3 := v3.trans h3
  have v4 := pos 13 (by decide)
  have w4 := v4.trans h4
  have v5 := pos 17 (by decide)
  have w5 := v5.trans h5
  have v6 := pos 19 (by decide)
  have w6 := v6.trans h6
  have v7 := pos q hq
  have w7 := v7.trans h7
  apply lt_of_lt_of_le h
  push_cast at h0 h1 h2 h3 h4 h5 h6
  gcongr

theorem floor_eight (q : ℕ) (hq : 2 ≤ q) (E : ℕ → ℕ) (R : ℕ → ℚ)
    (he : ∀ p, R p = (((p:ℚ) - ((p:ℚ)^(E p))⁻¹) / (p-1)))
    (h : R 3 * (R 5 * (R 7 * (R 11 * (R 13 * (R 17 * (R 19 * (R q))))))) < 300001/100000)
    (a b c d e f g h' : ℕ)
    (hu : a ≤ E 3 ∧ b ≤ E 5 ∧ c ≤ E 7 ∧ d ≤ E 11 ∧ e ≤ E 13 ∧ f ≤ E 17 ∧ g ≤ E 19 ∧ h' ≤ E q) :
    (((3:ℚ) - ((3:ℚ)^a)⁻¹) / (3-1)) *
      ((((5:ℚ) - ((5:ℚ)^b)⁻¹) / (5-1)) *
      ((((7:ℚ) - ((7:ℚ)^c)⁻¹) / (7-1)) *
      ((((11:ℚ) - ((11:ℚ)^d)⁻¹) / (11-1)) *
      ((((13:ℚ) - ((13:ℚ)^e)⁻¹) / (13-1)) *
      ((((17:ℚ) - ((17:ℚ)^f)⁻¹) / (17-1)) *
      ((((19:ℚ) - ((19:ℚ)^g)⁻¹) / (19-1)) *
      ((((q:ℚ) - ((q:ℚ)^h')⁻¹) / (q-1))))))))) < 300001/100000 := by
  have pos (p : ℕ) (hp : 2 ≤ p) : 0 ≤ R p := by
    rw [he]; exact zero_le_one.trans (ge_one hp)
  have floor (p u : ℕ) (hp : 2 ≤ p) (h : u ≤ E p) : (((p:ℚ) - ((p:ℚ)^u)⁻¹) / (p-1)) ≤ R p := by
    rw [he]; exact lower_factor hp h
  obtain ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩ := hu
  have h0 := floor 3 a (by decide) u0
  have h1 := floor 5 b (by decide) u1
  have h2 := floor 7 c (by decide) u2
  have h3 := floor 11 d (by decide) u3
  have h4 := floor 13 e (by decide) u4
  have h5 := floor 17 f (by decide) u5
  have h6 := floor 19 g (by decide) u6
  have h7 := floor q h' hq u7
  have v0 := pos 3 (by decide)
  have w0 := zero_le_one.trans (ge_one (e:=a) (p:=3) (by decide))
  have v1 := pos 5 (by decide)
  have w1 := zero_le_one.trans (ge_one (e:=b) (p:=5) (by decide))
  have v2 := pos 7 (by decide)
  have w2 := zero_le_one.trans (ge_one (e:=c) (p:=7) (by decide))
  have v3 := pos 11 (by decide)
  have w3 := zero_le_one.trans (ge_one (e:=d) (p:=11) (by decide))
  have v4 := pos 13 (by decide)
  have w4 := zero_le_one.trans (ge_one (e:=e) (p:=13) (by decide))
  have v5 := pos 17 (by decide)
  have w5 := zero_le_one.trans (ge_one (e:=f) (p:=17) (by decide))
  have v6 := pos 19 (by decide)
  have w6 := zero_le_one.trans (ge_one (e:=g) (p:=19) (by decide))
  have v7 := pos q hq
  have w7 := zero_le_one.trans (ge_one (e:=h') (p:=q) hq)
  apply lt_of_le_of_lt _ h
  push_cast at h0 h1 h2 h3 h4 h5 h6
  gcongr


/- The eight-prime case reduces to an interval narrower than one part
in 100000. Small exponents either violate the product bounds or
introduce a common prime divisor other than five. -/
set_option maxHeartbeats 1400000 in
theorem eight {n : ℕ} (hn : Odd n) (hns : ¬ IsSquare n)
    (hcard : n.primeFactors.card = 8) (hmod : sigma 1 n % n = 5) : False := by
  have hn0 : n ≠ 0 := by obtain ⟨x,hx⟩ := hn; omega
  have hi := quot_bound hn hns hcard.ge hmod
  obtain ⟨q,hq,he⟩ := support hn hi hcard
  have hu := narrow hn0 hmod hq he
  let E := fun p => n.factorization p
  let R := fun p : ℕ => ((p:ℚ)-((p:ℚ)^E p)⁻¹)/(p-1)
  have hR : ∀ p, R p = ((p:ℚ)-((p:ℚ)^E p)⁻¹)/(p-1) := fun p => rfl
  have hq' : 2 ≤ q := by omega
  have hv : (sigma 1 n:ℚ)/n =
      R 3 * (R 5 * (R 7 * (R 11 * (R 13 * (R 17 * (R 19 * R q)))))) := by
    rw [←ratio hn0]
    change (∏ p ∈ n.primeFactors, R p) = _
    rw [he]
    rcases hq with rfl|rfl|rfl|rfl <;> simp [prod_insert]
  rw [hv] at hi hu
  have ceil := ceiling_eight q hq' E R hR hi
  have floor := floor_eight q hq' E R hR hu
  have pos (p : ℕ) (hp : p ∈ n.primeFactors) : 1 ≤ E p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  have obs {p d e : ℕ} (hp : p ∈ n.primeFactors) (hd : d ∈ n.primeFactors)
      (h5 : ¬ d ∣ 5) (hs : d ∣ ∑ i ∈ range (e+1), p^i) : E p ≠ e :=
    obstruction hn0 hmod hp hd h5 hs
  have x3 : 3 ∈ n.primeFactors := by rw [he]; simp
  have a3 := pos 3 x3
  have x5 : 5 ∈ n.primeFactors := by rw [he]; simp
  have a5 := pos 5 x5
  have x7 : 7 ∈ n.primeFactors := by rw [he]; simp
  have a7 := pos 7 x7
  have x11 : 11 ∈ n.primeFactors := by rw [he]; simp
  have a11 := pos 11 x11
  have x13 : 13 ∈ n.primeFactors := by rw [he]; simp
  have a13 := pos 13 x13
  have x17 : 17 ∈ n.primeFactors := by rw [he]; simp
  have a17 := pos 17 x17
  have x19 : 19 ∈ n.primeFactors := by rw [he]; simp
  have a19 := pos 19 x19
  have xq : q ∈ n.primeFactors := by rw [he]; simp
  have aq := pos q xq
  have b3_2 := obs (e:=2) x3 x13 (by decide) (by decide)
  have b3_4 := obs (e:=4) x3 x11 (by decide) (by decide)
  have b3_5 := obs (e:=5) x3 x7 (by decide) (by decide)
  have b5_1 := obs (e:=1) x5 x3 (by decide) (by decide)
  have b5_3 := obs (e:=3) x5 x3 (by decide) (by decide)
  have b7_2 := obs (e:=2) x7 x3 (by decide) (by decide)
  have b11_1 := obs (e:=1) x11 x3 (by decide) (by decide)
  have b11_2 := obs (e:=2) x11 x7 (by decide) (by decide)
  have b13_1 := obs (e:=1) x13 x7 (by decide) (by decide)
  have b13_2 := obs (e:=2) x13 x3 (by decide) (by decide)
  have b17_1 := obs (e:=1) x17 x3 (by decide) (by decide)
  have b19_2 := obs (e:=2) x19 x3 (by decide) (by decide)
  rcases hq with rfl|rfl|rfl|rfl
  · have bq := obs (e:=1) xq x3 (by decide) (by decide)
    have t3 : 3 ≤ E 3 := by
      by_contra! h
      have bad := ceil 2 0 0 0 0 0 0 0 (by omega)
      norm_num at bad
    have t7 : 2 ≤ E 7 := by
      by_contra! h
      have bad := ceil 0 0 1 0 0 0 0 0 (by omega)
      norm_num at bad
    have t5 : 4 ≤ E 3 ∨ 3 ≤ E 5 := by
      by_contra! h
      have bad := ceil 3 2 0 0 0 0 0 0 (by omega)
      norm_num at bad
    rcases t5 with t|t
    · have bad := floor 4 2 3 3 3 2 1 2 (by omega)
      norm_num at bad
    · have bad := floor 3 4 3 3 3 2 1 2 (by omega)
      norm_num at bad
  · have bq := obs (e:=1) xq x3 (by decide) (by decide)
    have t3 : 4 ≤ E 3 := by
      by_contra! h
      have bad := ceil 3 0 0 0 0 0 0 0 (by omega)
      norm_num at bad
    have t7 : 2 ≤ E 7 := by
      by_contra! h
      have bad := ceil 0 0 1 0 0 0 0 0 (by omega)
      norm_num at bad
    have t5 : 3 ≤ E 5 ∨ 2 ≤ E 19 := by
      by_contra! h
      have bad := ceil 0 2 0 0 0 0 1 0 (by omega)
      norm_num at bad
    rcases t5 with t|t
    · have bad := floor 6 4 3 3 3 2 1 2 (by omega)
      norm_num at bad
    · have bad := floor 6 2 3 3 3 2 3 2 (by omega)
      norm_num at bad
  · have t3 : 4 ≤ E 3 := by
      by_contra! h
      have bad := ceil 3 0 0 0 0 0 0 0 (by omega)
      norm_num at bad
    have t7 : 2 ≤ E 7 := by
      by_contra! h
      have bad := ceil 0 0 1 0 0 0 0 0 (by omega)
      norm_num at bad
    have t5 : 3 ≤ E 5 := by
      by_contra! h
      have bad := ceil 0 2 0 0 0 0 0 0 (by omega)
      norm_num at bad
    have bad := floor 6 4 3 3 3 2 1 1 (by omega)
    norm_num at bad
  · have bq := obs (e:=1) xq x19 (by decide) (by decide)
    have t3 : 4 ≤ E 3 := by
      by_contra! h
      have bad := ceil 3 0 0 0 0 0 0 0 (by omega)
      norm_num at bad
    have t7 : 2 ≤ E 7 := by
      by_contra! h
      have bad := ceil 0 0 1 0 0 0 0 0 (by omega)
      norm_num at bad
    have t5 : 3 ≤ E 5 := by
      by_contra! h
      have bad := ceil 0 2 0 0 0 0 0 0 (by omega)
      norm_num at bad
    have t19 : 2 ≤ E 19 := by
      by_contra! h
      have bad := ceil 0 0 0 0 0 0 1 0 (by omega)
      norm_num at bad
    have bad := floor 6 4 3 3 3 2 3 2 (by omega)
    norm_num at bad

/-- An odd valuation forces every common divisor of n and p+1 to divide 5. -/
theorem plus {n p : ℕ} (hn : n ≠ 0) (hm : sigma 1 n % n = 5)
    (hp : p ∈ n.primeFactors) (ho : Odd (n.factorization p)) :
    n.gcd (p+1) ∣ 5 := by
  have h : ∀ j : ℕ, p+1 ∣ ∑ i ∈ range (2*j), p^i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,add_assoc, pow_succ,
        show p^(2*j)+p^(2*j)*p=p^(2*j)*(p+1) by ring]
      exact dvd_add ih (dvd_mul_left _ _)
  have hh : p+1 ∣ sigma 1 n := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp only [Nat.mul_one]
    apply dvd_trans _ (dvd_prod_of_mem _ hp)
    obtain ⟨j,hj⟩ := ho
    rw [show n.factorization p+1 = 2*(j+1) by omega]
    exact h _
  rw [←hm,Nat.mod_eq_sub_mul_div]
  exact Nat.dvd_sub ((Nat.gcd_dvd_right _ _).trans hh)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)

theorem minus {n p : ℕ} (hn : n ≠ 0) (hm : sigma 1 n % n = 5)
    (hp : p ∈ n.primeFactors) :
    (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5 := by
  let d := (n.gcd (p-1)).gcd (n.factorization p+1)
  have hc : sigma 1 (p^n.factorization p) ≡ n.factorization p+1 [MOD p-1] := by
    have h := Nat.modEq_sub (Nat.prime_of_mem_primeFactors hp).one_le
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    simpa using (Nat.ModEq.sum (s := range (n.factorization p+1)) (fun i _ => h.pow i))
  have hd : d ∣ sigma 1 (p^n.factorization p) :=
    (hc.dvd_iff ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))).mpr (Nat.gcd_dvd_right _ _)
  have hh : d ∣ sigma 1 n := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)] at hd
    simp only [Nat.mul_one]
    exact hd.trans (dvd_prod_of_mem _ hp)
  have hdn : d ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  rw [←hm,Nat.mod_eq_sub_mul_div]
  exact Nat.dvd_sub hh (dvd_mul_of_dvd_left hdn _)

/-- The small quotient with 3 in the support. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → ¬ IsSquare n → 9 ≤ n.primeFactors.card → 3 ∣ n →
    (n.primeFactors.card ≤ 15 → 5 ∣ n) →
    (n.primeFactors.card ≤ 11 → 7 ∣ n) →
    (n.primeFactors.card ≤ 9 → 11 ∣ n) →
    (∀ p ∈ n.primeFactors, (Odd (n.factorization p) → n.gcd (p+1) ∣ 5) ∧
      (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5) →
    sigma 1 n ≠ 3*n+5

/-- The small quotient in the absence of 3. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → ¬ IsSquare n → 33 ≤ n.primeFactors.card → ¬ 3 ∣ n →
    (∀ p ∈ n.primeFactors, (Odd (n.factorization p) → n.gcd (p+1) ∣ 5) ∧
      (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5) →
    sigma 1 n ≠ 3*n+5

/-- Large odd quotients. -/
def H3 : Prop :=
  ∀ n k : ℕ, Odd n → ¬ IsSquare n → 54 ≤ n.primeFactors.card →
    Odd k → 5 ≤ k →
    (∀ p ∈ n.primeFactors, (Odd (n.factorization p) → n.gcd (p+1) ∣ 5) ∧
      (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5) →
    sigma 1 n ≠ k*n+5

theorem main : H1 → H2 → H3 → OMA.R_OeisA76495_conjecture_R1_H1_R1.H2 := by
  intro h₁ h₂ h₃ n hn hc hns _ hm
  have hn0 : n ≠ 0 := by obtain ⟨x,hx⟩ := hn; omega
  have h9 : 9 ≤ n.primeFactors.card := by
    by_contra! h
    exact eight hn hns (by omega) hm
  have hi := quot_bound hn hns hc hm
  have he : ∀ p ∈ n.primeFactors, (Odd (n.factorization p) → n.gcd (p+1) ∣ 5) ∧
      (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5 :=
    fun _ hp => ⟨plus hn0 hm hp,minus hn0 hm hp⟩
  let k := sigma 1 n / n
  have hk : Odd k :=
    odd_quotient_of_even_sigma hn hm (even_sigma_of_odd_nonsquare hn0 hn hns)
  have hbig := large_sigma_of_four_odd_factors hn (by omega)
  have eq : sigma 1 n = k*n+5 := by
    have := Nat.mod_add_div (sigma 1 n) n
    rw [hm,mul_comm] at this
    dsimp [k]
    omega
  by_cases h : k = 3
  · rw [h] at eq
    by_cases ht : 3 ∣ n
    · exact h₁ n hn hns h9 ht
        (fun l => Nat.dvd_of_mem_primeFactors (need_5 hn hi l))
        (fun l => Nat.dvd_of_mem_primeFactors (need_7 hn hi l))
        (fun l => Nat.dvd_of_mem_primeFactors (need_11 hn hi l)) he eq
    have hc' : 33 ≤ n.primeFactors.card := by
      by_contra! h'
      exact ht (Nat.dvd_of_mem_primeFactors (need_3 hn hi (by omega)))
    exact h₂ n hn hns hc' ht he eq
  have h5 : 5 ≤ k := by
    obtain ⟨j,hj⟩ := hk
    by_contra! h'
    rw [show k=1 by omega,one_mul] at eq
    omega
  have h5' : 5 < (sigma 1 n:ℚ)/n := by
    rw [lt_div_iff₀ (by positivity)]
    have := Nat.mul_le_mul_right n h5
    exact_mod_cast (show 5*n < sigma 1 n by omega)
  exact h₃ n k hn hns (need_54 hn h5') hk h5 he eq

end OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1
