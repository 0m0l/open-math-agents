import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1

-- Proof of the step: a unitary perfect number with at least five prime factors has v2 >= 6.
-- It uses the merged ancestor lemmas upc_formula, upc_two_structure (R6.H2.R3) and
-- upc_two_adic_conservation (R6.H2.R3.H2.R2).
--
-- Let a = v2(n). Then 1 <= a, and the odd prime factors number at most a + 1, so a >= 3.
-- Put q(p) = p ^ v_p(n) for the odd primes p of n. These are distinct odd numbers at least 3,
-- at most one of them is divisible by 3, the sum of v2(1 + q) is a + 1, and
-- prod (1 + 1/q) = 2^(a+1) / (2^a + 1). For a in {3, 4, 5} the 2-adic budget limits how many
-- q are 3 mod 4, and a sorted comparison with the smallest admissible numbers shows that the
-- product stays below 2^(a+1) / (2^a + 1). So a >= 6.

namespace OMA.P_Erdos1052_R6_v2six

open Finset

/-- A finset of positive integers satisfying `Q` has product of `1 + 1/s` at most the product
over the listed lower bounds `c i`, if fewer than `i + 1` numbers below `c i` satisfy `Q`. -/
theorem sorted_prod_le (S : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ s ∈ S, Q s) (c : ℕ → ℕ) (hc0 : ∀ i, i < S.card → 0 < c i)
    (hc : ∀ i, i < S.card → ((range (c i)).filter Q).card ≤ i) :
    ∏ s ∈ S, (1 + 1 / (s : ℚ)) ≤ ∏ i ∈ range S.card, (1 + 1 / (c i : ℚ)) := by
  set e := S.orderEmbOfFin rfl
  have himg : (univ : Finset (Fin S.card)).image (fun i => e i) = S :=
    Finset.image_orderEmbOfFin_univ S rfl
  conv_lhs => rw [← himg, prod_image (fun i _ j _ h => e.injective h)]
  rw [← Fin.prod_univ_eq_prod_range (fun i => 1 + 1 / (c i : ℚ)) S.card]
  refine Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
  · 
    have key : c i ≤ e i := by
      by_contra hlt
      push_neg at hlt
      have hsub : (Iic i).image (fun j => e j) ⊆ (range (c i)).filter Q := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        refine mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (e.monotone (mem_Iic.mp hj)) hlt), ?_⟩
        exact hQ _ (Finset.orderEmbOfFin_mem S rfl j)
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ e.injective, Fin.card_Iic] at hcard
      have := hc i i.isLt
      omega
    have hpos : (0 : ℚ) < c i := by exact_mod_cast hc0 i i.isLt
    have hle : (c i : ℚ) ≤ e i := by exact_mod_cast key
    have := one_div_le_one_div_of_le hpos hle
    linarith

theorem v2_ge {x j : ℕ} (h : 2 ^ j ∣ 1 + x) : j ≤ (1 + x).factorization 2 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h

theorem v2_one {x : ℕ} (h : x % 2 = 1) : 1 ≤ (1 + x).factorization 2 :=
  v2_ge (Nat.dvd_of_mod_eq_zero (by rw [pow_one]; omega))

theorem v2_two {x : ℕ} (h : x % 4 = 3) : 2 ≤ (1 + x).factorization 2 :=
  v2_ge (Nat.dvd_of_mod_eq_zero (by norm_num; omega))

theorem v2_three {x : ℕ} (h : x % 8 = 7) : 3 ≤ (1 + x).factorization 2 :=
  v2_ge (Nat.dvd_of_mod_eq_zero (by norm_num; omega))

/-- Lower bounds for numbers that are 1 mod 4 and at least 5. -/
def cN (i : ℕ) : ℕ := [5, 9, 13, 17, 21, 25, 29].getD i 1

/-- Lower bounds for numbers that are 1 mod 4, prime to 3 and at least 5. -/
def cN3 (i : ℕ) : ℕ := [5, 13, 17, 25, 29, 37, 41].getD i 1

/-- Lower bounds for numbers that are 3 mod 4, prime to 3 and at least 7. -/
def cE (i : ℕ) : ℕ := [7, 11, 19, 23, 31, 35, 43].getD i 1

theorem hcN : ∀ i, i < 7 → ((range (cN i)).filter (fun x => x % 4 = 1 ∧ 5 ≤ x)).card ≤ i := by
  decide

theorem hcN3 : ∀ i, i < 7 →
    ((range (cN3 i)).filter (fun x => x % 4 = 1 ∧ x % 3 ≠ 0 ∧ 5 ≤ x)).card ≤ i := by
  decide

theorem hcE : ∀ i, i < 7 →
    ((range (cE i)).filter (fun x => x % 4 = 3 ∧ x % 3 ≠ 0 ∧ 7 ≤ x)).card ≤ i := by
  decide

theorem hcN0 : ∀ i, i < 7 → 0 < cN i := by decide
theorem hcN30 : ∀ i, i < 7 → 0 < cN3 i := by decide
theorem hcE0 : ∀ i, i < 7 → 0 < cE i := by decide

theorem mul_lt_of_le {A B gA gB R : ℚ} (hA : A ≤ gA) (hB : B ≤ gB) (hB0 : 0 ≤ B)
    (hgA0 : 0 ≤ gA) (h : gA * gB < R) : A * B < R :=
  lt_of_le_of_lt (mul_le_mul hA hB hB0 hgA0) h

theorem prod_nonneg' (S : Finset ℕ) : 0 ≤ ∏ s ∈ S, (1 + 1 / (s : ℚ)) :=
  prod_nonneg fun _ _ => by positivity

/-- The combinatorial core. -/
theorem core (U : Finset ℕ) (a : ℕ) (ha3 : 3 ≤ a) (ha5 : a ≤ 5) (hk : 4 ≤ U.card)
    (hodd : ∀ x ∈ U, x % 2 = 1) (h3 : ∀ x ∈ U, 3 ≤ x)
    (huniq : ∀ x ∈ U, ∀ y ∈ U, 3 ∣ x → 3 ∣ y → x = y)
    (hv : ∑ x ∈ U, (1 + x).factorization 2 = a + 1) :
    ∏ x ∈ U, (1 + 1 / (x : ℚ)) < 2 ^ (a + 1) / (2 ^ a + 1) := by
  set N := U.filter (fun x => x % 4 = 1) with hN
  set E := U.filter (fun x => ¬ x % 4 = 1) with hE
  have hNmem : ∀ x ∈ N, x ∈ U ∧ x % 4 = 1 := fun x hx => mem_filter.mp hx
  have hEmem : ∀ x ∈ E, x ∈ U ∧ x % 4 = 3 := by
    intro x hx
    obtain ⟨hxU, hx4⟩ := mem_filter.mp hx
    have := hodd x hxU
    exact ⟨hxU, by omega⟩
  have hcard : N.card + E.card = U.card := card_filter_add_card_filter_not _
  have hprod : ∏ x ∈ U, (1 + 1 / (x : ℚ)) =
      (∏ x ∈ N, (1 + 1 / (x : ℚ))) * ∏ x ∈ E, (1 + 1 / (x : ℚ)) :=
    (prod_filter_mul_prod_filter_not U (fun x => x % 4 = 1) _).symm
  have hsum : ∑ x ∈ U, (1 + x).factorization 2 =
      (∑ x ∈ N, (1 + x).factorization 2) + ∑ x ∈ E, (1 + x).factorization 2 :=
    (sum_filter_add_sum_filter_not U (fun x => x % 4 = 1) _).symm
  have hsN : N.card ≤ ∑ x ∈ N, (1 + x).factorization 2 := by
    have := card_nsmul_le_sum N (fun x => (1 + x).factorization 2) 1
      (fun x hx => v2_one (by have := (hNmem x hx).2; omega))
    rw [smul_eq_mul] at this
    omega
  have hsE : 2 * E.card ≤ ∑ x ∈ E, (1 + x).factorization 2 := by
    have := card_nsmul_le_sum E (fun x => (1 + x).factorization 2) 2
      (fun x hx => v2_two (hEmem x hx).2)
    rw [smul_eq_mul] at this
    omega
  have hNE : N.card + 2 * E.card ≤ a + 1 := by omega
  have hR : (16 / 9 : ℚ) ≤ 2 ^ (a + 1) / (2 ^ a + 1) := by
    interval_cases a <;> norm_num
  rw [hprod]
  by_cases h3E : ∃ e3 ∈ E, 3 ∣ e3
  · -- one element of E is the power of 3
    obtain ⟨e3, he3E, he3⟩ := h3E
    set E' := E.erase e3 with hE'
    have hE'card : E'.card + 1 = E.card := card_erase_add_one he3E
    have hprodE : ∏ x ∈ E, (1 + 1 / (x : ℚ)) = (1 + 1 / (e3 : ℚ)) * ∏ x ∈ E', (1 + 1 / (x : ℚ)) :=
      (mul_prod_erase E _ he3E).symm
    have hsumE : ∑ x ∈ E, (1 + x).factorization 2 =
        (1 + e3).factorization 2 + ∑ x ∈ E', (1 + x).factorization 2 :=
      (add_sum_erase E _ he3E).symm
    have he3U := (hEmem e3 he3E).1
    have he3ge : (3 : ℚ) ≤ e3 := by exact_mod_cast h3 e3 he3U
    have he3b : 1 + 1 / (e3 : ℚ) ≤ 4 / 3 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3) he3ge
      linarith
    have hN3 : ∀ x ∈ N, x % 4 = 1 ∧ x % 3 ≠ 0 ∧ 5 ≤ x := by
      intro x hx
      obtain ⟨hxU, hx4⟩ := hNmem x hx
      refine ⟨hx4, ?_, by have := h3 x hxU; omega⟩
      intro h0
      have := huniq x hxU e3 he3U (Nat.dvd_of_mod_eq_zero h0) he3
      have := (hEmem e3 he3E).2
      omega
    have hE3 : ∀ x ∈ E', x % 4 = 3 ∧ x % 3 ≠ 0 ∧ 7 ≤ x := by
      intro x hx
      obtain ⟨hne, hxE⟩ := mem_erase.mp hx
      obtain ⟨hxU, hx4⟩ := hEmem x hxE
      have hx3 : x % 3 ≠ 0 := by
        intro h0
        exact hne (huniq x hxU e3 he3U (Nat.dvd_of_mod_eq_zero h0) he3)
      refine ⟨hx4, hx3, ?_⟩
      have := h3 x hxU
      omega
    have hsE' : 2 * E'.card ≤ ∑ x ∈ E', (1 + x).factorization 2 := by
      have := card_nsmul_le_sum E' (fun x => (1 + x).factorization 2) 2
        (fun x hx => v2_two (hE3 x hx).1)
      rw [smul_eq_mul] at this
      omega
    have he3v := v2_two (hEmem e3 he3E).2
    have hNb := sorted_prod_le N _ hN3 cN3 (fun i hi => hcN30 i (by omega))
      (fun i hi => hcN3 i (by omega))
    have hEb := sorted_prod_le E' _ hE3 cE (fun i hi => hcE0 i (by omega))
      (fun i hi => hcE i (by omega))
    rw [hprodE]
    obtain ⟨m, hm⟩ : ∃ m, N.card = m := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, E'.card = t := ⟨_, rfl⟩
    rw [hm] at hNb
    rw [ht] at hEb
    have hm6 : m ≤ 4 := by omega
    have ht2 : t ≤ 2 := by omega
    have hmt : 3 ≤ m + t := by omega
    have hE'0 := prod_nonneg' E'
    have hN0 := prod_nonneg' N
    -- rearrange the product
    have hre : (∏ x ∈ N, (1 + 1 / (x : ℚ))) * ((1 + 1 / (e3 : ℚ)) * ∏ x ∈ E', (1 + 1 / (x : ℚ))) =
        ((1 + 1 / (e3 : ℚ)) * ∏ x ∈ N, (1 + 1 / (x : ℚ))) * ∏ x ∈ E', (1 + 1 / (x : ℚ)) := by ring
    rw [hre]
    have he30 : (0 : ℚ) ≤ 1 + 1 / (e3 : ℚ) := by positivity
    have hA : (1 + 1 / (e3 : ℚ)) * ∏ x ∈ N, (1 + 1 / (x : ℚ)) ≤
        4 / 3 * ∏ i ∈ range m, (1 + 1 / (cN3 i : ℚ)) :=
      mul_le_mul he3b hNb hN0 (by norm_num)
    have hgA0 : (0 : ℚ) ≤ 4 / 3 * ∏ i ∈ range m, (1 + 1 / (cN3 i : ℚ)) := by
      apply mul_nonneg (by norm_num)
      exact prod_nonneg fun _ _ => by positivity
    interval_cases m <;> interval_cases t <;> try omega
    · -- m = 2, t = 1: the element of E' is 3 mod 8, so it is at least 11
      obtain ⟨y, hy⟩ := card_eq_one.mp ht
      have hyE' : y ∈ E' := by rw [hy]; exact mem_singleton_self y
      obtain ⟨hy4, hy3, hy7⟩ := hE3 y hyE'
      have hsy : ∑ x ∈ E', (1 + x).factorization 2 = (1 + y).factorization 2 := by
        rw [hy, sum_singleton]
      have hy8 : y % 8 ≠ 7 := by
        intro h8
        have := v2_three h8
        omega
      have hy11 : (11 : ℚ) ≤ y := by
        have : 11 ≤ y := by omega
        exact_mod_cast this
      have hyb : ∏ x ∈ E', (1 + 1 / (x : ℚ)) ≤ 12 / 11 := by
        rw [hy, prod_singleton]
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 11) hy11
        linarith
      have ha : a = 5 := by omega
      subst ha
      refine mul_lt_of_le hA hyb hE'0 hgA0 ?_
      norm_num [prod_range_succ, cN3]
    · -- m = 3, t = 0
      refine mul_lt_of_le hA hEb hE'0 hgA0 ?_
      have : a = 4 ∨ a = 5 := by omega
      rcases this with rfl | rfl <;> norm_num [prod_range_succ, cN3]
    · -- m = 4, t = 0
      refine mul_lt_of_le hA hEb hE'0 hgA0 ?_
      have ha : a = 5 := by omega
      subst ha
      norm_num [prod_range_succ, cN3]
  · -- no element of E is divisible by 3
    push_neg at h3E
    have hNq : ∀ x ∈ N, x % 4 = 1 ∧ 5 ≤ x := by
      intro x hx
      obtain ⟨hxU, hx4⟩ := hNmem x hx
      exact ⟨hx4, by have := h3 x hxU; omega⟩
    have hEq : ∀ x ∈ E, x % 4 = 3 ∧ x % 3 ≠ 0 ∧ 7 ≤ x := by
      intro x hx
      obtain ⟨hxU, hx4⟩ := hEmem x hx
      have hx3 : x % 3 ≠ 0 := fun h0 => h3E x hx (Nat.dvd_of_mod_eq_zero h0)
      refine ⟨hx4, hx3, ?_⟩
      have := h3 x hxU
      omega
    have hNb := sorted_prod_le N _ hNq cN (fun i hi => hcN0 i (by omega))
      (fun i hi => hcN i (by omega))
    have hEb := sorted_prod_le E _ hEq cE (fun i hi => hcE0 i (by omega))
      (fun i hi => hcE i (by omega))
    obtain ⟨m, hm⟩ : ∃ m, N.card = m := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, E.card = t := ⟨_, rfl⟩
    rw [hm] at hNb
    rw [ht] at hEb
    have hE0 := prod_nonneg' E
    have hgA0 : (0 : ℚ) ≤ ∏ i ∈ range m, (1 + 1 / (cN i : ℚ)) :=
      prod_nonneg fun _ _ => by positivity
    have hm6 : m ≤ 6 := by omega
    have ht3 : t ≤ 2 := by omega
    have hmt : 4 ≤ m + t := by omega
    suffices hlt : (∏ i ∈ range m, (1 + 1 / (cN i : ℚ))) *
        (∏ i ∈ range t, (1 + 1 / (cE i : ℚ))) < 16 / 9 by
      exact lt_of_lt_of_le (mul_lt_of_le hNb hEb hE0 hgA0 hlt) hR
    interval_cases m <;> interval_cases t <;> first | omega | norm_num [prod_range_succ, cN, cE]

end OMA.P_Erdos1052_R6_v2six

open OMA.P_Erdos1052_R6_v2six Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1.H1 := by
  intro n hn h5
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < n := hn.2
  obtain ⟨ha1, -, hT⟩ := OMA.R_Erdos1052_erdos_1052_R6_H2_R3.upc_two_structure hn
  set a := padicValNat 2 n with ha
  set T := n.primeFactors.erase 2 with hTdef
  have hfa : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfa]
    omega
  have hcardT : n.primeFactors.card ≤ T.card + 1 := by
    have h1 : T.card = n.primeFactors.card - 1 := by
      rw [hTdef]; exact Finset.card_erase_of_mem h2mem
    omega
  have hk : 4 ≤ T.card := by omega
  have ha3 : 3 ≤ a := by omega
  have hTprime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpn
    refine ⟨hpp, hp2, ?_⟩
    rw [← Nat.support_factorization] at hpn
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpn)
  set q : ℕ → ℕ := fun p => p ^ n.factorization p with hq
  have hinj : Set.InjOn q T := by
    intro p hp p' hp' h
    obtain ⟨hpp, -, he⟩ := hTprime p hp
    obtain ⟨hpp', -, he'⟩ := hTprime p' hp'
    have h1 : p ∣ p' ^ n.factorization p' := by
      have h0 : p ∣ q p := dvd_pow_self p (by omega)
      rw [h] at h0
      exact h0
    exact (Nat.prime_dvd_prime_iff_eq hpp hpp').mp (hpp.dvd_of_dvd_pow h1)
  set U := T.image q with hU
  have hUcard : U.card = T.card := card_image_of_injOn hinj
  -- properties of U
  have hUodd : ∀ x ∈ U, x % 2 = 1 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpp, hp2, -⟩ := hTprime p hp
    have hodd : Odd p := hpp.odd_of_ne_two hp2
    exact Nat.odd_iff.mp hodd.pow
  have hU3 : ∀ x ∈ U, 3 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpp, hp2, he⟩ := hTprime p hp
    have h3p : 3 ≤ p := by have := hpp.two_le; omega
    calc 3 ≤ p := h3p
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) he
  have hUuniq : ∀ x ∈ U, ∀ y ∈ U, 3 ∣ x → 3 ∣ y → x = y := by
    intro x hx y hy h3x h3y
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hy
    have e1 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hTprime p hp).1).mp
      (Nat.prime_three.dvd_of_dvd_pow h3x)
    have e2 : 3 = p' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hTprime p' hp').1).mp
      (Nat.prime_three.dvd_of_dvd_pow h3y)
    rw [← e1, ← e2]
  have hUv : ∑ x ∈ U, (1 + x).factorization 2 = a + 1 := by
    rw [hU, sum_image hinj]
    exact OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2.upc_two_adic_conservation hn ha1
  -- the product equation
  have hform := OMA.R_Erdos1052_erdos_1052_R6_H2_R3.upc_formula hn
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.factorization_prod_pow_eq_self hpos.ne'
  rw [← Finset.mul_prod_erase _ _ h2mem, hfa] at hform
  rw [← Finset.mul_prod_erase _ _ h2mem, hfa] at hself
  have hTpos : ∀ p ∈ T, (0 : ℚ) < (q p : ℚ) := by
    intro p hp
    have : 0 < q p := pow_pos (hTprime p hp).1.pos _
    exact_mod_cast this
  have heq : ∏ p ∈ T, (1 + 1 / (q p : ℚ)) = 2 ^ (a + 1) / (2 ^ a + 1) := by
    have hself' : 2 ^ a * ∏ p ∈ T, q p = n := hself
    have hcast : ((1 + 2 ^ a) * ∏ p ∈ T, (1 + q p) : ℕ) = (2 * (2 ^ a * ∏ p ∈ T, q p) : ℕ) := by
      rw [hself']; exact hform
    have hcastQ : ((1 + 2 ^ a : ℚ)) * ∏ p ∈ T, (1 + (q p : ℚ)) =
        2 * (2 ^ a * ∏ p ∈ T, (q p : ℚ)) := by
      exact_mod_cast hcast
    have hPpos : (0 : ℚ) < ∏ p ∈ T, (q p : ℚ) := prod_pos hTpos
    have hsplit : ∏ p ∈ T, (1 + 1 / (q p : ℚ)) = (∏ p ∈ T, (1 + (q p : ℚ))) / ∏ p ∈ T, (q p : ℚ) := by
      rw [← prod_div_distrib]
      refine prod_congr rfl fun p hp => ?_
      have := hTpos p hp
      rw [add_div, div_self this.ne']
      ring
    rw [hsplit, div_eq_div_iff hPpos.ne' (by positivity)]
    have h2a : (0 : ℚ) < 1 + 2 ^ a := by positivity
    calc (∏ p ∈ T, (1 + (q p : ℚ))) * (2 ^ a + 1)
        = (1 + 2 ^ a : ℚ) * ∏ p ∈ T, (1 + (q p : ℚ)) := by ring
      _ = 2 * (2 ^ a * ∏ p ∈ T, (q p : ℚ)) := hcastQ
      _ = 2 ^ (a + 1) * ∏ p ∈ T, (q p : ℚ) := by ring
  have hUeq : ∏ x ∈ U, (1 + 1 / (x : ℚ)) = 2 ^ (a + 1) / (2 ^ a + 1) := by
    rw [hU, prod_image hinj]
    exact heq
  have hlt5 : a ≤ 5 := by omega
  have := core U a ha3 hlt5 (by omega) hUodd hU3 hUuniq hUv
  linarith
