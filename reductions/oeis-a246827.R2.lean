import OMAStatements.S_oeis_a246827

/-!
A witness for d lifts to a witness for d*b when b is coprime to both d and the witness.
Strong induction therefore leaves only prime powers and inputs where every proper unitary
divisor has witnesses, all of which meet the complementary divisor. Odd prime powers have
an explicit perfect multiplier. For powers of two, isolate the odd part of the witness.
The first nine dyadic certificates come from OEIS A246827. Further certificates were found
by an exact denominator-divisibility search.
-/

namespace OMA.R_oeis_a246827_R2
open ArithmeticFunction

/-- The odd part u of a dyadic witness, with its excess exponent of two t. -/
def H1 : Prop := ∀ k : ℕ, (k = 12 ∨ 18 ≤ k) → ∃ t u : ℕ, Odd u ∧
  (2 ^ (k+t+1) - 1) * sigma 1 u = (2 ^ (k+2) - 1) * 2 ^ t * u

/-- Mixed inputs at which every unitary lifting route is obstructed. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ IsPrimePow n →
  (∀ a b : ℕ, n = a * b → 1 < b → a.Coprime b →
    (∃ y : ℕ, 0 < y ∧ sigma 1 y * a = 2 * sigma 1 a * y) ∧
    (∀ y : ℕ, 0 < y → sigma 1 y * a = 2 * sigma 1 a * y → ¬ y.Coprime b)) →
  ∃ x : ℕ, 0 < x ∧ sigma 1 x * n = 2 * sigma 1 n * x

lemma lift_eq {a b y : ℕ} (hab : a.Coprime b) (hyb : y.Coprime b)
    (h : sigma 1 y * a = 2 * sigma 1 a * y) :
    sigma 1 (y*b) * (a*b) = 2 * sigma 1 (a*b) * (y*b) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hab, isMultiplicative_sigma.map_mul_of_coprime hyb]
  calc
    _ = (sigma 1 y * a) * (sigma 1 b * b) := by ring
    _ = _ := by rw [h]; ring

lemma sigma_two_pow (k : ℕ) : sigma 1 (2^k) = 2^(k+1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  have h : (∑ i ∈ Finset.range (k+1), 2^i) + 1 = 2^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih => rw [Finset.sum_range_succ, pow_succ 2 (k+1)]; omega
  omega

lemma odd_part_witness (h : H1) (k : ℕ) (hk : k = 12 ∨ 18 ≤ k) :
    ∃ y : ℕ, 0 < y ∧ sigma 1 y * 2^(k+1) = 2 * sigma 1 (2^(k+1)) * y := by
  obtain ⟨t,u,hu,he⟩ := h k hk
  have hu0 : 0 < u := by obtain ⟨s,hs⟩ := hu; omega
  have hcop : (2^(k+t)).Coprime u := Nat.Coprime.pow_left _
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨s,hs⟩ := hu; omega))
  refine ⟨2^(k+t)*u, Nat.mul_pos (by positivity) hu0, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_two_pow, he, sigma_two_pow]
  rw [pow_add 2 k t, pow_succ 2 k]
  ring

lemma sigma_blocks (v : List (ℕ × ℕ)) (pr : ∀ t ∈ v, Nat.Prime t.1)
    (cop : (v.map (fun t => t.1 ^ t.2)).Pairwise Nat.Coprime) :
    sigma 1 (v.map (fun t => t.1 ^ t.2)).prod =
    (v.map (fun t => ∑ i ∈ Finset.range (t.2+1), t.1 ^ i)).prod := by
  induction v with
  | nil => simp
  | cons t l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp cop
    have hc := Nat.coprime_list_prod_right_iff.mpr head
    rw [List.map_cons, List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime hc,
      sigma_one_apply_prime_pow (pr t (by simp)), ih (fun u hu => pr u (by simp [hu])) tail]
    rfl

lemma dyadic_certificate (k : ℕ) (v : List (ℕ × ℕ)) (pr : ∀ t ∈ v, Nat.Prime t.1)
    (cop : (v.map (fun t => t.1 ^ t.2)).Pairwise Nat.Coprime)
    (hpos : 0 < (v.map (fun t => t.1 ^ t.2)).prod)
    (eqn : (v.map (fun t => ∑ i ∈ Finset.range (t.2+1), t.1 ^ i)).prod * 2^k =
      2 * (2^(k+1)-1) * (v.map (fun t => t.1 ^ t.2)).prod) :
    ∃ y : ℕ, 0 < y ∧ sigma 1 y * 2^k = 2 * sigma 1 (2^k) * y := by
  refine ⟨_,hpos,?_⟩
  rw [sigma_blocks v pr cop, sigma_two_pow]
  exact eqn

set_option maxRecDepth 16384 in
lemma certified_dyadic {k : ℕ} (hk : k ≤ 18) (h13 : k ≠ 13) :
    ∃ y : ℕ, 0 < y ∧ sigma 1 y * 2^k = 2 * sigma 1 (2^k) * y := by
  interval_cases k
  · apply dyadic_certificate 0 [(2,1), (3,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 1 [(2,3), (3,1), (5,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 2 [(2,5), (3,3), (5,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 3 [(2,7), (3,3), (5,1), (17,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 4 [(2,9), (3,3), (5,1), (11,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 5 [(2,7), (3,2), (5,1), (13,1), (17,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 6 [(2,13), (3,3), (5,1), (11,1), (43,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 7 [(2,15), (3,3), (5,1), (11,1), (43,1), (257,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 8 [(2,17), (3,3), (5,2), (19,1), (31,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 9 [(2,15), (3,3), (5,2), (17,1), (43,1), (257,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 10 [(2,21), (3,3), (5,2), (19,1), (31,1), (683,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 11 [(2,17), (3,2), (7,2), (13,1), (19,3), (37,1), (73,1), (181,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 12 [(2,25), (3,3), (5,2), (19,1), (31,1), (683,1), (2731,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · contradiction
  · apply dyadic_certificate 14 [(2,29), (3,4), (7,1), (11,3), (31,1), (61,1), (83,1), (331,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 15 [(2,31), (3,6), (7,1), (11,1), (23,1), (83,1), (137,1), (331,1), (547,1), (1093,1), (65537,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 16 [(2,33), (3,4), (7,1), (11,3), (31,1), (61,1), (83,1), (331,1), (43691,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 17 [(2,44), (3,1), (5,1), (7,1), (31,2), (47,1), (79,1), (83,1), (151,1), (331,1), (631,1), (23311,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel
  · apply dyadic_certificate 18 [(2,37), (3,4), (7,1), (11,3), (31,1), (61,1), (83,1), (331,1), (43691,1), (174763,1)]
    · norm_num [List.forall_mem_cons]
    all_goals decide +kernel

lemma odd_prime_power {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    ∃ y : ℕ, 0 < y ∧ sigma 1 y * p^k = 2 * sigma 1 (p^k) * y := by
  have use_perfect : ∀ u : ℕ, 0 < u → u.Coprime p → sigma 1 u = 2 * u →
      ∃ y : ℕ, 0 < y ∧ sigma 1 y * p^k = 2 * sigma 1 (p^k) * y := by
    intro u hu hc he
    refine ⟨u * p^k, Nat.mul_pos hu (pow_pos hp.pos _), ?_⟩
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right k), he]
    ring
  by_cases hp3 : p = 3
  · subst p
    exact use_perfect 28 (by decide) (by decide) (by decide)
  · apply use_perfect 6 (by decide) _ (by decide)
    have h2 := (Nat.coprime_primes Nat.prime_two hp).2 hp2.symm
    have h3 := (Nat.coprime_primes (show Nat.Prime 3 by decide) hp).2 (Ne.symm hp3)
    exact h2.mul_left h3

lemma assemble (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0 < n) :
    ∃ y : ℕ, 0 < y ∧ sigma 1 y * n = 2 * sigma 1 n * y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hone : n = 1
    · subst n; exact ⟨6, by decide, by decide⟩
    by_cases hpp : IsPrimePow n
    · obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      by_cases hp2 : p = 2
      · subst p
        by_cases hknown : k ≤ 18 ∧ k ≠ 13
        · exact certified_dyadic hknown.1 hknown.2
        · cases k with
          | zero => omega
          | succ j => exact odd_part_witness h1 j (by omega)
      · exact odd_prime_power hp hp2 k
    · by_contra hfail
      apply hfail
      apply h2 n (by omega) hpp
      intro a b he hb hc
      have ha : 0 < a := Nat.pos_of_mul_pos_right (he ▸ hn)
      have hal : a < n := he ▸ (lt_mul_of_one_lt_right ha hb)
      refine ⟨ih a hal ha, ?_⟩
      intro y hy hyw hyb
      apply hfail
      refine ⟨y*b, Nat.mul_pos hy (by omega), ?_⟩
      exact he ▸ lift_eq hc hyb hyw

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246827.main := by
  intro h1 h2 n hn
  obtain ⟨x,hx,h⟩ := assemble h1 h2 n hn
  refine ⟨x,hx,?_⟩
  apply (div_eq_div_iff (by exact_mod_cast hx.ne') (by exact_mod_cast hn.ne')).2
  exact_mod_cast h

end OMA.R_oeis_a246827_R2
