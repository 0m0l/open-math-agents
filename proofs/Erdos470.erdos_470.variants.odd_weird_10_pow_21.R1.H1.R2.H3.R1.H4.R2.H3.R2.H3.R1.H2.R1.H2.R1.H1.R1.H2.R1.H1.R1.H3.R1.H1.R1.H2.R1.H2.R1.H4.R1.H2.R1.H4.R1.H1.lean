import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-!
Proof of H1 for Erdos problem 470 (odd weird numbers below 10^21):
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (41, 1, false), (73, 1, false)] 75 2 (10 ^ 21)

Attribution:
- Mathematical background: Erdos problem 470 on odd weird numbers; computational search strategy
  of Wenjie Fang (There is no odd weird number below 10^21, arXiv:2207.12906).
- Defining reduction: R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1.
- Formalization: self-contained Lean 4 proof adapting the proper-divisor interval-lifting,
  greedy seed extension, residue-lifting, and kernel-certified small-excess search framework
  from earlier checked Erdos 470 proofs.

Proof outline:
1. Composite exclusions yield 79 <= p1 and 83 <= p2. Infinite-exponent abundancy bounds on
   13, 19, 23, 41, 73, p1, p2 force p1 < 329.
2. Size cap n < 10^21 forces e13 <= 8, e19 <= 7, e23 <= 7, e41 <= 6, e73 <= 5, a1 <= 5, a2 <= 5.
   A kernel check over all admissible (e13, e19, e23, e41, e73, p1, a1) with M8 = n / p2^a2
   deficient certifies p2 < 2000000 uniformly.
3. On 85215 = 3 * 5 * 13 * 19 * 23, a 10-divisor seed covers [50, 190] and greedy extension
   across the remaining 21 proper divisors covers [50, 76015]. Residue lifts across 13^(e13 - 1),
   19^(e19 - 1), and 23^(e23 - 1) followed by prime-power lifts across 41^e41, 73^e73, p1^a1,
   and p2^a2 cover [50, U] with 85215 * U = 76015 * n > 85215 * Delta, eliminating Delta >= 50.
4. Since 4 | sigma(3) = 4 | S, Odd n, 3 | n, and 3 | sigma(5) = 6 | S, we have Delta = 6 (mod 12).
   Explicit proper-divisor subset sums 6 = 1 + 5, 18 = 5 + 13, and 42 = 1 + 3 + 15 + 23 on 85215
   leave only Delta = 30.
5. For Delta = 30, none of 13, 19, 23, 41, 73 divide S8. The same kernel certificate exhaustively
   eliminates both a2 = 1 and a2 in {2, 3, 4, 5} (using the sharp window
   lo <= p2 <= lo * S8 / ((lo - 1) * (2 * M8 - S8)) where lo = max (p1 + 2) (S8 / (2 * M8 - S8) + 1)).
-/

namespace Erdos470NinePrimeCut75H1

private def LIMIT : ℕ := 10 ^ 21
private def M7_0 : ℕ := 3 * 5 * 13 * 19 * 23 * 41 * 73

/- ### Part 1: Prime-power divisor sums and arithmetic helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e * p + 1

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [sigmaPE, ih, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [pow_succ]

private lemma sigmaPE_mul_pred {p : ℕ} (hp : 1 ≤ p) :
    ∀ e : ℕ, (p - 1) * sigmaPE p e + 1 = p ^ (e + 1)
  | 0 => by simp [sigmaPE]; omega
  | e + 1 => by
    have ih := sigmaPE_mul_pred hp e
    rw [sigmaPE]
    have hmul : (p - 1) * (sigmaPE p e * p + 1) + 1 =
        ((p - 1) * sigmaPE p e + 1) * p := by
      have hp1 : p = (p - 1) + 1 := by omega
      calc (p - 1) * (sigmaPE p e * p + 1) + 1
          = (p - 1) * sigmaPE p e * p + ((p - 1) + 1) := by ring
        _ = (p - 1) * sigmaPE p e * p + p := by rw [← hp1]
        _ = ((p - 1) * sigmaPE p e + 1) * p := by ring
    rw [hmul, ih, ← pow_succ]

private lemma sigmaPE_lt_inf {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ e * p := by
  have h := sigmaPE_mul_pred (by omega : 1 ≤ p) e
  have h1 : sigmaPE p e * (p - 1) + 1 = p ^ e * p := by
    calc sigmaPE p e * (p - 1) + 1 = (p - 1) * sigmaPE p e + 1 := by ring
      _ = p ^ (e + 1) := h
      _ = p ^ e * p := pow_succ p e
  omega

private lemma sigmaPE_lt_inf_ge (p q : ℕ) (hq : 2 ≤ q) (hqp : q ≤ p) (e : ℕ) :
    sigmaPE p e * (q - 1) < p ^ e * q := by
  have h1 : sigmaPE p e * (p - 1) < p ^ e * p := sigmaPE_lt_inf (by omega) e
  have h2 : p * (q - 1) ≤ (p - 1) * q := by
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    zify [hp1, hq1]
    nlinarith only [hqp]
  have h3 : sigmaPE p e * (q - 1) * p < p ^ e * q * p := by
    calc sigmaPE p e * (q - 1) * p
        = sigmaPE p e * (p * (q - 1)) := by ring
      _ ≤ sigmaPE p e * ((p - 1) * q) := Nat.mul_le_mul_left _ h2
      _ = (sigmaPE p e * (p - 1)) * q := by ring
      _ < (p ^ e * p) * q := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ e * q * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma coprime_list_prod_right {a : ℕ} :
    ∀ {L : List ℕ}, (∀ b ∈ L, a.Coprime b) → a.Coprime L.prod
  | [], _ => Nat.coprime_one_right a
  | b :: rest, h => by
    rw [List.prod_cons]
    exact (h b (List.mem_cons_self ..)).mul_right
      (coprime_list_prod_right (fun c hc => h c (List.mem_cons_of_mem _ hc)))

private lemma sum_divisors_pair_list :
    ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => a.1 < b.1) → (∀ x ∈ L, x.1.Prime) →
      ∑ d ∈ (L.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d =
        (L.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | (p, e) :: rest, hpw, hp => by
    rw [List.pairwise_cons] at hpw
    have hp0 : p.Prime := hp (p, e) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1.Prime := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hcop : (p ^ e).Coprime (rest.map fun x => x.1 ^ x.2).prod := by
      apply Nat.Coprime.pow_left
      apply coprime_list_prod_right
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨q, eq⟩, hq, rfl⟩
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hp0 (hrest (q, eq) hq)).mpr (ne_of_lt (hpw.1 (q, eq) hq))
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      hcop.sum_divisors_mul, sum_divisors_prime_pow_eq_sigmaPE hp0,
      sum_divisors_pair_list rest hpw.2 hrest]

private lemma pseudoperfect_of_complement {n : ℕ} (hnpos : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hTsub : T ⊆ n.properDivisors)
    (hTsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    have h1 : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
      rw [Nat.insert_self_properDivisors hnpos.ne']
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hnpos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff (f := id) hTsub; simp only [id] at hs
  omega

private lemma prime_mod_ne_zero_of_lt {p q : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p) :
    p % q ≠ 0 := by
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> omega

private lemma deficient_mul_left_a1 {M S p : ℕ} (hdef : S * (p + 1) < 2 * (M * p)) :
    S < 2 * M := by
  by_contra hge; push Not at hge
  have h1 : 2 * M * p ≤ S * p := Nat.mul_le_mul_right p hge
  have h2 : S * p ≤ S * (p + 1) := Nat.mul_le_mul_left S (Nat.le_succ p)
  have h3 : 2 * (M * p) = 2 * M * p := by ring
  linarith only [hdef, h1, h2, h3]

private lemma succ_mul_le_of_le {lo p : ℕ} (h : lo ≤ p) : (p + 1) * lo ≤ p * (lo + 1) := by
  have : (p + 1) * lo = p * lo + lo := by ring
  have : p * (lo + 1) = p * lo + p := by ring
  omega

private lemma prime_not_dvd_pow_of_lt {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hlt : p < q) :
    ¬ q ∣ p ^ e := by
  intro h
  have hd : q ∣ p := hq.dvd_of_dvd_pow h
  rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2
  · exact hq.ne_one h1
  · omega

private lemma prime_not_dvd_mul {q a b : ℕ} (hq : q.Prime) (ha : ¬ q ∣ a) (hb : ¬ q ∣ b) :
    ¬ q ∣ a * b := fun h =>
  (hq.dvd_mul.mp h).elim ha hb

private lemma mod3_eq_one_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h3 : ¬ 3 ∣ p + 1) :
    p % 3 = 1 := by
  have h3p : p % 3 ≠ 0 := prime_mod_ne_zero_of_lt hp (by decide) hp3
  have h3' : (p + 1) % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  omega

private lemma mod6_eq_five_of_prime_sq {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (h3 : ¬ 3 ∣ q * q + q + 1) : q % 6 = 5 := by
  have h2 : q % 2 ≠ 0 := prime_mod_ne_zero_of_lt hq (by decide) (by omega)
  have h3q : q % 3 ≠ 0 := prime_mod_ne_zero_of_lt hq (by decide) hq3
  have hq3_ne1 : q % 3 ≠ 1 := by
    intro h1
    apply h3
    apply Nat.dvd_of_mod_eq_zero
    have : (q * q + q + 1) % 3 = ((q % 3) * (q % 3) + q % 3 + 1) % 3 := by
      simp [Nat.add_mod, Nat.mul_mod]
    rw [this, h1]
  have hdiv : 6 * (q / 6) + q % 6 = q := Nat.div_add_mod q 6
  have hr : q % 6 < 6 := Nat.mod_lt q (by decide)
  generalize q % 6 = r at hdiv hr ⊢
  interval_cases r <;> omega

private lemma add_step_q_le {st x y : ℕ} (hst : st = 2 ∨ st = 6)
    (hx : x % st = if st = 2 then 1 else 5) (hy : y % st = if st = 2 then 1 else 5)
    (hlt : x < y) : x + st ≤ y := by
  rcases hst with rfl | rfl <;> simp at hx hy <;> omega

private lemma eq_add_of_sub_eq_of_lt {a b c : ℕ} (hlt : b < a) (h : a - b = c) : a = b + c := by omega

private lemma delta_of_mod4_lt24 {n S k4 kn : ℕ}
    (hAb : 2 * n < S) (hlt24 : S - 2 * n < 24)
    (hk4 : S = 4 * k4) (hkn : n = 2 * kn + 1)
    (hne10 : S - 2 * n ≠ 10) (hne18 : S - 2 * n ≠ 18) (hne22 : S - 2 * n ≠ 22) :
    S - 2 * n = 2 ∨ S - 2 * n = 6 ∨ S - 2 * n = 14 := by omega

private lemma not_dvd_S_of_eq {q n S D : ℕ} (hqn : q ∣ n) (hS : S = 2 * n + D) (hqD : ¬ q ∣ D) :
    ¬ q ∣ S := by
  intro hqS
  apply hqD
  have hq2n : q ∣ 2 * n := dvd_mul_of_dvd_right hqn 2
  have : D = S - 2 * n := by omega
  rw [this]
  exact Nat.dvd_sub hqS hq2n

private lemma not_dvd_rhs_of_mul_not_dvd {p q a b S : ℕ}
    (hpa : p ∣ a) (hpq : ¬ p * q ∣ S) (hd : a * b ∣ S) : ¬ q ∣ b := by
  intro hqb
  exact hpq (dvd_trans (Nat.mul_dvd_mul hpa hqb) hd)

private lemma p1_ge_83 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h81 : 81 ≤ p) : 83 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 40 := by omega
  subst hk; exact (by norm_num : ¬ Nat.Prime (2 * 40 + 1)) hp

private lemma p2_ge_89 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h85 : 85 ≤ p) : 89 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 42 ∨ k = 43 := by omega
  rcases hk with rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime (2 * 42 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 43 + 1)) hp

private lemma p3_ge_97 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h91 : 91 ≤ p) : 97 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 45 ∨ k = 46 ∨ k = 47 := by omega
  rcases hk with rfl | rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime (2 * 45 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 46 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 47 + 1)) hp

private lemma p4_ge_101 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h99 : 99 ≤ p) : 101 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 49 := by omega
  subst hk; exact (by norm_num : ¬ Nat.Prime (2 * 49 + 1)) hp

private lemma mem_1_6 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 6) :
    e ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_4 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 4) :
    e ∈ ([1, 2, 3, 4] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_3 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 3) :
    e ∈ ([1, 2, 3] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma cases_1_3 {e : ℕ} (h1 : 1 ≤ e) (h3 : e ≤ 3) :
    e = 1 ∨ e = 2 ∨ e = 3 := by omega

private lemma mem_1_2 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 2) :
    e ∈ ([1, 2] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_range'_of_le : ∀ {s n x : ℕ}, s ≤ x → x < s + n → x ∈ List.range' s n
  | _, 0, _, h1, h2 => by omega
  | s, n + 1, x, h1, h2 => by
    simp only [List.range', List.mem_cons]
    by_cases hx : x = s
    · exact Or.inl hx
    · exact Or.inr (mem_range'_of_le (by omega) (by omega))

private lemma exp_cases_5 {a1 a2 a3 a4 a5 : ℕ}
    (h1 : 1 ≤ a1) (h2 : 1 ≤ a2) (h3 : 1 ≤ a3) (h4 : 1 ≤ a4) (h5 : 1 ≤ a5)
    (hsum : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) + (a5 - 1) < 2) :
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1) ∨
    (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1 ∧ a5 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2 ∧ a5 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 2) := by
  by_cases c1 : a1 = 2
  · subst c1; exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega, by omega⟩)
  · by_cases c2 : a2 = 2
    · subst c2; exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl, by omega, by omega, by omega⟩))
    · by_cases c3 : a3 = 2
      · subst c3; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, by omega, by omega⟩)))
      · by_cases c4 : a4 = 2
        · subst c4; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, rfl, by omega⟩))))
        · by_cases c5 : a5 = 2
          · subst c5; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, rfl⟩))))
          · exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩

/- ### Part 2: Proper-divisor interval coverage on 3213 = 27 * 7 * 17 and lifting -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | h :: t => if iv.1 ≤ h.1 then iv :: h :: t else h :: insertIv iv t

private def coalesceGo (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [cur]
  | h :: t =>
    if h.1 ≤ cur.2 + 1 then
      coalesceGo (cur.1, max cur.2 h.2) t
    else
      cur :: coalesceGo h t

private def coalesce : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | h :: t => coalesceGo h t

private def stepIvs (x : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coalesce (ivs.foldl (fun acc iv => insertIv (iv.1 + x, iv.2 + x) acc) ivs)

private def buildIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs x (buildIvs xs)

private def coversInterval (L : List ℕ) (lo hi : ℕ) : Bool :=
  (buildIvs L).any (fun iv => decide (iv.1 ≤ lo ∧ hi ≤ iv.2))

private def ValidIvs (L : List ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t

private lemma validIvs_insertIv {L : List ℕ} {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t)
    (hvalid : ValidIvs L ivs) :
    ValidIvs L (insertIv iv ivs) := by
  induction ivs with
  | nil =>
    intro a ha t ht1 ht2
    simp only [insertIv, List.mem_singleton] at ha
    subst ha; exact hiv t ht1 ht2
  | cons h tl ih =>
    intro a ha t ht1 ht2
    unfold insertIv at ha
    split_ifs at ha with hle
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hiv t ht1 ht2
      · exact hvalid a ha' t ht1 ht2
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hvalid a (by simp) t ht1 ht2
      · exact ih (fun b hb => hvalid b (by simp [hb])) a ha' t ht1 ht2

private lemma validIvs_coalesceGo {L : List ℕ} :
    ∀ (ivs : List (ℕ × ℕ)) (cur : ℕ × ℕ),
      (∀ t, cur.1 ≤ t → t ≤ cur.2 → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t) →
      ValidIvs L ivs →
      ValidIvs L (coalesceGo cur ivs)
  | [], cur, hcur, _ => by
    intro a ha t ht1 ht2
    simp only [coalesceGo, List.mem_singleton] at ha
    subst ha; exact hcur t ht1 ht2
  | b :: tl, cur, hcur, hvalid => by
    unfold coalesceGo
    split_ifs with hov
    · refine validIvs_coalesceGo tl (cur.1, max cur.2 b.2) ?_ (fun c hc => hvalid c (by simp [hc]))
      intro t ht1 ht2
      by_cases h1 : t ≤ cur.2
      · exact hcur t ht1 h1
      · have ht_lo : b.1 ≤ t := by omega
        have ht_hi : t ≤ b.2 := by have := max_def cur.2 b.2; omega
        exact hvalid b (by simp) t ht_lo ht_hi
    · intro a ha t ht1 ht2
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hcur t ht1 ht2
      · exact validIvs_coalesceGo tl b (hvalid b (by simp))
          (fun c hc => hvalid c (by simp [hc])) a ha' t ht1 ht2

private lemma validIvs_coalesce {L : List ℕ} {ivs : List (ℕ × ℕ)} (h : ValidIvs L ivs) :
    ValidIvs L (coalesce ivs) := by
  cases ivs with
  | nil => intro a ha; simp [coalesce] at ha
  | cons hd tl =>
    exact validIvs_coalesceGo tl hd (h hd (by simp)) (fun c hc => h c (by simp [hc]))

private lemma validIvs_buildIvs : ∀ (L : List ℕ), ValidIvs L (buildIvs L)
  | [] => by
    intro a ha t ht1 ht2
    simp only [buildIvs, List.mem_singleton] at ha
    subst ha; exact ⟨[], List.Sublist.slnil, by simp; omega⟩
  | x :: xs => by
    have ih := validIvs_buildIvs xs
    have hlift : ∀ (l : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)),
        ValidIvs xs l → ValidIvs (x :: xs) acc →
        ValidIvs (x :: xs) (l.foldl (fun a iv => insertIv (iv.1 + x, iv.2 + x) a) acc) := by
      intro l
      induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons iv tl ihl =>
        intro acc hl hacc
        refine ihl _ (fun c hc => hl c (by simp [hc])) (validIvs_insertIv ?_ hacc)
        intro t ht1 ht2
        obtain ⟨S, hSsub, hSsum⟩ := hl iv (by simp) (t - x) (by omega) (by omega)
        exact ⟨x :: S, List.Sublist.cons_cons x hSsub, by simp only [List.sum_cons]; omega⟩
    have hacc0 : ValidIvs (x :: xs) (buildIvs xs) := by
      intro iv hiv t ht1 ht2
      obtain ⟨S, hSsub, hSsum⟩ := ih iv hiv t ht1 ht2
      exact ⟨S, List.Sublist.cons x hSsub, hSsum⟩
    exact validIvs_coalesce (hlift (buildIvs xs) (buildIvs xs) ih hacc0)

private lemma finset_cover_of_coversInterval {L : List ℕ} {lo hi : ℕ}
    (hnd : L.Nodup) (hcov : coversInterval L lo hi = true) :
    ∀ t, lo ≤ t → t ≤ hi → ∃ T : Finset ℕ, T ⊆ L.toFinset ∧ ∑ d ∈ T, d = t := by
  unfold coversInterval at hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨iv, hiv_mem, hiv_ok⟩ := hcov
  rw [decide_eq_true_eq] at hiv_ok
  intro t ht1 ht2
  obtain ⟨S, hSsub, hSsum⟩ := validIvs_buildIvs L iv hiv_mem t (le_trans hiv_ok.1 ht1) (le_trans ht2 hiv_ok.2)
  refine ⟨S.toFinset, fun x hx => List.mem_toFinset.mpr (hSsub.subset (List.mem_toFinset.mp hx)), ?_⟩
  rw [List.sum_toFinset _ (hnd.sublist hSsub)]; simpa using hSsum

private lemma properDivisors_subset_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  rcases Nat.mem_properDivisors.mp hd with ⟨hda, hda_lt⟩
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hda hab, lt_of_lt_of_le hda_lt (Nat.le_of_dvd hb hab)⟩

private lemma cover_mul_prime_pow_succ {m q L U : ℕ}
    (hm : 0 < m) (hq : 2 ≤ q) (hL : 1 ≤ L) (hndvd : ¬ q ∣ m)
    (hU_lo : L + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ (k : ℕ) (t : ℕ), L ≤ t → t ≤ U * q ^ (k + 1) →
      ∃ T ⊆ (m * q ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t
  | 0, t, ht1, ht2 => by
    have hmq_pos : 0 < m * q := Nat.mul_pos hm (by omega)
    have hsub_m : m.properDivisors ⊆ (m * q).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q, rfl⟩
    by_cases hle : t ≤ U
    · obtain ⟨T, hTm, hTsum⟩ := hcov t ht1 hle
      exact ⟨T, by simpa [pow_one] using Finset.Subset.trans hTm hsub_m, hTsum⟩
    · set b := (t - L) / q
      set r := L + (t - L) % q
      have hqb_add : q * b + r = t := by
        have h1 := Nat.div_add_mod (t - L) q
        dsimp only [b, r]; omega
      have hr_lo : L ≤ r := Nat.le_add_right L _
      have hr_lt : r < L + q := by
        dsimp only [r]; have := Nat.mod_lt (t - L) (by omega : 0 < q); omega
      have hr_hi : r ≤ U := by
        have : q ≤ q * L := Nat.le_mul_of_pos_right q hL
        omega
      have hb_lo : L ≤ b := by
        have : q * L ≤ q * b := by
          have : q * L ≤ t - L := by omega
          have h1 : t - L = q * b + (t - L) % q := by omega
          have h2 : (t - L) % q < q := Nat.mod_lt (t - L) (by omega)
          have h3 : q * L < q * (b + 1) := by
            calc q * L ≤ t - L := this
              _ = q * b + (t - L) % q := h1
              _ < q * b + q := by omega
              _ = q * (b + 1) := by ring
          have hlt : L < b + 1 := Nat.lt_of_mul_lt_mul_left h3
          exact Nat.mul_le_mul_left q (by omega)
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hb_hi : b ≤ U := by
        have hlt : q * b ≤ q * U := by
          have ht2' : t ≤ U * q := by simpa [pow_one] using ht2
          calc q * b ≤ t := by omega
            _ ≤ U * q := ht2'
            _ = q * U := mul_comm U q
        exact Nat.le_of_mul_le_mul_left hlt (by omega)
      obtain ⟨T1, hT1m, hT1sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := hcov b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m * q).properDivisors := Finset.Subset.trans hT1m hsub_m
      have hT2'_sub : T2' ⊆ (m * q).properDivisors := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
        have hdm : d * q ∣ m := (Nat.mem_properDivisors.mp (hT1m hy1)).1
        exact hndvd (dvd_trans ⟨d, mul_comm d q⟩ hdm)
      have hT2'_sum : ∑ y ∈ T2', y = q * b := by
        dsimp only [T2']
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', by simpa [pow_one] using Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega
  | k + 1, t, ht1, ht2 => by
    have ih := cover_mul_prime_pow_succ hm hq hL hndvd hU_lo hcov k
    have hqpow_pos : 0 < q ^ (k + 1) := pow_pos (by omega) (k + 1)
    have hmq_pos : 0 < m * q ^ (k + 2) := Nat.mul_pos hm (pow_pos (by omega) (k + 2))
    have hsub_m : m.properDivisors ⊆ (m * q ^ (k + 2)).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q ^ (k + 2), rfl⟩
    have hsub_prev : (m * q ^ (k + 1)).properDivisors ⊆ (m * q ^ (k + 2)).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q, by rw [pow_succ]; ring⟩
    by_cases hle : t ≤ U * q ^ (k + 1)
    · obtain ⟨T, hTm, hTsum⟩ := ih t ht1 hle
      exact ⟨T, Finset.Subset.trans hTm hsub_prev, hTsum⟩
    · set b := (t - L) / q
      set r := L + (t - L) % q
      have hqb_add : q * b + r = t := by
        have h1 := Nat.div_add_mod (t - L) q
        dsimp only [b, r]; omega
      have hr_lo : L ≤ r := Nat.le_add_right L _
      have hr_lt : r < L + q := by
        dsimp only [r]; have := Nat.mod_lt (t - L) (by omega : 0 < q); omega
      have hr_hi : r ≤ U := by
        have : q ≤ q * L := Nat.le_mul_of_pos_right q hL
        omega
      have hb_lo : L ≤ b := by
        have hUq_ge : U ≤ U * q ^ (k + 1) := Nat.le_mul_of_pos_right U hqpow_pos
        have h1 : q * L ≤ t - L := by omega
        have h2 : t - L = q * b + (t - L) % q := by omega
        have h3 : (t - L) % q < q := Nat.mod_lt (t - L) (by omega)
        have h4 : q * L < q * (b + 1) := by
          calc q * L ≤ t - L := h1
            _ = q * b + (t - L) % q := h2
            _ < q * b + q := by omega
            _ = q * (b + 1) := by ring
        have := Nat.lt_of_mul_lt_mul_left h4
        omega
      have hb_hi : b ≤ U * q ^ (k + 1) := by
        have hlt : q * b ≤ q * (U * q ^ (k + 1)) := by
          calc q * b ≤ t := by omega
            _ ≤ U * q ^ (k + 2) := ht2
            _ = q * (U * q ^ (k + 1)) := by rw [pow_succ]; ring
        exact Nat.le_of_mul_le_mul_left hlt (by omega)
      obtain ⟨T1, hT1m, hT1sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := ih b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m * q ^ (k + 2)).properDivisors := Finset.Subset.trans hT1m hsub_m
      have hT2'_sub : T2' ⊆ (m * q ^ (k + 2)).properDivisors := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
        have hmul_eq : m * q ^ (k + 1) * q = m * q ^ (k + 2) := by rw [pow_succ]; ring
        rw [← hmul_eq]
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
        have hdm : d * q ∣ m := (Nat.mem_properDivisors.mp (hT1m hy1)).1
        exact hndvd (dvd_trans ⟨d, mul_comm d q⟩ hdm)
      have hT2'_sum : ∑ y ∈ T2', y = q * b := by
        dsimp only [T2']
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega

private lemma cover_mul_prime_pow {m q e L U : ℕ}
    (hm : 0 < m) (hq : 2 ≤ q) (he : 1 ≤ e) (hL : 1 ≤ L) (hndvd : ¬ q ∣ m)
    (hU_lo : L + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ U * q ^ e → ∃ T ⊆ (m * q ^ e).properDivisors, ∑ d ∈ T, d = t := by
  have heq : e = (e - 1) + 1 := by omega
  rw [heq]
  exact cover_mul_prime_pow_succ hm hq hL hndvd hU_lo hcov (e - 1)

private lemma cover_mul_res {q B_base Rmax L m U : ℕ} (f : ℕ → Finset ℕ)
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : L * q + Rmax ≤ U)
    (hspec : ∀ r < q,
      (∀ d ∈ f r, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      (∑ d ∈ f r, d) ≤ Rmax ∧ (∑ d ∈ f r, d) % q = r)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ U * q → ∃ T ⊆ (m * q).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle : t ≤ U
  · obtain ⟨T, hT, hsum⟩ := hcov t ht1 hle
    exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd (Nat.mul_pos hm hq) ⟨q, rfl⟩), hsum⟩
  · set T1 := f (t % q)
    set u := ∑ d ∈ T1, d
    have hs := hspec (t % q) (Nat.mod_lt t hq)
    have hu_le : u ≤ Rmax := hs.2.1
    have hu_mod : u % q = t % q := hs.2.2
    have htu_dvd : q ∣ t - u := by
      have : (t - u) % q = 0 := by
        have h1 : (t - u) + u = t := by omega
        have h2 : ((t - u) % q + t % q) % q = t % q := by
          calc ((t - u) % q + t % q) % q = ((t - u) % q + u % q) % q := by rw [hu_mod]
            _ = ((t - u) + u) % q := (Nat.add_mod _ _ _).symm
            _ = t % q := by rw [h1]
        have ha : (t - u) % q < q := Nat.mod_lt _ hq
        have hb : t % q < q := Nat.mod_lt _ hq
        by_cases hge : q ≤ (t - u) % q + t % q
        · have hlt' : (t - u) % q + t % q - q < q := by omega
          have heq' : ((t - u) % q + t % q) % q = (t - u) % q + t % q - q := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt']
          rw [heq'] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      exact Nat.dvd_of_mod_eq_zero this
    set b := (t - u) / q
    have hqb : q * b = t - u := Nat.mul_div_cancel' htu_dvd
    have hb_lo : L ≤ b := by
      have : q * L ≤ q * b := by
        have hmul : q * L = L * q := mul_comm q L
        omega
      exact Nat.le_of_mul_le_mul_left this hq
    have hb_hi : b ≤ U := by
      have : q * b ≤ q * U := by rw [hqb, mul_comm]; exact le_trans (Nat.sub_le t u) ht2
      exact Nat.le_of_mul_le_mul_left this hq
    obtain ⟨T2, hT2m, hT2sum⟩ := hcov b hb_lo hb_hi
    let T2' := T2.image (· * q)
    have hT1_sub : T1 ⊆ (m * q).properDivisors := by
      intro d hd
      have hspec_d := hs.1 d hd
      have hdm : d ∣ m := dvd_trans hspec_d.1 hB
      have hB_le_m : B_base ≤ m := Nat.le_of_dvd hm hB
      have hdm_lt : d < m * q := lt_of_lt_of_le (lt_of_lt_of_le hspec_d.2.1 hB_le_m)
        (Nat.le_mul_of_pos_right m hq)
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm q, hdm_lt⟩
    have hT2'_sub : T2' ⊆ (m * q).properDivisors := by
      intro y hy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
      rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt hq⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
      exact (hs.1 (d * q) hy1).2.2 ⟨d, mul_comm d q⟩
    have hT2'_sum : ∑ y ∈ T2', y = q * b := by
      dsimp only [T2']
      rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right hq h)]
      rw [← Finset.sum_mul, hT2sum, mul_comm]
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT2'_sum]; omega

private lemma cover_mul_res_pow {q B_base Rmax L m U : ℕ} (f : ℕ → Finset ℕ)
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : L * q + Rmax ≤ U)
    (hspec : ∀ r < q,
      (∀ d ∈ f r, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      (∑ d ∈ f r, d) ≤ Rmax ∧ (∑ d ∈ f r, d) % q = r)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, L ≤ t → t ≤ U * q ^ k → ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cover_mul_res_pow f hq hm hB hU hspec hcov k
    have hmk_pos : 0 < m * q ^ k := Nat.mul_pos hm (pow_pos hq k)
    have hB_mk : B_base ∣ m * q ^ k := dvd_mul_of_dvd_left hB _
    have hUk : L * q + Rmax ≤ U * q ^ k :=
      le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hq k))
    have hstep := cover_mul_res f hq hmk_pos hB_mk hUk hspec ih
    intro t ht1 ht2
    have hmul_m : m * q ^ k * q = m * q ^ (k + 1) := by rw [pow_succ]; ring
    have hmul_U : U * q ^ k * q = U * q ^ (k + 1) := by rw [pow_succ]; ring
    rw [← hmul_m]
    exact hstep t ht1 (by rw [hmul_U]; exact ht2)


private lemma mem_1_8 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 8) :
    e ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_7 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 7) :
    e ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_5 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 5) :
    e ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_2_5 {e : ℕ} (h1 : 2 ≤ e) (h2 : e ≤ 5) :
    e ∈ ([2, 3, 4, 5] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma p1_ge_79 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h75 : 75 ≤ p) : 79 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 37 ∨ k = 38 := by omega
  rcases hk with rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime (2 * 37 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 38 + 1)) hp

private lemma p2_ge_83 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h81 : 81 ≤ p) : 83 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 40 := by omega
  subst hk; exact (by norm_num : ¬ Nat.Prime (2 * 40 + 1)) hp

private lemma delta_eq_30_of_mod12_lt50 {n S k4 k3s k3n kn : ℕ}
    (hAb : 2 * n < S) (hlt50 : S - 2 * n < 50)
    (hk4 : S = 4 * k4) (hk3s : S = 3 * k3s) (hk3n : n = 3 * k3n) (hkn : n = 2 * kn + 1)
    (hne6 : S - 2 * n ≠ 6) (hne18 : S - 2 * n ≠ 18) (hne42 : S - 2 * n ≠ 42) :
    S - 2 * n = 30 := by omega

private lemma sigmaPE_ge_pow (p : ℕ) : ∀ e : ℕ, p ^ e ≤ sigmaPE p e
  | 0 => by simp [sigmaPE]
  | k + 1 => by
    have ih := sigmaPE_ge_pow p k
    simp only [sigmaPE, pow_succ]
    have hmul : p ^ k * p ≤ sigmaPE p k * p := Nat.mul_le_mul_right p ih
    omega

private lemma sigmaPE_ge_pow_add_one {p e : ℕ} (he : 1 ≤ e) : p ^ e + 1 ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    have ih := sigmaPE_ge_pow p k
    simp only [sigmaPE, pow_succ]
    have hmul : p ^ k * p ≤ sigmaPE p k * p := Nat.mul_le_mul_right p ih
    omega

/- ### Part 2b: Base interval [50, 76015] on 85215 = 3 * 5 * 13 * 19 * 23 and residue lifts -/

private def seed85215 : List ℕ := [
  65, 57, 39, 23, 19, 15, 13, 5, 3, 1
]

private def rem85215 : List ℕ := [
  69, 95, 115, 195, 247, 285, 299, 345, 437, 741, 897, 1235,
  1311, 1495, 2185, 3705, 4485, 5681, 6555, 17043, 28405
]

private def checkGreedyExtend (seen : List ℕ) (L U : ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest =>
    !seen.elem d && decide (d ≤ U - L + 1) && checkGreedyExtend (d :: seen) L (U + d) rest

private lemma seed85215_nodup : seed85215.Nodup := by decide
private lemma seed85215_cov : coversInterval seed85215 50 190 = true := by decide +kernel
private lemma rem85215_greedy : checkGreedyExtend seed85215 50 190 rem85215 = true := by decide +kernel
private lemma all85215_prop :
    (rem85215 ++ seed85215).all (fun d => decide (85215 % d = 0 ∧ d < 85215)) = true := by
  decide +kernel
private lemma rem85215_sum : rem85215.sum = 75825 := by decide

private lemma coverList_seed :
    ∀ t, 50 ≤ t → t ≤ 190 → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ seed85215) ∧ ∑ x ∈ T, x = t := by
  intro t hL hU
  obtain ⟨T, hT, hsum⟩ := finset_cover_of_coversInterval seed85215_nodup seed85215_cov t hL hU
  exact ⟨T, fun x hx => List.mem_toFinset.mp (hT hx), hsum⟩

private lemma coverList_cons {xs : List ℕ} {d L U : ℕ}
    (hnd : d ∉ xs) (hd : d ≤ U - L + 1) (hLU : L ≤ U)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ xs) ∧ ∑ x ∈ T, x = t) :
    ∀ t, L ≤ t → t ≤ U + d → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ d :: xs) ∧ ∑ x ∈ T, x = t := by
  intro t hL hU
  by_cases hle : t ≤ U
  · obtain ⟨T, hT, hsum⟩ := hcov t hL hle
    exact ⟨T, fun x hx => List.mem_cons_of_mem d (hT x hx), hsum⟩
  · obtain ⟨T, hT, hsum⟩ := hcov (t - d) (by omega) (by omega)
    have hd_not : d ∉ T := fun hdT => hnd (hT d hdT)
    refine ⟨insert d T, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem d (hT x hx')
    · rw [Finset.sum_insert hd_not, hsum]; omega

private lemma coverList_greedy {L : ℕ} :
    ∀ (rem seen : List ℕ) (U : ℕ), L ≤ U →
      checkGreedyExtend seen L U rem = true →
      (∀ t, L ≤ t → t ≤ U → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ seen) ∧ ∑ x ∈ T, x = t) →
      ∀ t, L ≤ t → t ≤ U + rem.sum →
        ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ rem ++ seen) ∧ ∑ x ∈ T, x = t
  | [], seen, U, _, _, hcov => by
    simpa [List.sum_nil, List.nil_append] using hcov
  | d :: rest, seen, U, hLU, hchk, hcov => by
    unfold checkGreedyExtend at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hnot_elem, hd_le⟩, hrest⟩
    have hd_not : d ∉ seen := fun hmem => by
      have he : seen.elem d = true := List.elem_eq_true_of_mem hmem
      rw [he] at hnot_elem; exact Bool.noConfusion hnot_elem
    have hcov' := coverList_cons hd_not hd_le hLU hcov
    have ih := coverList_greedy rest (d :: seen) (U + d) (by omega) hrest hcov'
    intro t hL hU
    have hU' : t ≤ U + d + rest.sum := by simpa [List.sum_cons, Nat.add_assoc] using hU
    obtain ⟨T, hT, hsum⟩ := ih t hL hU'
    refine ⟨T, fun x hx => ?_, hsum⟩
    have hx' := hT x hx
    rw [List.mem_append] at hx' ⊢
    rcases hx' with hr | hs
    · exact Or.inl (List.mem_cons_of_mem d hr)
    · rcases List.mem_cons.mp hs with rfl | hs'
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr hs'


private lemma cover_85215_50_76015 :
    ∀ t, 50 ≤ t → t ≤ 76015 →
      ∃ T : Finset ℕ, T ⊆ (85215 : ℕ).properDivisors ∧ ∑ d ∈ T, d = t := by
  have h0 := coverList_seed
  have h1 := coverList_greedy rem85215 seed85215 190 (by decide) rem85215_greedy h0
  rw [rem85215_sum] at h1
  intro t hL hU
  obtain ⟨T, hT, hsum⟩ := h1 t hL (by omega)
  refine ⟨T, fun x hx => ?_, hsum⟩
  have hmem := hT x hx
  have hall := List.all_eq_true.mp all85215_prop x hmem
  rw [decide_eq_true_eq] at hall
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hall.1, hall.2⟩

private def res13F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {15}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {5}
  | 6 => {1, 5}
  | 7 => {5, 15}
  | 8 => {3, 5}
  | 9 => {1, 3, 5}
  | 10 => {3, 5, 15}
  | 11 => {1, 3, 5, 15}
  | 12 => {1, 5, 19}
  | _ => ∅

private lemma res13F_spec : ∀ r < 13,
    (∀ d ∈ res13F r, d ∣ 6555 ∧ d < 6555 ∧ ¬ 13 ∣ d) ∧
    (∑ d ∈ res13F r, d) ≤ 25 ∧ (∑ d ∈ res13F r, d) % 13 = r := by decide

private def res19F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {3, 5, 13}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {5}
  | 6 => {1, 5}
  | 7 => {3, 23}
  | 8 => {3, 5}
  | 9 => {1, 3, 5}
  | 10 => {1, 13, 15}
  | 11 => {1, 13, 15, 39}
  | 12 => {3, 13, 15}
  | 13 => {13}
  | 14 => {1, 13}
  | 15 => {15}
  | 16 => {3, 13}
  | 17 => {1, 3, 13}
  | 18 => {5, 13}
  | _ => ∅

private lemma res19F_spec : ∀ r < 19,
    (∀ d ∈ res19F r, d ∣ 4485 ∧ d < 4485 ∧ ¬ 19 ∣ d) ∧
    (∑ d ∈ res19F r, d) ≤ 68 ∧ (∑ d ∈ res19F r, d) % 19 = r := by decide

private def res23F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {1, 5, 19}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {5}
  | 6 => {1, 5}
  | 7 => {1, 5, 13, 15, 19}
  | 8 => {3, 5}
  | 9 => {1, 3, 5}
  | 10 => {5, 13, 15}
  | 11 => {1, 5, 13, 15}
  | 12 => {3, 13, 19}
  | 13 => {13}
  | 14 => {1, 13}
  | 15 => {15}
  | 16 => {3, 13}
  | 17 => {1, 3, 13}
  | 18 => {5, 13}
  | 19 => {1, 5, 13}
  | 20 => {5, 15}
  | 21 => {3, 5, 13}
  | 22 => {1, 3, 5, 13}
  | _ => ∅

private lemma res23F_spec : ∀ r < 23,
    (∀ d ∈ res23F r, d ∣ 3705 ∧ d < 3705 ∧ ¬ 23 ∣ d) ∧
    (∑ d ∈ res23F r, d) ≤ 53 ∧ (∑ d ∈ res23F r, d) % 23 = r := by decide

/- ### Part 3: Kernel certificate for p2 < 2000000 and Delta = 30 -/

private def primesP1 : List ℕ := [
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
  139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317
]

private def okP1 (p : ℕ) : Bool :=
  (p % 2 != 0) && (p % 3 != 0) && (p % 5 != 0) && (p % 7 != 0) &&
  (p % 11 != 0) && (p % 13 != 0) && (p % 17 != 0)

private def checkP1Complete : Bool :=
  (List.range' 79 250).all fun p => !okP1 p || primesP1.elem p

private def checkA2Range (M8 S8 hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p2 =>
    if hi < p2 || LIMIT ≤ M8 * p2 * p2 then true
    else
      let okHere :=
        ([2, 3, 4, 5] : List ℕ).all fun a2 =>
          LIMIT ≤ M8 * p2 ^ a2 || S8 * sigmaPE p2 a2 != 2 * (M8 * p2 ^ a2) + 30
      okHere && checkA2Range M8 S8 hi fuel (p2 + 1)

private def checkM8 (M7 S7 p1 a1 : ℕ) : Bool :=
  let M8 := M7 * p1 ^ a1
  if LIMIT ≤ M8 * (p1 + 2) then true
  else
    let S8 := S7 * sigmaPE p1 a1
    if 2 * M8 ≤ S8 then true
    else
      let den := 2 * M8 - S8
      if !(2 * M8 ≤ 2000000 * den) then false
      else if S8 % 13 == 0 || S8 % 19 == 0 || S8 % 23 == 0 || S8 % 41 == 0 || S8 % 73 == 0 then true
      else
        let okA2_1 :=
          if S8 ≤ 30 then true
          else
            let num := S8 - 30
            if num % den != 0 then true
            else
              let p2 := num / den
              p2 < p1 + 2 || LIMIT ≤ M8 * p2
        let lo := max (p1 + 2) (S8 / den + 1)
        let hi := lo * S8 / ((lo - 1) * den)
        okA2_1 && checkA2Range M8 S8 hi 5 lo

private def checkM7 (e13 e19 e23 e41 e73 : ℕ) : Bool :=
  let M7 := 15 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 41 ^ e41 * 73 ^ e73
  if LIMIT ≤ M7 * 79 * 83 then true
  else
    let S7 := 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 73 e73
    if 2 * M7 ≤ S7 then true
    else
      primesP1.all fun p1 =>
        ([1, 2, 3, 4, 5] : List ℕ).all fun a1 =>
          checkM8 M7 S7 p1 a1

private def checkAllM7 : Bool :=
  ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).all fun e13 =>
    ([1, 2, 3, 4, 5, 6, 7] : List ℕ).all fun e19 =>
      ([1, 2, 3, 4, 5, 6, 7] : List ℕ).all fun e23 =>
        ([1, 2, 3, 4, 5, 6] : List ℕ).all fun e41 =>
          ([1, 2, 3, 4, 5] : List ℕ).all fun e73 =>
            checkM7 e13 e19 e23 e41 e73

private lemma comp_p1 : checkP1Complete = true := by decide +kernel
private lemma ok_all_m7 : checkAllM7 = true := by decide +kernel

private lemma mem_primesP1 {p : ℕ} (hp : p.Prime) (h79 : 79 ≤ p) (hlt : p < 329) :
    p ∈ primesP1 := by
  have hcomp := comp_p1
  unfold checkP1Complete at hcomp
  rw [List.all_eq_true] at hcomp
  have hmem_r : p ∈ List.range' 79 250 := mem_range'_of_le h79 (by omega)
  have h := hcomp p hmem_r
  have hok : okP1 p = true := by
    unfold okP1
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨prime_mod_ne_zero_of_lt hp (by decide : 1 < 2) (by omega),
      prime_mod_ne_zero_of_lt hp (by decide : 1 < 3) (by omega)⟩,
      prime_mod_ne_zero_of_lt hp (by decide : 1 < 5) (by omega)⟩,
      prime_mod_ne_zero_of_lt hp (by decide : 1 < 7) (by omega)⟩,
      prime_mod_ne_zero_of_lt hp (by decide : 1 < 11) (by omega)⟩,
      prime_mod_ne_zero_of_lt hp (by decide : 1 < 13) (by omega)⟩,
      prime_mod_ne_zero_of_lt hp (by decide : 1 < 17) (by omega)⟩
  rw [hok] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact List.mem_of_elem_eq_true h

private lemma checkA2Range_sound {M8 S8 hi : ℕ} :
    ∀ (fuel cur : ℕ), checkA2Range M8 S8 hi fuel cur = true →
      ∀ {p2 a2 : ℕ}, cur ≤ p2 → p2 ≤ hi → 2 ≤ a2 → a2 ≤ 5 →
        M8 * p2 ^ a2 < LIMIT →
        S8 * sigmaPE p2 a2 = 2 * (M8 * p2 ^ a2) + 30 →
        False := by
  intro fuel
  induction fuel with
  | zero => intro cur hok; simp [checkA2Range] at hok
  | succ fuel ih =>
    intro cur hok p2 a2 hcur hhi ha2_lo ha2_hi hlim heq
    have hnot_hi : ¬ hi < cur := by omega
    have hnot_lim : ¬ LIMIT ≤ M8 * cur * cur := by
      have hsq : cur * cur ≤ p2 ^ a2 := by
        by_cases hp0 : p2 = 0
        · subst hp0
          have hc0 : cur = 0 := by omega
          subst hc0
          exact Nat.zero_le _
        · calc cur * cur = cur ^ 2 := by ring
            _ ≤ p2 ^ 2 := Nat.pow_le_pow_left hcur 2
            _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp0) ha2_lo
      have hle : M8 * cur * cur ≤ M8 * p2 ^ a2 := by
        calc M8 * cur * cur = M8 * (cur * cur) := by ring
          _ ≤ M8 * p2 ^ a2 := Nat.mul_le_mul_left M8 hsq
      omega
    unfold checkA2Range at hok
    rw [if_neg (by simp [hnot_hi, hnot_lim])] at hok
    dsimp only at hok
    rw [Bool.and_eq_true] at hok
    by_cases hpeq : p2 = cur
    · subst hpeq
      have hall := List.all_eq_true.mp hok.1 a2 (mem_2_5 ha2_lo ha2_hi)
      simp [Nat.not_le.mpr hlim, heq] at hall
    · exact ih (cur + 1) hok.2 (by omega) hhi ha2_lo ha2_hi hlim heq

private lemma checkM8_extract {M7 S7 p1 a1 : ℕ}
    (hok : checkM8 M7 S7 p1 a1 = true)
    (hlim : M7 * p1 ^ a1 * (p1 + 2) < LIMIT)
    (hdef : S7 * sigmaPE p1 a1 < 2 * (M7 * p1 ^ a1)) :
    2 * (M7 * p1 ^ a1) ≤ 2000000 * (2 * (M7 * p1 ^ a1) - S7 * sigmaPE p1 a1) ∧
    (S7 * sigmaPE p1 a1 % 13 ≠ 0 → S7 * sigmaPE p1 a1 % 19 ≠ 0 →
     S7 * sigmaPE p1 a1 % 23 ≠ 0 → S7 * sigmaPE p1 a1 % 41 ≠ 0 →
     S7 * sigmaPE p1 a1 % 73 ≠ 0 →
     ∀ {p2 a2 : ℕ}, p1 + 2 ≤ p2 → 83 ≤ p2 → 1 ≤ a2 → a2 ≤ 5 →
       M7 * p1 ^ a1 * p2 ^ a2 < LIMIT →
       S7 * sigmaPE p1 a1 * sigmaPE p2 a2 = 2 * (M7 * p1 ^ a1 * p2 ^ a2) + 30 →
       False) := by
  set M8 := M7 * p1 ^ a1
  set S8 := S7 * sigmaPE p1 a1
  set den := 2 * M8 - S8
  have hden_pos : 0 < den := by omega
  unfold checkM8 at hok
  dsimp only at hok
  rw [if_neg (Nat.not_le.mpr hlim), if_neg (Nat.not_le.mpr hdef)] at hok
  have hbound : 2 * M8 ≤ 2000000 * den := by
    by_contra hnb
    dsimp only [M8, S8, den] at hnb
    rw [if_pos (by simp [hnb])] at hok
    exact Bool.noConfusion hok
  refine ⟨hbound, ?_⟩
  have hbound' : 2 * (M7 * p1 ^ a1) ≤ 2000000 * (2 * (M7 * p1 ^ a1) - S7 * sigmaPE p1 a1) := hbound
  rw [if_neg (by simp [hbound'])] at hok
  intro h13 h19 h23 h41 h73 p2 a2 hp12 hp2_83 ha2_lo ha2_hi hlim_n heq_n
  dsimp only [S8] at h13 h19 h23 h41 h73
  have hmod_f : (S7 * sigmaPE p1 a1 % 13 == 0 || S7 * sigmaPE p1 a1 % 19 == 0 ||
      S7 * sigmaPE p1 a1 % 23 == 0 || S7 * sigmaPE p1 a1 % 41 == 0 ||
      S7 * sigmaPE p1 a1 % 73 == 0) = false := by
    simp [h13, h19, h23, h41, h73]
  rw [if_neg (by rw [hmod_f]; decide)] at hok
  rw [Bool.and_eq_true] at hok
  rcases hok with ⟨hok1, hok2⟩
  by_cases ha2_1 : a2 = 1
  · subst ha2_1
    simp only [pow_one, sigmaPE, one_mul] at hlim_n heq_n
    have hmul : den * p2 + 30 = S8 := by
      have h1 : den * p2 + S8 * p2 = 2 * M8 * p2 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      have h2 : S8 * p2 + S8 = 2 * M8 * p2 + 30 := by
        calc S8 * p2 + S8 = S8 * (p2 + 1) := by ring
          _ = 2 * (M8 * p2) + 30 := heq_n
          _ = 2 * M8 * p2 + 30 := by ring
      omega
    have hS8_gt : 30 < S8 := by
      have hpos : 0 < den * p2 := mul_pos hden_pos (by omega)
      omega
    have hnum_eq : S8 - 30 = den * p2 := by omega
    have hmod : (S8 - 30) % den = 0 := by rw [hnum_eq, Nat.mul_mod_right]
    have hdiv : (S8 - 30) / den = p2 := by rw [hnum_eq, Nat.mul_div_right p2 hden_pos]
    dsimp only [M8, S8, den] at hS8_gt hmod hdiv
    dsimp only [M8] at hlim_n
    rw [if_neg (Nat.not_le.mpr hS8_gt)] at hok1
    rw [if_neg (by simp [hmod])] at hok1
    rw [hdiv] at hok1
    simp [Nat.not_lt.mpr hp12, Nat.not_le.mpr hlim_n] at hok1
  · have ha2_ge2 : 2 ≤ a2 := by omega
    -- Show S8 / den + 1 <= p2 <= 83 * S8 / (82 * den)
    have hsig_split : sigmaPE p2 a2 = p2 ^ a2 + sigmaPE p2 (a2 - 1) := by
      cases a2 with
      | zero => omega
      | succ k => rw [sigmaPE_eq_sum, sigmaPE_eq_sum, Nat.add_sub_cancel, Finset.sum_range_succ, add_comm]
    have hpow_split : p2 ^ a2 = p2 * p2 ^ (a2 - 1) := by
      calc p2 ^ a2 = p2 ^ 1 * p2 ^ (a2 - 1) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        _ = p2 * p2 ^ (a2 - 1) := by ring
    have hbal : den * p2 ^ a2 + 30 = S8 * sigmaPE p2 (a2 - 1) := by
      have h1 : den * p2 ^ a2 + S8 * p2 ^ a2 = 2 * (M8 * p2 ^ a2) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]; ring
      have h2 : S8 * p2 ^ a2 + S8 * sigmaPE p2 (a2 - 1) = 2 * (M8 * p2 ^ a2) + 30 := by
        rw [← Nat.mul_add, ← hsig_split]; exact heq_n
      omega
    have hlo_div : S8 / den + 1 ≤ p2 := by
      by_cases hS8_big : 30 < S8
      · have hsig_ge : p2 ^ (a2 - 1) + 1 ≤ sigmaPE p2 (a2 - 1) := sigmaPE_ge_pow_add_one (by omega)
        have h1 : S8 * p2 ^ (a2 - 1) + S8 ≤ den * p2 ^ a2 + 30 := by
          calc S8 * p2 ^ (a2 - 1) + S8 = S8 * (p2 ^ (a2 - 1) + 1) := by ring
            _ ≤ S8 * sigmaPE p2 (a2 - 1) := Nat.mul_le_mul_left S8 hsig_ge
            _ = den * p2 ^ a2 + 30 := hbal.symm
        have h2 : S8 * p2 ^ (a2 - 1) < (den * p2) * p2 ^ (a2 - 1) := by
          rw [hpow_split] at h1
          have : den * (p2 * p2 ^ (a2 - 1)) = (den * p2) * p2 ^ (a2 - 1) := by ring
          omega
        have h3 : S8 < den * p2 := Nat.lt_of_mul_lt_mul_right h2
        have h4 : S8 / den < p2 := Nat.div_lt_of_lt_mul h3
        omega
      · have h1 : S8 / den ≤ 30 := le_trans (Nat.div_le_self S8 den) (by omega)
        omega
    set lo := max (p1 + 2) (S8 / den + 1)
    have hlo_ge2 : 2 ≤ lo := le_trans (by omega : 2 ≤ p1 + 2) (le_max_left _ _)
    have hlo_le_p2 : lo ≤ p2 := max_le hp12 hlo_div
    have hhi_div : p2 ≤ lo * S8 / ((lo - 1) * den) := by
      have hsig_lt : sigmaPE p2 (a2 - 1) * (lo - 1) < lo * p2 ^ (a2 - 1) := by
        have h := sigmaPE_lt_inf_ge p2 lo hlo_ge2 hlo_le_p2 (a2 - 1)
        simpa [mul_comm] using h
      have h1 : (lo - 1) * (den * p2 ^ a2) < lo * S8 * p2 ^ (a2 - 1) := by
        have hS8_pos : 0 < S8 := by
          by_contra h0; have : S8 = 0 := by omega
          rw [this] at hbal; omega
        calc (lo - 1) * (den * p2 ^ a2)
            < (lo - 1) * (den * p2 ^ a2 + 30) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          _ = (lo - 1) * (S8 * sigmaPE p2 (a2 - 1)) := by rw [hbal]
          _ = S8 * (sigmaPE p2 (a2 - 1) * (lo - 1)) := by ring
          _ < S8 * (lo * p2 ^ (a2 - 1)) := Nat.mul_lt_mul_of_pos_left hsig_lt hS8_pos
          _ = lo * S8 * p2 ^ (a2 - 1) := by ring
      have h2 : ((lo - 1) * den * p2) * p2 ^ (a2 - 1) < (lo * S8) * p2 ^ (a2 - 1) := by
        rw [hpow_split] at h1
        have : (lo - 1) * (den * (p2 * p2 ^ (a2 - 1))) = ((lo - 1) * den * p2) * p2 ^ (a2 - 1) := by ring
        omega
      have h3 : (lo - 1) * den * p2 < lo * S8 := Nat.lt_of_mul_lt_mul_right h2
      exact Nat.le_div_iff_mul_le (mul_pos (by omega) hden_pos) |>.mpr (by rw [mul_comm]; exact le_of_lt h3)
    exact checkA2Range_sound 5 lo hok2 hlo_le_p2
      hhi_div ha2_ge2 ha2_hi hlim_n heq_n

/- ### Part 4: Main proof of registered H1 -/

private lemma h1_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hallp, hpw⟩
  dsimp only
  intro hn_lt hweird hdef
  rcases hxs with _ | ⟨hs0, hxs⟩
  rcases hxs with _ | ⟨hs1, hxs⟩
  rcases hxs with _ | ⟨hs2, hxs⟩
  rcases hxs with _ | ⟨hs3, hxs⟩
  rcases hxs with _ | ⟨hs4, hxs⟩
  rcases hxs with _ | ⟨hs5, hxs⟩
  rcases hxs with _ | ⟨hs6, hxs⟩
  cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y3, ys⟩
  · rename_i x0 x1 x2 x3 x4 x5 x6
    rcases x0 with ⟨q0, e0⟩; rcases x1 with ⟨q1, e1⟩; rcases x2 with ⟨q2, e13⟩
    rcases x3 with ⟨q3, e19⟩; rcases x4 with ⟨q4, e23⟩; rcases x5 with ⟨q5, e41⟩
    rcases x6 with ⟨q6, e73⟩
    rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩
    dsimp only at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hys
    rcases hs0 with ⟨_, rfl, _, he0eq⟩
    rcases hs1 with ⟨_, rfl, _, he1eq⟩
    rcases hs2 with ⟨_, rfl, he13, _⟩
    rcases hs3 with ⟨_, rfl, he19, _⟩
    rcases hs4 with ⟨_, rfl, he23, _⟩
    rcases hs5 with ⟨_, rfl, he41, _⟩
    rcases hs6 with ⟨_, rfl, he73, _⟩
    have he0 : e0 = 1 := (he0eq rfl).symm
    have he1 : e1 = 1 := (he1eq rfl).symm
    subst he0; subst he1
    rcases hys with ⟨hp1_75, _, hp1_p, ho1, ha1, hp12, _, hp2_p, ho2, ha2, _⟩
    have hp1_79 : 79 ≤ p1 := p1_ge_79 hp1_p ho1 hp1_75
    have hp2_83 : 83 ≤ p2 := p2_ge_83 hp2_p ho2 (by omega)
    set n := (([(3, 1), (5, 1), (13, e13), (19, e19), (23, e23), (41, e41), (73, e73)] ++
      [(p1, a1), (p2, a2)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    set M7 := 15 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 41 ^ e41 * 73 ^ e73
    set S7 := 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 73 e73
    set M8 := M7 * p1 ^ a1
    set S8 := S7 * sigmaPE p1 a1
    set S := S8 * sigmaPE p2 a2
    have hn_eq : n = M8 * p2 ^ a2 := by
      dsimp only [n, M8, M7]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring
    have hS_eq : ∑ d ∈ n.divisors, d = S := by
      dsimp only [n, S, S8, S7]
      rw [sum_divisors_pair_list _ hpw hallp]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, sigmaPE]; ring
    have hn_pos : 0 < n := by
      rw [hn_eq]; dsimp only [M8, M7]
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by decide)
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _)
    have hAb : 2 * n < S := by
      have h1 := hweird.1; unfold Nat.Abundant at h1
      have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
        have hh : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
          rw [Nat.insert_self_properDivisors hn_pos.ne']
        rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      omega
    -- Deficiency of M7 and M8 = n / p2^a2
    have hdef_M7 : S7 < 2 * M7 := by
      let L7 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, e13), (19, e19), (23, e23), (41, e41), (73, e73)]
      have hL7_pw : L7.Pairwise (fun a b => a.1 < b.1) := by simp [L7]
      have hL7_p : ∀ x ∈ L7, x.1.Prime := by
        intro x hx; simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
      let m7 := (L7.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
      have hm7_eq : m7 = M7 := by
        dsimp only [m7, L7, M7]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
      have hm7_pos : 0 < m7 := by
        rw [hm7_eq]; dsimp only [M7]
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by decide) (pow_pos (by decide) _))
          (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _)
      have htail_gt1 : 1 < p1 ^ a1 * p2 ^ a2 := by
        have h1 : 1 < p1 ^ a1 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha1) p1)
        have h2 : 1 ≤ p2 ^ a2 := Nat.one_le_pow _ _ hp2_p.pos
        exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ h2)
      have hm7_lt : m7 < n := by
        have : n = m7 * (p1 ^ a1 * p2 ^ a2) := by rw [hn_eq, hm7_eq]; dsimp only [M8]; ring
        rw [this]; exact lt_mul_of_one_lt_right hm7_pos htail_gt1
      have hm7_dvd : m7 ∣ n := ⟨p1 ^ a1 * p2 ^ a2, by rw [hn_eq, hm7_eq]; dsimp only [M8]; ring⟩
      have hm7_def := hdef m7 (Nat.mem_properDivisors.mpr ⟨hm7_dvd, hm7_lt⟩)
      unfold Nat.Deficient at hm7_def
      have hsplit : ∑ d ∈ m7.divisors, d = (∑ d ∈ m7.properDivisors, d) + m7 := by
        have hh : ∑ d ∈ m7.divisors, d = ∑ d ∈ insert m7 m7.properDivisors, d := by
          rw [Nat.insert_self_properDivisors hm7_pos.ne']
        rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      have hsig7 : ∑ d ∈ m7.divisors, d = S7 := by
        rw [sum_divisors_pair_list L7 hL7_pw hL7_p]
        dsimp only [L7, S7]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
      rw [← hm7_eq, ← hsig7]; omega
    have hdef_M8 : S8 < 2 * M8 := by
      let L8 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, e13), (19, e19), (23, e23), (41, e41), (73, e73), (p1, a1)]
      have hL8_pw : L8.Pairwise (fun a b => a.1 < b.1) := by
        simp only [L8, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
        repeat' constructor <;> omega
      have hL8_p : ∀ x ∈ L8, x.1.Prime := by
        intro x hx; simp only [L8, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · exact hp1_p
      let m8 := (L8.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
      have hm8_eq : m8 = M8 := by
        dsimp only [m8, L8, M8, M7]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
      have hm8_pos : 0 < m8 := by
        rw [hm8_eq]; dsimp only [M8, M7]
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by decide) (pow_pos (by decide) _))
          (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
          (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)
      have hm8_lt : m8 < n := by
        have hp2_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha2) p2)
        rw [hn_eq, ← hm8_eq]; exact lt_mul_of_one_lt_right hm8_pos hp2_gt1
      have hm8_dvd : m8 ∣ n := ⟨p2 ^ a2, by rw [hn_eq, hm8_eq]⟩
      have hm8_def := hdef m8 (Nat.mem_properDivisors.mpr ⟨hm8_dvd, hm8_lt⟩)
      unfold Nat.Deficient at hm8_def
      have hsplit : ∑ d ∈ m8.divisors, d = (∑ d ∈ m8.properDivisors, d) + m8 := by
        have hh : ∑ d ∈ m8.divisors, d = ∑ d ∈ insert m8 m8.properDivisors, d := by
          rw [Nat.insert_self_properDivisors hm8_pos.ne']
        rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      have hsig8 : ∑ d ∈ m8.divisors, d = S8 := by
        rw [sum_divisors_pair_list L8 hL8_pw hL8_p]
        dsimp only [L8, S8, S7]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
      rw [← hm8_eq, ← hsig8]; omega
    -- Infinite-exponent abundancy bound gives p1 < 329
    have hp1_lt_329 : p1 < 329 := by
      have h13 := sigmaPE_lt_inf (by decide : 2 ≤ 13) e13
      have h19 := sigmaPE_lt_inf (by decide : 2 ≤ 19) e19
      have h23 := sigmaPE_lt_inf (by decide : 2 ≤ 23) e23
      have h41 := sigmaPE_lt_inf (by decide : 2 ≤ 41) e41
      have h73 := sigmaPE_lt_inf (by decide : 2 ≤ 73) e73
      have hp1_s := sigmaPE_lt_inf (by omega : 2 ≤ p1) a1
      have hp2_s := sigmaPE_lt_inf_ge p2 p1 (by omega) (by omega) a2
      have hprod_lt : S * (12 * 18 * 22 * 40 * 72 * (p1 - 1) * (p1 - 1)) * 15 <
          (24 * 13 * 19 * 23 * 41 * 73 * p1 * p1) * n := by
        have hpos_f : ∀ {a b c d : ℕ}, a < b → c < d → a * c < b * d :=
          fun hab hcd => Nat.mul_lt_mul'' hab hcd
        have h123 := hpos_f (hpos_f h13 h19) (hpos_f h23 (hpos_f h41 h73))
        have hp12_lt := hpos_f hp1_s hp2_s
        have hall := hpos_f h123 hp12_lt
        have hscaled := Nat.mul_lt_mul_of_pos_left hall (by decide : 0 < 24 * 15)
        have hL : 24 * 15 * (sigmaPE 13 e13 * (13 - 1) * (sigmaPE 19 e19 * (19 - 1)) *
            (sigmaPE 23 e23 * (23 - 1) * (sigmaPE 41 e41 * (41 - 1) * (sigmaPE 73 e73 * (73 - 1)))) *
            (sigmaPE p1 a1 * (p1 - 1) * (sigmaPE p2 a2 * (p1 - 1)))) =
            S * (12 * 18 * 22 * 40 * 72 * (p1 - 1) * (p1 - 1)) * 15 := by
          dsimp only [S, S8, S7]; ring
        have hR : 24 * 15 * (13 ^ e13 * 13 * (19 ^ e19 * 19) *
            (23 ^ e23 * 23 * (41 ^ e41 * 41 * (73 ^ e73 * 73))) *
            (p1 ^ a1 * p1 * (p2 ^ a2 * p1))) =
            (24 * 13 * 19 * 23 * 41 * 73 * p1 * p1) * n := by
          rw [hn_eq]; dsimp only [M8, M7]; ring
        rw [hL, hR] at hscaled; exact hscaled
      have h2n_lt : (2 * 15 * 12 * 18 * 22 * 40 * 72 * (p1 - 1) * (p1 - 1)) * n <
          (24 * 13 * 19 * 23 * 41 * 73 * p1 * p1) * n := by
        have h1 : (2 * n) * (12 * 18 * 22 * 40 * 72 * (p1 - 1) * (p1 - 1)) * 15 <
            S * (12 * 18 * 22 * 40 * 72 * (p1 - 1) * (p1 - 1)) * 15 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hAb
            (mul_pos (mul_pos (by decide) (by omega)) (by omega))) (by decide)
        have heqL : (2 * n) * (12 * 18 * 22 * 40 * 72 * (p1 - 1) * (p1 - 1)) * 15 =
            (2 * 15 * 12 * 18 * 22 * 40 * 72 * (p1 - 1) * (p1 - 1)) * n := by ring
        rw [heqL] at h1; exact lt_trans h1 hprod_lt
      have hcoef := Nat.lt_of_mul_lt_mul_right h2n_lt
      by_contra hge; push Not at hge
      have hbig : 24 * 13 * 19 * 23 * 41 * 73 * p1 * p1 ≤
          2 * 15 * 12 * 18 * 22 * 40 * 72 * (p1 - 1) * (p1 - 1) := by
        set u := p1 - 1
        have hp1_eq : p1 = u + 1 := by omega
        have hu_ge : 328 ≤ u := by omega
        rw [hp1_eq]; nlinarith only [hu_ge]
      omega
    -- Outer exponent bounds from n < 10^21
    have hp1_pow : 79 ≤ p1 ^ a1 := le_trans hp1_79 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha1) p1)
    have hp2_pow : 83 ≤ p2 ^ a2 := le_trans hp2_83 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha2) p2)
    have hM7_lt : M7 * 79 * 83 < LIMIT := by
      have hle : M7 * 79 * 83 ≤ n := by
        rw [hn_eq]; dsimp only [M8]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 hp1_pow) hp2_pow
      exact lt_of_le_of_lt hle hn_lt
    have hM8_lt : M8 * (p1 + 2) < LIMIT := by
      have hle : M8 * (p1 + 2) ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul_left M8 (le_trans hp12 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha2) p2))
      exact lt_of_le_of_lt hle hn_lt
    have he13_le : e13 ≤ 8 := by
      by_contra h; push Not at h
      have hle : 15 * 13 ^ 9 * 19 * 23 * 41 * 73 * 79 * 83 ≤ M7 * 79 * 83 := by
        dsimp only [M7]
        exact Nat.mul_le_mul_right 83 (Nat.mul_le_mul_right 79 (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_right (by decide) h))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he41) 41))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he73) 73)))
      have hbig : LIMIT ≤ 15 * 13 ^ 9 * 19 * 23 * 41 * 73 * 79 * 83 := by norm_num [LIMIT]
      linarith only [hM7_lt, hle, hbig]
    have he19_le : e19 ≤ 7 := by
      by_contra h; push Not at h
      have hle : 15 * 13 * 19 ^ 8 * 23 * 41 * 73 * 79 * 83 ≤ M7 * 79 * 83 := by
        dsimp only [M7]
        exact Nat.mul_le_mul_right 83 (Nat.mul_le_mul_right 79 (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13))
            (Nat.pow_le_pow_right (by decide) h))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he41) 41))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he73) 73)))
      have hbig : LIMIT ≤ 15 * 13 * 19 ^ 8 * 23 * 41 * 73 * 79 * 83 := by norm_num [LIMIT]
      linarith only [hM7_lt, hle, hbig]
    have he23_le : e23 ≤ 7 := by
      by_contra h; push Not at h
      have hle : 15 * 13 * 19 * 23 ^ 8 * 41 * 73 * 79 * 83 ≤ M7 * 79 * 83 := by
        dsimp only [M7]
        exact Nat.mul_le_mul_right 83 (Nat.mul_le_mul_right 79 (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19))
            (Nat.pow_le_pow_right (by decide) h))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he41) 41))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he73) 73)))
      have hbig : LIMIT ≤ 15 * 13 * 19 * 23 ^ 8 * 41 * 73 * 79 * 83 := by norm_num [LIMIT]
      linarith only [hM7_lt, hle, hbig]
    have he41_le : e41 ≤ 6 := by
      by_contra h; push Not at h
      have hle : 15 * 13 * 19 * 23 * 41 ^ 7 * 73 * 79 * 83 ≤ M7 * 79 * 83 := by
        dsimp only [M7]
        exact Nat.mul_le_mul_right 83 (Nat.mul_le_mul_right 79 (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23))
            (Nat.pow_le_pow_right (by decide) h))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he73) 73)))
      have hbig : LIMIT ≤ 15 * 13 * 19 * 23 * 41 ^ 7 * 73 * 79 * 83 := by norm_num [LIMIT]
      linarith only [hM7_lt, hle, hbig]
    have he73_le : e73 ≤ 5 := by
      by_contra h; push Not at h
      have hle : 15 * 13 * 19 * 23 * 41 * 73 ^ 6 * 79 * 83 ≤ M7 * 79 * 83 := by
        dsimp only [M7]
        exact Nat.mul_le_mul_right 83 (Nat.mul_le_mul_right 79 (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he41) 41))
            (Nat.pow_le_pow_right (by decide) h)))
      have hbig : LIMIT ≤ 15 * 13 * 19 * 23 * 41 * 73 ^ 6 * 79 * 83 := by norm_num [LIMIT]
      linarith only [hM7_lt, hle, hbig]
    have hM7_ge : M7_0 ≤ M7 := by
      dsimp only [M7_0, M7]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 15 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13))
        (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19))
        (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23))
        (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he41) 41))
        (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he73) 73)
    have ha1_le : a1 ≤ 5 := by
      by_contra h; push Not at h
      have hle : M7_0 * 79 ^ 6 * 83 ≤ n := by
        rw [hn_eq]; dsimp only [M8]
        have h1 : 79 ^ 6 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_left hp1_79 6) (Nat.pow_le_pow_right (by omega) h)
        exact Nat.mul_le_mul (Nat.mul_le_mul hM7_ge h1) hp2_pow
      have hbig : 10 ^ 21 ≤ M7_0 * 79 ^ 6 * 83 := by norm_num [M7_0]
      linarith only [hn_lt, hle, hbig]
    have ha2_le : a2 ≤ 5 := by
      by_contra h; push Not at h
      have hle : M7_0 * 79 * 83 ^ 6 ≤ n := by
        rw [hn_eq]; dsimp only [M8]
        have h2 : 83 ^ 6 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_left hp2_83 6) (Nat.pow_le_pow_right (by omega) h)
        exact Nat.mul_le_mul (Nat.mul_le_mul hM7_ge hp1_pow) h2
      have hbig : 10 ^ 21 ≤ M7_0 * 79 * 83 ^ 6 := by norm_num [M7_0]
      linarith only [hn_lt, hle, hbig]
    -- Extract kernel certificate for (M7, S7, p1, a1)
    have hokM8 : checkM8 M7 S7 p1 a1 = true := by
      have hall := ok_all_m7
      unfold checkAllM7 at hall
      have h1 := List.all_eq_true.mp hall e13 (mem_1_8 he13 he13_le)
      have h2 := List.all_eq_true.mp h1 e19 (mem_1_7 he19 he19_le)
      have h3 := List.all_eq_true.mp h2 e23 (mem_1_7 he23 he23_le)
      have h4 := List.all_eq_true.mp h3 e41 (mem_1_6 he41 he41_le)
      have h5 := List.all_eq_true.mp h4 e73 (mem_1_5 he73 he73_le)
      unfold checkM7 at h5
      dsimp only at h5
      rw [if_neg (Nat.not_le.mpr hM7_lt), if_neg (Nat.not_le.mpr hdef_M7)] at h5
      have h6 := List.all_eq_true.mp h5 p1 (mem_primesP1 hp1_p hp1_79 hp1_lt_329)
      exact List.all_eq_true.mp h6 a1 (mem_1_5 ha1 ha1_le)
    obtain ⟨hp2_den_bound, hkill_d30⟩ := checkM8_extract hokM8 hM8_lt hdef_M8
    -- Deduce p2 < 2000000 from 2*M8 <= 2000000*(2*M8 - S8) and abundance
    have hp2_lt : p2 < 2000000 := by
      have hsig2 := sigmaPE_lt_inf (by omega : 2 ≤ p2) a2
      have h1 : 2 * M8 * (p2 - 1) * p2 ^ a2 < S8 * p2 * p2 ^ a2 := by
        calc 2 * M8 * (p2 - 1) * p2 ^ a2 = 2 * n * (p2 - 1) := by rw [hn_eq]; ring
          _ < S * (p2 - 1) := Nat.mul_lt_mul_of_pos_right hAb (by omega)
          _ = S8 * (sigmaPE p2 a2 * (p2 - 1)) := by dsimp only [S]; ring
          _ < S8 * (p2 ^ a2 * p2) := Nat.mul_lt_mul_of_pos_left hsig2
              (Nat.pos_of_ne_zero (fun h0 => by dsimp only [S] at hAb; rw [h0, zero_mul] at hAb; exact Nat.not_lt_zero _ hAb))
          _ = S8 * p2 * p2 ^ a2 := by ring
      have h2 : 2 * M8 * (p2 - 1) < S8 * p2 := Nat.lt_of_mul_lt_mul_right h1
      have h3 : (2 * M8 - S8) * p2 < 2 * M8 := by
        have hsub : (2 * M8 - S8) * p2 + S8 * p2 = 2 * M8 * p2 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef_M8)]
        have hmul : 2 * M8 * (p2 - 1) + 2 * M8 = 2 * M8 * p2 := by
          calc 2 * M8 * (p2 - 1) + 2 * M8 = 2 * M8 * ((p2 - 1) + 1) := by ring
            _ = 2 * M8 * p2 := by rw [Nat.sub_add_cancel (by omega)]
        omega
      have h4 : (2 * M8 - S8) * p2 < (2 * M8 - S8) * 2000000 := by
        have : 2000000 * (2 * M8 - S8) = (2 * M8 - S8) * 2000000 := mul_comm _ _
        omega
      exact Nat.lt_of_mul_lt_mul_left h4
    -- Deficiency of M8 gives 41 * Delta < n
    have h41Δ : 41 * (S - 2 * n) < n := by
      have hsig_p2 := sigmaPE_lt_inf (by omega : 2 ≤ p2) a2
      have h82 : 82 * sigmaPE p2 a2 < 83 * p2 ^ a2 := by
        have h1 : (p2 - 1) * sigmaPE p2 a2 < p2 * p2 ^ a2 := by
          rw [mul_comm (p2 - 1), mul_comm p2]; exact hsig_p2
        have h2 : 82 * (p2 * p2 ^ a2) ≤ (p2 - 1) * (83 * p2 ^ a2) := by
          have h3 : 82 * p2 ≤ (p2 - 1) * 83 := by omega
          calc 82 * (p2 * p2 ^ a2) = (82 * p2) * p2 ^ a2 := by ring
            _ ≤ ((p2 - 1) * 83) * p2 ^ a2 := Nat.mul_le_mul_right _ h3
            _ = (p2 - 1) * (83 * p2 ^ a2) := by ring
        have h3 : (p2 - 1) * (82 * sigmaPE p2 a2) < (p2 - 1) * (83 * p2 ^ a2) := by
          calc (p2 - 1) * (82 * sigmaPE p2 a2) = 82 * ((p2 - 1) * sigmaPE p2 a2) := by ring
            _ < 82 * (p2 * p2 ^ a2) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
            _ ≤ (p2 - 1) * (83 * p2 ^ a2) := h2
        exact Nat.lt_of_mul_lt_mul_left h3
      have hM8_pos : 0 < M8 := by
        dsimp only [M8, M7]
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by decide) (pow_pos (by decide) _))
          (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
          (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)
      have h41S : 41 * S < 83 * n := by
        have hstep1 : 41 * (S8 * sigmaPE p2 a2) ≤ M8 * (82 * sigmaPE p2 a2) := by
          calc 41 * (S8 * sigmaPE p2 a2) = S8 * (41 * sigmaPE p2 a2) := by ring
            _ ≤ (2 * M8) * (41 * sigmaPE p2 a2) := Nat.mul_le_mul_right _ (le_of_lt hdef_M8)
            _ = M8 * (82 * sigmaPE p2 a2) := by ring
        have hstep2 : M8 * (82 * sigmaPE p2 a2) < M8 * (83 * p2 ^ a2) :=
          Nat.mul_lt_mul_of_pos_left h82 hM8_pos
        dsimp only [S]; rw [hn_eq]
        calc 41 * (S8 * sigmaPE p2 a2) < M8 * (83 * p2 ^ a2) := lt_of_le_of_lt hstep1 hstep2
          _ = 83 * (M8 * p2 ^ a2) := by ring
      omega
    -- Chain interval lifts from 85215 = 3 * 5 * 13 * 19 * 23 to n
    have hM3_eq : 15 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 =
        85215 * 13 ^ (e13 - 1) * 19 ^ (e19 - 1) * 23 ^ (e23 - 1) := by
      have h13 : 13 ^ e13 = 13 * 13 ^ (e13 - 1) := by
        calc 13 ^ e13 = 13 ^ 1 * 13 ^ (e13 - 1) := by rw [← pow_add, Nat.add_sub_of_le he13]
          _ = 13 * 13 ^ (e13 - 1) := by ring
      have h19 : 19 ^ e19 = 19 * 19 ^ (e19 - 1) := by
        calc 19 ^ e19 = 19 ^ 1 * 19 ^ (e19 - 1) := by rw [← pow_add, Nat.add_sub_of_le he19]
          _ = 19 * 19 ^ (e19 - 1) := by ring
      have h23 : 23 ^ e23 = 23 * 23 ^ (e23 - 1) := by
        calc 23 ^ e23 = 23 ^ 1 * 23 ^ (e23 - 1) := by rw [← pow_add, Nat.add_sub_of_le he23]
          _ = 23 * 23 ^ (e23 - 1) := by ring
      rw [h13, h19, h23]; ring
    have hcov_m1 := cover_mul_res_pow res13F (by decide) (by decide : 0 < 85215)
      (by decide : 6555 ∣ 85215) (by decide : 50 * 13 + 25 ≤ 76015) res13F_spec cover_85215_50_76015 (e13 - 1)
    set m1 := 85215 * 13 ^ (e13 - 1)
    set U1 := 76015 * 13 ^ (e13 - 1)
    have hm1_pos : 0 < m1 := mul_pos (by decide) (pow_pos (by decide) _)
    have hU1_ge : 76015 ≤ U1 := Nat.le_mul_of_pos_right 76015 (pow_pos (by decide : 0 < 13) _)
    have hcov_m2 := cover_mul_res_pow res19F (by decide) hm1_pos
      (dvd_mul_of_dvd_left (by decide : 4485 ∣ 85215) _)
      (by linarith only [hU1_ge] : 50 * 19 + 68 ≤ U1) res19F_spec hcov_m1 (e19 - 1)
    set m2 := m1 * 19 ^ (e19 - 1)
    set U2 := U1 * 19 ^ (e19 - 1)
    have hm2_pos : 0 < m2 := mul_pos hm1_pos (pow_pos (by decide) _)
    have hU2_ge : 76015 ≤ U2 := le_trans hU1_ge (Nat.le_mul_of_pos_right U1 (pow_pos (by decide : 0 < 19) _))
    have hcov_m3 := cover_mul_res_pow res23F (by decide) hm2_pos
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3705 ∣ 85215) _) _)
      (by linarith only [hU2_ge] : 50 * 23 + 53 ≤ U2) res23F_spec hcov_m2 (e23 - 1)
    set m3 := m2 * 23 ^ (e23 - 1)
    set U3 := U2 * 23 ^ (e23 - 1)
    have hm3_pos : 0 < m3 := mul_pos hm2_pos (pow_pos (by decide) _)
    have hU3_ge : 76015 ≤ U3 := le_trans hU2_ge (Nat.le_mul_of_pos_right U2 (pow_pos (by decide : 0 < 23) _))
    have hndvd_m3 : ∀ {q : ℕ}, q.Prime → 23 < q → ¬ q ∣ m3 := by
      intro q hq hq23
      have h85215 : ¬ q ∣ 85215 := by
        have hfac : (85215 : ℕ) = 3 * 5 * 13 * 19 * 23 := by norm_num
        rw [hfac]
        exact prime_not_dvd_mul hq (prime_not_dvd_mul hq (prime_not_dvd_mul hq (prime_not_dvd_mul hq
          (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1))
          (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1)))
          (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1)))
          (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1)))
          (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1))
      exact prime_not_dvd_mul hq (prime_not_dvd_mul hq (prime_not_dvd_mul hq h85215
        (prime_not_dvd_pow_of_lt hq (by decide) (by omega)))
        (prime_not_dvd_pow_of_lt hq (by decide) (by omega)))
        (prime_not_dvd_pow_of_lt hq (by decide) (by omega))
    have hcov_m4 := cover_mul_prime_pow hm3_pos (by decide : 2 ≤ 41) he41 (by decide : 1 ≤ 50)
      (hndvd_m3 (by decide) (by decide)) (by linarith only [hU3_ge] : 50 + 41 * 50 ≤ U3 + 1) hcov_m3
    set m4 := m3 * 41 ^ e41
    set U4 := U3 * 41 ^ e41
    have hm4_pos : 0 < m4 := mul_pos hm3_pos (pow_pos (by decide) _)
    have hU4_ge : 76015 * 41 ≤ U4 :=
      Nat.mul_le_mul hU3_ge (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he41) 41)
    have hndvd73 : ¬ 73 ∣ m4 :=
      prime_not_dvd_mul (by decide) (hndvd_m3 (by decide) (by decide))
        (prime_not_dvd_pow_of_lt (by decide) (by decide) (by decide))
    have hcov_m5 := cover_mul_prime_pow hm4_pos (by decide : 2 ≤ 73) he73 (by decide : 1 ≤ 50)
      hndvd73 (by linarith only [hU4_ge] : 50 + 73 * 50 ≤ U4 + 1) hcov_m4
    set m5 := m4 * 73 ^ e73
    set U5 := U4 * 73 ^ e73
    have hm5_pos : 0 < m5 := mul_pos hm4_pos (pow_pos (by decide) _)
    have hU5_ge : 76015 * 41 * 73 ≤ U5 :=
      Nat.mul_le_mul hU4_ge (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he73) 73)
    have hndvd_p1 : ¬ p1 ∣ m5 :=
      prime_not_dvd_mul hp1_p (prime_not_dvd_mul hp1_p (hndvd_m3 hp1_p (by omega))
        (prime_not_dvd_pow_of_lt hp1_p (by decide) (by omega)))
        (prime_not_dvd_pow_of_lt hp1_p (by decide) (by omega))
    have hcov_m6 := cover_mul_prime_pow hm5_pos (by omega : 2 ≤ p1) ha1 (by decide : 1 ≤ 50)
      hndvd_p1 (by linarith only [hU5_ge, hp1_lt_329] : 50 + p1 * 50 ≤ U5 + 1) hcov_m5
    set m6 := m5 * p1 ^ a1
    set U6 := U5 * p1 ^ a1
    have hm6_pos : 0 < m6 := mul_pos hm5_pos (pow_pos hp1_p.pos _)
    have hU6_ge : 76015 * 41 * 73 * 79 ≤ U6 := Nat.mul_le_mul hU5_ge hp1_pow
    have hndvd_p2 : ¬ p2 ∣ m6 :=
      prime_not_dvd_mul hp2_p (prime_not_dvd_mul hp2_p (prime_not_dvd_mul hp2_p (hndvd_m3 hp2_p (by omega))
        (prime_not_dvd_pow_of_lt hp2_p (by decide) (by omega)))
        (prime_not_dvd_pow_of_lt hp2_p (by decide) (by omega)))
        (prime_not_dvd_pow_of_lt hp2_p hp1_p (by omega))
    have hcov_n := cover_mul_prime_pow hm6_pos (by omega : 2 ≤ p2) ha2 (by decide : 1 ≤ 50)
      hndvd_p2 (by linarith only [hU6_ge, hp2_lt] : 50 + p2 * 50 ≤ U6 + 1) hcov_m6
    have hm7_eq_n : m6 * p2 ^ a2 = n := by
      dsimp only [m6, m5, m4, m3, m2, m1]; rw [hn_eq]; dsimp only [M8, M7]; rw [hM3_eq]
    have hUn_eq : 85215 * (U6 * p2 ^ a2) = 76015 * n := by
      rw [← hm7_eq_n]; dsimp only [U6, U5, U4, U3, U2, U1, m6, m5, m4, m3, m2, m1]; ring
    have hΔ_lt50 : S - 2 * n < 50 := by
      by_contra hge50; push Not at hge50
      have hΔ_le_Un : S - 2 * n ≤ U6 * p2 ^ a2 := by
        have h1 : 85215 * (S - 2 * n) ≤ 85215 * (U6 * p2 ^ a2) := by
          rw [hUn_eq]; linarith only [h41Δ]
        exact Nat.le_of_mul_le_mul_left h1 (by decide)
      obtain ⟨T, hTsub, hTsum⟩ := hcov_n (S - 2 * n) hge50 hΔ_le_Un
      rw [hm7_eq_n] at hTsub
      exact hweird.2 (pseudoperfect_of_complement hn_pos (by rw [hS_eq]; exact hAb) hTsub (by rw [hS_eq]; exact hTsum))
    -- Exclude 6 = 1+5, 18 = 5+13, 42 = 1+3+15+23 on 85215 | n
    have h85215_dvd : 85215 ∣ n := by
      refine ⟨13 ^ (e13 - 1) * 19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 41 ^ e41 * 73 ^ e73 * p1 ^ a1 * p2 ^ a2, ?_⟩
      rw [hn_eq]; dsimp only [M8, M7]; rw [hM3_eq]; ring
    have hkill_T : ∀ (T : Finset ℕ), T ⊆ (85215 : ℕ).properDivisors → S - 2 * n ≠ ∑ d ∈ T, d := by
      intro T hT heq
      exact hweird.2 (pseudoperfect_of_complement hn_pos (by rw [hS_eq]; exact hAb)
        (Finset.Subset.trans hT (properDivisors_subset_of_dvd hn_pos h85215_dvd))
        (by rw [hS_eq, heq]))
    have hne6 : S - 2 * n ≠ 6 := by simpa using hkill_T {1, 5} (by decide)
    have hne18 : S - 2 * n ≠ 18 := by simpa using hkill_T {5, 13} (by decide)
    have hne42 : S - 2 * n ≠ 42 := by simpa using hkill_T {1, 3, 15, 23} (by decide)
    have h4S : ∃ k4, S = 4 * k4 :=
      ⟨6 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 73 e73 *
        sigmaPE p1 a1 * sigmaPE p2 a2, by dsimp only [S, S8, S7]; ring⟩
    have h3S : ∃ k3s, S = 3 * k3s :=
      ⟨8 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 73 e73 *
        sigmaPE p1 a1 * sigmaPE p2 a2, by dsimp only [S, S8, S7]; ring⟩
    have h3n : ∃ k3n, n = 3 * k3n :=
      ⟨5 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 41 ^ e41 * 73 ^ e73 * p1 ^ a1 * p2 ^ a2,
        by rw [hn_eq]; dsimp only [M8, M7]; ring⟩
    have hodd_n : Odd n := by
      rw [hn_eq]; dsimp only [M8, M7]
      exact (((((((by decide : Odd 15).mul (Odd.pow (by decide : Odd 13))).mul
        (Odd.pow (by decide : Odd 19))).mul (Odd.pow (by decide : Odd 23))).mul
        (Odd.pow (by decide : Odd 41))).mul (Odd.pow (by decide : Odd 73))).mul
        (Odd.pow ho1)).mul (Odd.pow ho2)
    rcases h4S with ⟨k4, hk4⟩
    rcases h3S with ⟨k3s, hk3s⟩
    rcases h3n with ⟨k3n, hk3n⟩
    rcases hodd_n with ⟨kn, hkn⟩
    have hΔ30 : S - 2 * n = 30 := delta_eq_30_of_mod12_lt50 hAb hΔ_lt50 hk4 hk3s hk3n hkn hne6 hne18 hne42
    have hS30 : S = 2 * n + 30 := eq_add_of_sub_eq_of_lt hAb hΔ30
    -- None of 13, 19, 23, 41, 73 divide S8
    have hS8_dvd : S8 ∣ S := ⟨sigmaPE p2 a2, rfl⟩
    have hnd_S8 : ∀ {q : ℕ}, q ∣ n → ¬ q ∣ 30 → S8 % q ≠ 0 := fun hqn hq30 hm =>
      not_dvd_S_of_eq hqn hS30 hq30 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS8_dvd)
    have h13_n : 13 ∣ n := by
      have hp : 13 ^ e13 = 13 * 13 ^ (e13 - 1) := by
        calc 13 ^ e13 = 13 ^ 1 * 13 ^ (e13 - 1) := by rw [← pow_add, Nat.add_sub_of_le he13]
          _ = 13 * 13 ^ (e13 - 1) := by ring
      exact ⟨15 * 13 ^ (e13 - 1) * 19 ^ e19 * 23 ^ e23 * 41 ^ e41 * 73 ^ e73 * p1 ^ a1 * p2 ^ a2,
        by rw [hn_eq]; dsimp only [M8, M7]; rw [hp]; ring⟩
    have h19_n : 19 ∣ n := by
      have hp : 19 ^ e19 = 19 * 19 ^ (e19 - 1) := by
        calc 19 ^ e19 = 19 ^ 1 * 19 ^ (e19 - 1) := by rw [← pow_add, Nat.add_sub_of_le he19]
          _ = 19 * 19 ^ (e19 - 1) := by ring
      exact ⟨15 * 13 ^ e13 * 19 ^ (e19 - 1) * 23 ^ e23 * 41 ^ e41 * 73 ^ e73 * p1 ^ a1 * p2 ^ a2,
        by rw [hn_eq]; dsimp only [M8, M7]; rw [hp]; ring⟩
    have h23_n : 23 ∣ n := by
      have hp : 23 ^ e23 = 23 * 23 ^ (e23 - 1) := by
        calc 23 ^ e23 = 23 ^ 1 * 23 ^ (e23 - 1) := by rw [← pow_add, Nat.add_sub_of_le he23]
          _ = 23 * 23 ^ (e23 - 1) := by ring
      exact ⟨15 * 13 ^ e13 * 19 ^ e19 * 23 ^ (e23 - 1) * 41 ^ e41 * 73 ^ e73 * p1 ^ a1 * p2 ^ a2,
        by rw [hn_eq]; dsimp only [M8, M7]; rw [hp]; ring⟩
    have h41_n : 41 ∣ n := by
      have hp : 41 ^ e41 = 41 * 41 ^ (e41 - 1) := by
        calc 41 ^ e41 = 41 ^ 1 * 41 ^ (e41 - 1) := by rw [← pow_add, Nat.add_sub_of_le he41]
          _ = 41 * 41 ^ (e41 - 1) := by ring
      exact ⟨15 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 41 ^ (e41 - 1) * 73 ^ e73 * p1 ^ a1 * p2 ^ a2,
        by rw [hn_eq]; dsimp only [M8, M7]; rw [hp]; ring⟩
    have h73_n : 73 ∣ n := by
      have hp : 73 ^ e73 = 73 * 73 ^ (e73 - 1) := by
        calc 73 ^ e73 = 73 ^ 1 * 73 ^ (e73 - 1) := by rw [← pow_add, Nat.add_sub_of_le he73]
          _ = 73 * 73 ^ (e73 - 1) := by ring
      exact ⟨15 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 41 ^ e41 * 73 ^ (e73 - 1) * p1 ^ a1 * p2 ^ a2,
        by rw [hn_eq]; dsimp only [M8, M7]; rw [hp]; ring⟩
    exact hkill_d30 (hnd_S8 h13_n (by decide)) (hnd_S8 h19_n (by decide))
      (hnd_S8 h23_n (by decide)) (hnd_S8 h41_n (by decide)) (hnd_S8 h73_n (by decide))
      hp12 hp2_83 ha2 ha2_le (by rw [← hn_eq]; exact hn_lt) (by rw [← hn_eq]; exact hS30)
  · simp at hlen

end Erdos470NinePrimeCut75H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 :=
  Erdos470NinePrimeCut75H1.h1_proof
