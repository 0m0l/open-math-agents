import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
Proof of H2 for Erdos problem 470 (odd weird numbers below 10^21):
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (59, 1, false)] 61 2 (10 ^ 21)

Attribution:
- Mathematical background: Erdos problem 470 on odd weird numbers; computational search strategy
  of Wenjie Fang (There is no odd weird number below 10^21, arXiv:2207.12906).
- Defining reduction: R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.
- Formalization: self-contained Lean 4 proof adapting the proper-divisor interval-lifting,
  greedy seed extension, residue-lifting, and kernel-certified small-excess search framework
  from earlier checked Erdos 470 proofs.

Proof outline:
1. Cutoff 61 gives 61 <= p1 and composite exclusion (63, 65) gives 67 <= p2. For every deficient M7 below 10^21 / (61*67),
   either size or abundancy forces p1 < 18691 (certified per M7 in checkM7).
2. Size cap n < 10^21 forces e13 <= 9, e19 <= 8, e23 <= 7, e31 <= 7, e59 <= 6, a1 <= 6, a2 <= 6.
   A kernel check over all admissible (e13, e19, e23, e31, e59, p1, a1) with M8 = n / p2^a2
   deficient certifies 113 <= 2 * M8 - S8 (giving 50 + 50 * p2 <= U6 + 1 directly).
3. On 85215 = 3 * 5 * 13 * 19 * 23, a 10-divisor seed covers [50, 190] and greedy extension
   across the remaining 21 proper divisors covers [50, 76015]. Residue lifts across 13^(e13 - 1),
   19^(e19 - 1), and 23^(e23 - 1) followed by prime-power lifts across 31^e31, 53^e59, p1^a1,
   and p2^a2 cover [50, U] with 85215 * U = 76015 * n > 85215 * Delta, eliminating Delta >= 50.
4. Since 4 | sigma(3) = 4 | S, Odd n, 3 | n, and 3 | sigma(5) = 6 | S, we have Delta = 6 (mod 12).
   Explicit proper-divisor subset sums 6 = 1 + 5, 18 = 5 + 13, and 42 = 1 + 3 + 15 + 23 on 85215
   leave only Delta = 30.
5. For Delta = 30, none of 13, 19, 23, 31, 59 divide S8. The same kernel certificate exhaustively
   eliminates both a2 = 1 and a2 in {2, 3, 4, 5} (using the sharp window
   lo <= p2 <= lo * S8 / ((lo - 1) * (2 * M8 - S8)) where lo = max (p1 + 2) (S8 / (2 * M8 - S8) + 1)).
-/

namespace Erdos470NinePrimeCut61H2

private def LIMIT : ℕ := 10 ^ 21
private def M7_0 : ℕ := 3 * 5 * 13 * 19 * 23 * 31 * 59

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


private lemma mem_1_9 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 9) :
    e ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_8 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 8) :
    e ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_7 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 7) :
    e ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_2_6 {e : ℕ} (h1 : 2 ≤ e) (h2 : e ≤ 6) :
    e ∈ ([2, 3, 4, 5, 6] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma p2_ge_67 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h63 : 63 ≤ p) : 67 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 31 ∨ k = 32 := by omega
  rcases hk with rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime (2 * 31 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 32 + 1)) hp

private lemma p1_ge_59 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h55 : 55 ≤ p) : 59 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 27 ∨ k = 28 := by omega
  rcases hk with rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime (2 * 27 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 28 + 1)) hp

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

/- ### Part 3: Linear prime cover and kernel certificate for 113 <= 2*M8 - S8 and Delta = 30 -/

private def primesP1_0 : List ℕ := [
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
  281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
  373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
  457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
  557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
  641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
  733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823,
  827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
  929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019,
  1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103,
  1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217,
  1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303,
  1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433,
  1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
  1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
  1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723,
  1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847,
  1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951,
  1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063,
  2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153,
  2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281,
  2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381,
  2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477,
  2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621,
  2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711,
  2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803,
  2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927,
  2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049,
  3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187,
  3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307,
  3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407,
  3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529,
  3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623,
  3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733,
  3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853,
  3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967,
  3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091,
  4093, 4099, 4111, 4127
]

private def primesP1_1 : List ℕ := [
  4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241,
  4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357,
  4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483,
  4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603,
  4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723,
  4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861,
  4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969,
  4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081,
  5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209,
  5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347,
  5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449,
  5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569,
  5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689,
  5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813,
  5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903,
  5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067,
  6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197,
  6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299,
  6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389,
  6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553,
  6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679,
  6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793,
  6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911,
  6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019,
  7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177,
  7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307,
  7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459,
  7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559,
  7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673,
  7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793,
  7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927,
  7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081,
  8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209,
  8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311,
  8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447,
  8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599,
  8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707,
  8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821,
  8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951,
  8963, 8969, 8971, 8999
]

private def primesP1_2 : List ℕ := [
  9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127,
  9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239,
  9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371,
  9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467,
  9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619,
  9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739,
  9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851,
  9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973,
  10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133,
  10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253,
  10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357,
  10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501,
  10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651,
  10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781,
  10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909,
  10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069,
  11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177,
  11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321,
  11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471,
  11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617,
  11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779,
  11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897,
  11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007,
  12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143,
  12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269,
  12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409,
  12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517,
  12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637,
  12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763,
  12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911,
  12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009,
  13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159,
  13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297,
  13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441,
  13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591,
  13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709,
  13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831,
  13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963,
  13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107,
  14143, 14149, 14153, 14159
]

private def primesP1_3 : List ℕ := [
  14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327,
  14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449,
  14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591,
  14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723,
  14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827,
  14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951,
  14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107,
  15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241,
  15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349,
  15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467,
  15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619,
  15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737,
  15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877,
  15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001,
  16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127,
  16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273,
  16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433,
  16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573,
  16603, 16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703,
  16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883,
  16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011,
  17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137,
  17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299,
  17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417,
  17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539,
  17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681,
  17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837,
  17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959,
  17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089,
  18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199, 18211, 18217,
  18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329,
  18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457,
  18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617,
  18637, 18661, 18671, 18679
]

private def primesP1 : List ℕ :=
  primesP1_0 ++ primesP1_1 ++ primesP1_2 ++ primesP1_3

private def smallPrimes136 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

private def hasSmallFactor (n : ℕ) : Bool :=
  smallPrimes136.any fun d => d < n && n % d == 0

private def checkP1Step : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, ps => some ps
  | fuel + 1, cur, ps =>
    match ps with
    | p :: rest =>
      if cur == p then checkP1Step fuel (cur + 1) rest
      else if hasSmallFactor cur then checkP1Step fuel (cur + 1) (p :: rest)
      else none
    | [] =>
      if hasSmallFactor cur then checkP1Step fuel (cur + 1) []
      else none

private def checkP1Blocks : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | b + 1, cur, ps =>
    match checkP1Step 90 cur ps with
    | none => false
    | some ps' => checkP1Blocks b (cur + 90) ps'

private def isSortedFrom (prev : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => if prev ≤ x then isSortedFrom x rest else false

private def checkA2Range (M8 S8 hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p2 =>
    if hi < p2 || LIMIT ≤ M8 * p2 * p2 then true
    else
      let okHere :=
        ([2, 3, 4, 5, 6] : List ℕ).all fun a2 =>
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
      if !(113 ≤ den) then false
      else if S8 % 13 == 0 || S8 % 19 == 0 || S8 % 23 == 0 || S8 % 31 == 0 || S8 % 59 == 0 then true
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

private def checkP1List (M7 S7 : ℕ) : List ℕ → Bool
  | [] => true
  | p1 :: rest =>
    if LIMIT ≤ M7 * p1 * (p1 + 2) || S7 * p1 * p1 ≤ 2 * M7 * (p1 - 1) * (p1 - 1) then true
    else if (([1, 2, 3, 4, 5, 6] : List ℕ).all fun a1 => checkM8 M7 S7 p1 a1) then
      checkP1List M7 S7 rest
    else false

private def checkM7 (e13 e19 e23 e31 e59 : ℕ) : Bool :=
  let M7 := 15 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59
  if LIMIT ≤ M7 * 61 * 67 then true
  else
    let S7 := 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59
    if 2 * M7 ≤ S7 then true
    else
      (LIMIT ≤ M7 * 18691 * 18693 || S7 * 18691 * 18691 ≤ 2 * M7 * 18690 * 18690) &&
      checkP1List M7 S7 primesP1

private def checkAllM7 : Bool :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).all fun e13 =>
    ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).all fun e19 =>
      ([1, 2, 3, 4, 5, 6, 7] : List ℕ).all fun e23 =>
        ([1, 2, 3, 4, 5, 6, 7] : List ℕ).all fun e31 =>
          ([1, 2, 3, 4, 5, 6] : List ℕ).all fun e59 =>
            checkM7 e13 e19 e23 e31 e59

private lemma comp_p1 : checkP1Blocks 207 61 primesP1 = true := by decide +kernel
private lemma sorted_p1 : isSortedFrom 61 primesP1 = true := by decide +kernel
private lemma ok_all_m7 : checkAllM7 = true := by decide +kernel

private lemma smallPrimes136_gt1 : ∀ d ∈ smallPrimes136, 1 < d := by decide

private lemma not_hasSmallFactor_of_prime {p : ℕ} (hp : p.Prime) :
    hasSmallFactor p = false := by
  cases h : hasSmallFactor p
  · rfl
  · exfalso
    unfold hasSmallFactor at h
    rw [List.any_eq_true] at h
    rcases h with ⟨d, hd_mem, hd_cond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_cond
    exact prime_mod_ne_zero_of_lt hp (smallPrimes136_gt1 d hd_mem) hd_cond.1 hd_cond.2

private lemma checkP1Step_sound :
    ∀ (fuel cur : ℕ) (ps ps' : List ℕ), checkP1Step fuel cur ps = some ps' →
      (∀ x ∈ ps', x ∈ ps) ∧
      (∀ {p : ℕ}, p.Prime → cur ≤ p → p < cur + fuel → p ∈ ps) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur ps ps' h
    simp only [checkP1Step, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hx => hx, fun _ hlo hhi => by omega⟩
  | succ fuel ih =>
    intro cur ps ps' h
    cases ps with
    | nil =>
      simp only [checkP1Step] at h
      by_cases hsf : hasSmallFactor cur = true
      · rw [if_pos hsf] at h
        obtain ⟨hsub, hcov⟩ := ih (cur + 1) [] ps' h
        refine ⟨hsub, ?_⟩
        intro p hp hlo hhi
        by_cases hpeq : p = cur
        · subst hpeq
          rw [not_hasSmallFactor_of_prime hp] at hsf
          exact Bool.noConfusion hsf
        · exact hcov hp (by omega) (by omega)
      · rw [if_neg hsf] at h; cases h
    | cons q rest =>
      simp only [checkP1Step] at h
      by_cases hcq : cur = q
      · rw [if_pos (by simp [hcq])] at h
        obtain ⟨hsub, hcov⟩ := ih (cur + 1) rest ps' h
        refine ⟨fun x hx => List.mem_cons_of_mem q (hsub x hx), ?_⟩
        intro p hp hlo hhi
        by_cases hpeq : p = cur
        · subst hpeq; subst hcq; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem q (hcov hp (by omega) (by omega))
      · rw [if_neg (by simp [hcq])] at h
        by_cases hsf : hasSmallFactor cur = true
        · rw [if_pos hsf] at h
          obtain ⟨hsub, hcov⟩ := ih (cur + 1) (q :: rest) ps' h
          refine ⟨hsub, ?_⟩
          intro p hp hlo hhi
          by_cases hpeq : p = cur
          · subst hpeq
            rw [not_hasSmallFactor_of_prime hp] at hsf
            exact Bool.noConfusion hsf
          · exact hcov hp (by omega) (by omega)
        · rw [if_neg hsf] at h; cases h

private lemma checkP1Blocks_sound :
    ∀ (b cur : ℕ) (ps : List ℕ), checkP1Blocks b cur ps = true →
      ∀ {p : ℕ}, p.Prime → cur ≤ p → p < cur + b * 90 → p ∈ ps := by
  intro b
  induction b with
  | zero => intro cur ps _ p _ hlo hhi; omega
  | succ b ih =>
    intro cur ps hok p hp hlo hhi
    unfold checkP1Blocks at hok
    cases hstep : checkP1Step 90 cur ps with
    | none => rw [hstep] at hok; exact Bool.noConfusion hok
    | some ps' =>
      rw [hstep] at hok
      obtain ⟨hsub, hcov⟩ := checkP1Step_sound 90 cur ps ps' hstep
      by_cases hlt : p < cur + 90
      · exact hcov hp hlo hlt
      · exact hsub p (ih (cur + 90) ps' hok hp (by omega) (by omega))

private lemma mem_primesP1 {p : ℕ} (hp : p.Prime) (h61 : 61 ≤ p) (hlt : p < 18691) :
    p ∈ primesP1 :=
  checkP1Blocks_sound 207 61 primesP1 comp_p1 hp h61 (by omega)

private lemma isSortedFrom_cons {prev a : ℕ} {rest : List ℕ}
    (h : isSortedFrom prev (a :: rest) = true) :
    prev ≤ a ∧ isSortedFrom a rest = true := by
  unfold isSortedFrom at h
  by_cases hle : prev ≤ a
  · rw [if_pos hle] at h; exact ⟨hle, h⟩
  · rw [if_neg hle] at h; exact Bool.noConfusion h

private lemma isSortedFrom_ge :
    ∀ (prev : ℕ) (L : List ℕ), isSortedFrom prev L = true → ∀ x ∈ L, prev ≤ x := by
  intro prev L
  induction L generalizing prev with
  | nil => intro _ _ hx; cases hx
  | cons a rest ih =>
    intro h x hx
    obtain ⟨hle, hrest⟩ := isSortedFrom_cons h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hle
    · exact le_trans hle (ih a hrest x hmem)

private lemma ab_ratio_mono {M7 S7 q p : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p)
    (hle : S7 * q * q ≤ 2 * M7 * (q - 1) * (q - 1)) :
    S7 * p * p ≤ 2 * M7 * (p - 1) * (p - 1) := by
  have hcross : (q - 1) * p ≤ (p - 1) * q := by
    have hq1 : 1 ≤ q := by omega
    have hp1 : 1 ≤ p := by omega
    zify [hq1, hp1]
    nlinarith only [hqp]
  have hsq : ((q - 1) * p) * ((q - 1) * p) ≤ ((p - 1) * q) * ((p - 1) * q) :=
    Nat.mul_le_mul hcross hcross
  have hmul : (S7 * p * p) * (q * q) ≤ (2 * M7 * (p - 1) * (p - 1)) * (q * q) := by
    calc (S7 * p * p) * (q * q)
        = (S7 * q * q) * (p * p) := by ring
      _ ≤ (2 * M7 * (q - 1) * (q - 1)) * (p * p) := Nat.mul_le_mul_right _ hle
      _ = 2 * M7 * (((q - 1) * p) * ((q - 1) * p)) := by ring
      _ ≤ 2 * M7 * (((p - 1) * q) * ((p - 1) * q)) := Nat.mul_le_mul_left _ hsq
      _ = (2 * M7 * (p - 1) * (p - 1)) * (q * q) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (mul_pos (by omega) (by omega))

private lemma checkP1List_sound {M7 S7 : ℕ} :
    ∀ (prev : ℕ) (L : List ℕ), 2 ≤ prev → isSortedFrom prev L = true →
      checkP1List M7 S7 L = true →
      ∀ {p1 : ℕ}, p1 ∈ L →
        M7 * p1 * (p1 + 2) < LIMIT →
        2 * M7 * (p1 - 1) * (p1 - 1) < S7 * p1 * p1 →
        ∀ {a1 : ℕ}, 1 ≤ a1 → a1 ≤ 6 → checkM8 M7 S7 p1 a1 = true := by
  intro prev L
  induction L generalizing prev with
  | nil => intro _ _ _ _ hp1; cases hp1
  | cons q rest ih =>
    intro hprev hsort hok p1 hp1 hlim hab a1 ha1_lo ha1_hi
    obtain ⟨hprev_q, hsort_rest⟩ := isSortedFrom_cons hsort
    have hq2 : 2 ≤ q := le_trans hprev hprev_q
    have hq_le : q ≤ p1 := by
      rcases List.mem_cons.mp hp1 with rfl | hmem
      · exact le_refl _
      · exact isSortedFrom_ge q rest hsort_rest p1 hmem
    have hnot_lim : ¬ LIMIT ≤ M7 * q * (q + 2) := by
      intro hle
      have hmono : M7 * q * (q + 2) ≤ M7 * p1 * (p1 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M7 hq_le) (by omega)
      omega
    have hnot_ab : ¬ S7 * q * q ≤ 2 * M7 * (q - 1) * (q - 1) := by
      intro hle
      have hmono := ab_ratio_mono hq2 hq_le hle
      omega
    unfold checkP1List at hok
    rw [if_neg (by simp [hnot_lim, hnot_ab])] at hok
    by_cases hall : (([1, 2, 3, 4, 5, 6] : List ℕ).all fun a1 => checkM8 M7 S7 q a1) = true
    · rw [if_pos hall] at hok
      rcases List.mem_cons.mp hp1 with rfl | hmem
      · exact List.all_eq_true.mp hall a1 (mem_1_6 ha1_lo ha1_hi)
      · exact ih q hq2 hsort_rest hok hmem hlim hab ha1_lo ha1_hi
    · rw [if_neg hall] at hok; exact Bool.noConfusion hok

private lemma checkA2Range_sound {M8 S8 hi : ℕ} :
    ∀ (fuel cur : ℕ), checkA2Range M8 S8 hi fuel cur = true →
      ∀ {p2 a2 : ℕ}, cur ≤ p2 → p2 ≤ hi → 2 ≤ a2 → a2 ≤ 6 →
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
      have hall := List.all_eq_true.mp hok.1 a2 (mem_2_6 ha2_lo ha2_hi)
      simp [Nat.not_le.mpr hlim, heq] at hall
    · exact ih (cur + 1) hok.2 (by omega) hhi ha2_lo ha2_hi hlim heq

private lemma checkM8_extract {M7 S7 p1 a1 : ℕ}
    (hok : checkM8 M7 S7 p1 a1 = true)
    (hlim : M7 * p1 ^ a1 * (p1 + 2) < LIMIT)
    (hdef : S7 * sigmaPE p1 a1 < 2 * (M7 * p1 ^ a1)) :
    113 ≤ 2 * (M7 * p1 ^ a1) - S7 * sigmaPE p1 a1 ∧
    (S7 * sigmaPE p1 a1 % 13 ≠ 0 → S7 * sigmaPE p1 a1 % 19 ≠ 0 →
     S7 * sigmaPE p1 a1 % 23 ≠ 0 → S7 * sigmaPE p1 a1 % 31 ≠ 0 →
     S7 * sigmaPE p1 a1 % 59 ≠ 0 →
     ∀ {p2 a2 : ℕ}, p1 + 2 ≤ p2 → 67 ≤ p2 → 1 ≤ a2 → a2 ≤ 6 →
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
  have hbound : 113 ≤ den := by
    by_contra hnb
    dsimp only [M8, S8, den] at hnb
    rw [if_pos (by simp [hnb])] at hok
    exact Bool.noConfusion hok
  refine ⟨hbound, ?_⟩
  have hbound' : 113 ≤ 2 * (M7 * p1 ^ a1) - S7 * sigmaPE p1 a1 := hbound
  rw [if_neg (by simp [hbound'])] at hok
  intro h13 h19 h23 h31 h59 p2 a2 hp12 hp2_67 ha2_lo ha2_hi hlim_n heq_n
  dsimp only [S8] at h13 h19 h23 h31 h59
  have hmod_f : (S7 * sigmaPE p1 a1 % 13 == 0 || S7 * sigmaPE p1 a1 % 19 == 0 ||
      S7 * sigmaPE p1 a1 % 23 == 0 || S7 * sigmaPE p1 a1 % 31 == 0 ||
      S7 * sigmaPE p1 a1 % 59 == 0) = false := by
    simp [h13, h19, h23, h31, h59]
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

/- ### Part 4: Main proof of registered H2 -/

private lemma h2_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
    rcases x3 with ⟨q3, e19⟩; rcases x4 with ⟨q4, e23⟩; rcases x5 with ⟨q5, e31⟩
    rcases x6 with ⟨q6, e59⟩
    rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩
    dsimp only at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hys
    rcases hs0 with ⟨_, rfl, _, he0eq⟩
    rcases hs1 with ⟨_, rfl, _, he1eq⟩
    rcases hs2 with ⟨_, rfl, he13, _⟩
    rcases hs3 with ⟨_, rfl, he19, _⟩
    rcases hs4 with ⟨_, rfl, he23, _⟩
    rcases hs5 with ⟨_, rfl, he31, _⟩
    rcases hs6 with ⟨_, rfl, he59, _⟩
    have he0 : e0 = 1 := (he0eq rfl).symm
    have he1 : e1 = 1 := (he1eq rfl).symm
    subst he0; subst he1
    rcases hys with ⟨hp1_61, _, hp1_p, ho1, ha1, hp12, _, hp2_p, ho2, ha2, _⟩
    have hp2_67 : 67 ≤ p2 := p2_ge_67 hp2_p ho2 (by omega)
    set n := (([(3, 1), (5, 1), (13, e13), (19, e19), (23, e23), (31, e31), (59, e59)] ++
      [(p1, a1), (p2, a2)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    set M7 := 15 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59
    set S7 := 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59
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
      let L7 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, e13), (19, e19), (23, e23), (31, e31), (59, e59)]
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
      let L8 : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, e13), (19, e19), (23, e23), (31, e31), (59, e59), (p1, a1)]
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
    -- Abundancy bound in terms of (M7, S7) and p1
    have hab_M7_p1 : 2 * M7 * (p1 - 1) * (p1 - 1) < S7 * p1 * p1 := by
      have hp1_s := sigmaPE_lt_inf (by omega : 2 ≤ p1) a1
      have hp2_s := sigmaPE_lt_inf_ge p2 p1 (by omega) (by omega) a2
      have hS7_pos : 0 < S7 := Nat.pos_of_ne_zero fun h0 => by
        dsimp only [S, S8] at hAb; rw [h0, zero_mul, zero_mul] at hAb; exact Nat.not_lt_zero _ hAb
      have hp12_lt : (sigmaPE p1 a1 * (p1 - 1)) * (sigmaPE p2 a2 * (p1 - 1)) <
          (p1 ^ a1 * p1) * (p2 ^ a2 * p1) := Nat.mul_lt_mul'' hp1_s hp2_s
      have h1 : (2 * M7 * (p1 - 1) * (p1 - 1)) * (p1 ^ a1 * p2 ^ a2) <
          (S7 * p1 * p1) * (p1 ^ a1 * p2 ^ a2) := by
        calc (2 * M7 * (p1 - 1) * (p1 - 1)) * (p1 ^ a1 * p2 ^ a2)
            = (2 * n) * ((p1 - 1) * (p1 - 1)) := by rw [hn_eq]; dsimp only [M8]; ring
          _ < S * ((p1 - 1) * (p1 - 1)) := Nat.mul_lt_mul_of_pos_right hAb (mul_pos (by omega) (by omega))
          _ = S7 * ((sigmaPE p1 a1 * (p1 - 1)) * (sigmaPE p2 a2 * (p1 - 1))) := by dsimp only [S, S8]; ring
          _ < S7 * ((p1 ^ a1 * p1) * (p2 ^ a2 * p1)) := Nat.mul_lt_mul_of_pos_left hp12_lt hS7_pos
          _ = (S7 * p1 * p1) * (p1 ^ a1 * p2 ^ a2) := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have hM7_p1_lt : M7 * p1 * (p1 + 2) < LIMIT := by
      have hle : M7 * p1 * (p1 + 2) ≤ n := by
        rw [hn_eq]; dsimp only [M8]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha1) p1))
          (le_trans hp12 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha2) p2))
      exact lt_of_le_of_lt hle hn_lt
    -- Outer exponent bounds from n < 10^21
    have hp1_pow : 61 ≤ p1 ^ a1 := le_trans hp1_61 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha1) p1)
    have hp2_pow : 67 ≤ p2 ^ a2 := le_trans hp2_67 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha2) p2)
    have hM7_lt : M7 * 61 * 67 < LIMIT := by
      have hle : M7 * 61 * 67 ≤ n := by
        rw [hn_eq]; dsimp only [M8]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 hp1_pow) hp2_pow
      exact lt_of_le_of_lt hle hn_lt
    have hM8_lt : M8 * (p1 + 2) < LIMIT := by
      have hle : M8 * (p1 + 2) ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul_left M8 (le_trans hp12 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha2) p2))
      exact lt_of_le_of_lt hle hn_lt
    have he13_le : e13 ≤ 9 := by
      by_contra h; push Not at h
      have hle : 15 * 13 ^ 10 * 19 * 23 * 31 * 59 * 61 * 67 ≤ M7 * 61 * 67 := by
        dsimp only [M7]
        exact Nat.mul_le_mul_right 67 (Nat.mul_le_mul_right 61 (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_right (by decide) h))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he31) 31))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he59) 59)))
      have hbig : LIMIT ≤ 15 * 13 ^ 10 * 19 * 23 * 31 * 59 * 61 * 67 := by norm_num [LIMIT]
      linarith only [hM7_lt, hle, hbig]
    have he19_le : e19 ≤ 8 := by
      by_contra h; push Not at h
      have hle : 15 * 13 * 19 ^ 9 * 23 * 31 * 59 * 61 * 67 ≤ M7 * 61 * 67 := by
        dsimp only [M7]
        exact Nat.mul_le_mul_right 67 (Nat.mul_le_mul_right 61 (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13))
            (Nat.pow_le_pow_right (by decide) h))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he31) 31))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he59) 59)))
      have hbig : LIMIT ≤ 15 * 13 * 19 ^ 9 * 23 * 31 * 59 * 61 * 67 := by norm_num [LIMIT]
      linarith only [hM7_lt, hle, hbig]
    have he23_le : e23 ≤ 7 := by
      by_contra h; push Not at h
      have hle : 15 * 13 * 19 * 23 ^ 8 * 31 * 59 * 61 * 67 ≤ M7 * 61 * 67 := by
        dsimp only [M7]
        exact Nat.mul_le_mul_right 67 (Nat.mul_le_mul_right 61 (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19))
            (Nat.pow_le_pow_right (by decide) h))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he31) 31))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he59) 59)))
      have hbig : LIMIT ≤ 15 * 13 * 19 * 23 ^ 8 * 31 * 59 * 61 * 67 := by norm_num [LIMIT]
      linarith only [hM7_lt, hle, hbig]
    have he31_le : e31 ≤ 7 := by
      by_contra h; push Not at h
      have hle : 15 * 13 * 19 * 23 * 31 ^ 8 * 59 * 61 * 67 ≤ M7 * 61 * 67 := by
        dsimp only [M7]
        exact Nat.mul_le_mul_right 67 (Nat.mul_le_mul_right 61 (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23))
            (Nat.pow_le_pow_right (by decide) h))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he59) 59)))
      have hbig : LIMIT ≤ 15 * 13 * 19 * 23 * 31 ^ 8 * 59 * 61 * 67 := by norm_num [LIMIT]
      linarith only [hM7_lt, hle, hbig]
    have he59_le : e59 ≤ 6 := by
      by_contra h; push Not at h
      have hle : 15 * 13 * 19 * 23 * 31 * 59 ^ 7 * 61 * 67 ≤ M7 * 61 * 67 := by
        dsimp only [M7]
        exact Nat.mul_le_mul_right 67 (Nat.mul_le_mul_right 61 (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23))
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he31) 31))
            (Nat.pow_le_pow_right (by decide) h)))
      have hbig : LIMIT ≤ 15 * 13 * 19 * 23 * 31 * 59 ^ 7 * 61 * 67 := by norm_num [LIMIT]
      linarith only [hM7_lt, hle, hbig]
    have hM7_ge : M7_0 ≤ M7 := by
      dsimp only [M7_0, M7]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 15 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13))
        (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19))
        (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23))
        (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he31) 31))
        (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he59) 59)
    have ha1_le : a1 ≤ 6 := by
      by_contra h; push Not at h
      have hle : M7_0 * 61 ^ 7 * 67 ≤ n := by
        rw [hn_eq]; dsimp only [M8]
        have h1 : 61 ^ 7 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_left hp1_61 7) (Nat.pow_le_pow_right (by omega) h)
        exact Nat.mul_le_mul (Nat.mul_le_mul hM7_ge h1) hp2_pow
      have hbig : 10 ^ 21 ≤ M7_0 * 61 ^ 7 * 67 := by norm_num [M7_0]
      linarith only [hn_lt, hle, hbig]
    have ha2_le : a2 ≤ 6 := by
      by_contra h; push Not at h
      have hle : M7_0 * 61 * 67 ^ 7 ≤ n := by
        rw [hn_eq]; dsimp only [M8]
        have h2 : 67 ^ 7 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_left hp2_67 7) (Nat.pow_le_pow_right (by omega) h)
        exact Nat.mul_le_mul (Nat.mul_le_mul hM7_ge hp1_pow) h2
      have hbig : 10 ^ 21 ≤ M7_0 * 61 * 67 ^ 7 := by norm_num [M7_0]
      linarith only [hn_lt, hle, hbig]
    -- Extract checkM7 guard (giving p1 < 18691) and checkM8 certificate for (M7, S7, p1, a1)
    have hM7_ok : (LIMIT ≤ M7 * 18691 * 18693 || S7 * 18691 * 18691 ≤ 2 * M7 * 18690 * 18690) = true ∧
        checkP1List M7 S7 primesP1 = true := by
      have hall := ok_all_m7
      unfold checkAllM7 at hall
      have h1 := List.all_eq_true.mp hall e13 (mem_1_9 he13 he13_le)
      have h2 := List.all_eq_true.mp h1 e19 (mem_1_8 he19 he19_le)
      have h3 := List.all_eq_true.mp h2 e23 (mem_1_7 he23 he23_le)
      have h4 := List.all_eq_true.mp h3 e31 (mem_1_7 he31 he31_le)
      have h5 := List.all_eq_true.mp h4 e59 (mem_1_6 he59 he59_le)
      unfold checkM7 at h5
      dsimp only at h5
      rw [if_neg (Nat.not_le.mpr hM7_lt), if_neg (Nat.not_le.mpr hdef_M7), Bool.and_eq_true] at h5
      exact h5
    have hp1_lt_18691 : p1 < 18691 := by
      by_contra hge; push Not at hge
      have hg := hM7_ok.1
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
      rcases hg with hsz | hab18691
      · have hmono : M7 * 18691 * 18693 ≤ M7 * p1 * (p1 + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left M7 hge) (by omega)
        omega
      · have hmono := ab_ratio_mono (by decide : 2 ≤ 18691) hge hab18691
        omega
    have hokM8 : checkM8 M7 S7 p1 a1 = true :=
      checkP1List_sound 61 primesP1 (by decide) sorted_p1 hM7_ok.2
        (mem_primesP1 hp1_p hp1_61 hp1_lt_18691) hM7_p1_lt hab_M7_p1 ha1 ha1_le
    obtain ⟨hden_ge_113, hkill_d30⟩ := checkM8_extract hokM8 hM8_lt hdef_M8
    -- Deduce 113 * p2 < 2 * M8 from 113 <= 2 * M8 - S8 and abundance
    have h113_p2 : 113 * p2 < 2 * M8 := by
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
      exact lt_of_le_of_lt (Nat.mul_le_mul_right p2 hden_ge_113) h3
    -- Deficiency of M8 and 67 <= p2 give 33 * Delta < n
    have h33Δ : 33 * (S - 2 * n) < n := by
      have hsig_p2 := sigmaPE_lt_inf (by omega : 2 ≤ p2) a2
      have h66 : 66 * sigmaPE p2 a2 < 67 * p2 ^ a2 := by
        have h1 : (p2 - 1) * sigmaPE p2 a2 < p2 * p2 ^ a2 := by
          rw [mul_comm (p2 - 1), mul_comm p2]; exact hsig_p2
        have h2 : 66 * (p2 * p2 ^ a2) ≤ (p2 - 1) * (67 * p2 ^ a2) := by
          have h3 : 66 * p2 ≤ (p2 - 1) * 67 := by omega
          calc 66 * (p2 * p2 ^ a2) = (66 * p2) * p2 ^ a2 := by ring
            _ ≤ ((p2 - 1) * 67) * p2 ^ a2 := Nat.mul_le_mul_right _ h3
            _ = (p2 - 1) * (67 * p2 ^ a2) := by ring
        have h3 : (p2 - 1) * (66 * sigmaPE p2 a2) < (p2 - 1) * (67 * p2 ^ a2) := by
          calc (p2 - 1) * (66 * sigmaPE p2 a2) = 66 * ((p2 - 1) * sigmaPE p2 a2) := by ring
            _ < 66 * (p2 * p2 ^ a2) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
            _ ≤ (p2 - 1) * (67 * p2 ^ a2) := h2
        exact Nat.lt_of_mul_lt_mul_left h3
      have hM8_pos : 0 < M8 := by
        dsimp only [M8, M7]
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by decide) (pow_pos (by decide) _))
          (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
          (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)
      have h33S : 33 * S < 67 * n := by
        have hstep1 : 33 * (S8 * sigmaPE p2 a2) ≤ M8 * (66 * sigmaPE p2 a2) := by
          calc 33 * (S8 * sigmaPE p2 a2) = S8 * (33 * sigmaPE p2 a2) := by ring
            _ ≤ (2 * M8) * (33 * sigmaPE p2 a2) := Nat.mul_le_mul_right _ (le_of_lt hdef_M8)
            _ = M8 * (66 * sigmaPE p2 a2) := by ring
        have hstep2 : M8 * (66 * sigmaPE p2 a2) < M8 * (67 * p2 ^ a2) :=
          Nat.mul_lt_mul_of_pos_left h66 hM8_pos
        dsimp only [S]; rw [hn_eq]
        calc 33 * (S8 * sigmaPE p2 a2) < M8 * (67 * p2 ^ a2) := lt_of_le_of_lt hstep1 hstep2
          _ = 67 * (M8 * p2 ^ a2) := by ring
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
    have hcov_m4 := cover_mul_prime_pow hm3_pos (by decide : 2 ≤ 31) he31 (by decide : 1 ≤ 50)
      (hndvd_m3 (by decide) (by decide)) (by linarith only [hU3_ge] : 50 + 31 * 50 ≤ U3 + 1) hcov_m3
    set m4 := m3 * 31 ^ e31
    set U4 := U3 * 31 ^ e31
    have hm4_pos : 0 < m4 := mul_pos hm3_pos (pow_pos (by decide) _)
    have hU4_ge : 76015 * 31 ≤ U4 :=
      Nat.mul_le_mul hU3_ge (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he31) 31)
    have hndvd59 : ¬ 59 ∣ m4 :=
      prime_not_dvd_mul (by decide) (hndvd_m3 (by decide) (by decide))
        (prime_not_dvd_pow_of_lt (by decide) (by decide) (by decide))
    have hcov_m5 := cover_mul_prime_pow hm4_pos (by decide : 2 ≤ 59) he59 (by decide : 1 ≤ 50)
      hndvd59 (by linarith only [hU4_ge] : 50 + 59 * 50 ≤ U4 + 1) hcov_m4
    set m5 := m4 * 59 ^ e59
    set U5 := U4 * 59 ^ e59
    have hm5_pos : 0 < m5 := mul_pos hm4_pos (pow_pos (by decide) _)
    have hU5_ge : 76015 * 31 * 59 ≤ U5 :=
      Nat.mul_le_mul hU4_ge (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he59) 59)
    have hndvd_p1 : ¬ p1 ∣ m5 :=
      prime_not_dvd_mul hp1_p (prime_not_dvd_mul hp1_p (hndvd_m3 hp1_p (by omega))
        (prime_not_dvd_pow_of_lt hp1_p (by decide) (by omega)))
        (prime_not_dvd_pow_of_lt hp1_p (by decide) (by omega))
    have hcov_m6 := cover_mul_prime_pow hm5_pos (by omega : 2 ≤ p1) ha1 (by decide : 1 ≤ 50)
      hndvd_p1 (by linarith only [hU5_ge, hp1_lt_18691] : 50 + p1 * 50 ≤ U5 + 1) hcov_m5
    set m6 := m5 * p1 ^ a1
    set U6 := U5 * p1 ^ a1
    have hm6_pos : 0 < m6 := mul_pos hm5_pos (pow_pos hp1_p.pos _)
    have hU6_eq : 85215 * U6 = 76015 * M8 := by
      dsimp only [U6, U5, U4, U3, U2, U1, M8, M7]
      rw [hM3_eq]; ring
    have hM8_ge : M7_0 * 61 ≤ M8 := Nat.mul_le_mul hM7_ge hp1_pow
    have hp2_lift_bound : 50 + p2 * 50 ≤ U6 + 1 := by
      have hbig : 113 * 85215 * (50 + p2 * 50) ≤ 113 * 85215 * U6 := by
        have hmul : 113 * 85215 * (50 + p2 * 50) = 113 * 85215 * 50 + 4260750 * (113 * p2) := by ring
        have hR : 113 * 85215 * U6 = 113 * (76015 * M8) := by rw [mul_assoc, hU6_eq]
        rw [hmul, hR]
        dsimp only [M7_0] at hM8_ge
        linarith only [h113_p2, hM8_ge]
      have hle := Nat.le_of_mul_le_mul_left hbig (by decide : 0 < 113 * 85215)
      omega
    have hndvd_p2 : ¬ p2 ∣ m6 :=
      prime_not_dvd_mul hp2_p (prime_not_dvd_mul hp2_p (prime_not_dvd_mul hp2_p (hndvd_m3 hp2_p (by omega))
        (prime_not_dvd_pow_of_lt hp2_p (by decide) (by omega)))
        (prime_not_dvd_pow_of_lt hp2_p (by decide) (by omega)))
        (prime_not_dvd_pow_of_lt hp2_p hp1_p (by omega))
    have hcov_n := cover_mul_prime_pow hm6_pos (by omega : 2 ≤ p2) ha2 (by decide : 1 ≤ 50)
      hndvd_p2 hp2_lift_bound hcov_m6
    have hm7_eq_n : m6 * p2 ^ a2 = n := by
      dsimp only [m6, m5, m4, m3, m2, m1]; rw [hn_eq]; dsimp only [M8, M7]; rw [hM3_eq]
    have hUn_eq : 85215 * (U6 * p2 ^ a2) = 76015 * n := by
      rw [← hm7_eq_n]; dsimp only [U6, U5, U4, U3, U2, U1, m6, m5, m4, m3, m2, m1]; ring
    have hΔ_lt50 : S - 2 * n < 50 := by
      by_contra hge50; push Not at hge50
      have hΔ_le_Un : S - 2 * n ≤ U6 * p2 ^ a2 := by
        have h1 : 85215 * (S - 2 * n) ≤ 85215 * (U6 * p2 ^ a2) := by
          rw [hUn_eq]; linarith only [h33Δ]
        exact Nat.le_of_mul_le_mul_left h1 (by decide)
      obtain ⟨T, hTsub, hTsum⟩ := hcov_n (S - 2 * n) hge50 hΔ_le_Un
      rw [hm7_eq_n] at hTsub
      exact hweird.2 (pseudoperfect_of_complement hn_pos (by rw [hS_eq]; exact hAb) hTsub (by rw [hS_eq]; exact hTsum))
    -- Exclude 6 = 1+5, 18 = 5+13, 42 = 1+3+15+23 on 85215 | n
    have h85215_dvd : 85215 ∣ n := by
      refine ⟨13 ^ (e13 - 1) * 19 ^ (e19 - 1) * 23 ^ (e23 - 1) * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2, ?_⟩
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
      ⟨6 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2, by dsimp only [S, S8, S7]; ring⟩
    have h3S : ∃ k3s, S = 3 * k3s :=
      ⟨8 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2, by dsimp only [S, S8, S7]; ring⟩
    have h3n : ∃ k3n, n = 3 * k3n :=
      ⟨5 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2,
        by rw [hn_eq]; dsimp only [M8, M7]; ring⟩
    have hodd_n : Odd n := by
      rw [hn_eq]; dsimp only [M8, M7]
      exact (((((((by decide : Odd 15).mul (Odd.pow (by decide : Odd 13))).mul
        (Odd.pow (by decide : Odd 19))).mul (Odd.pow (by decide : Odd 23))).mul
        (Odd.pow (by decide : Odd 31))).mul (Odd.pow (by decide : Odd 59))).mul
        (Odd.pow ho1)).mul (Odd.pow ho2)
    rcases h4S with ⟨k4, hk4⟩
    rcases h3S with ⟨k3s, hk3s⟩
    rcases h3n with ⟨k3n, hk3n⟩
    rcases hodd_n with ⟨kn, hkn⟩
    have hΔ30 : S - 2 * n = 30 := delta_eq_30_of_mod12_lt50 hAb hΔ_lt50 hk4 hk3s hk3n hkn hne6 hne18 hne42
    have hS30 : S = 2 * n + 30 := eq_add_of_sub_eq_of_lt hAb hΔ30
    -- None of 13, 19, 23, 31, 59 divide S8
    have hS8_dvd : S8 ∣ S := ⟨sigmaPE p2 a2, rfl⟩
    have hnd_S8 : ∀ {q : ℕ}, q ∣ n → ¬ q ∣ 30 → S8 % q ≠ 0 := fun hqn hq30 hm =>
      not_dvd_S_of_eq hqn hS30 hq30 (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS8_dvd)
    have h13_n : 13 ∣ n := by
      have hp : 13 ^ e13 = 13 * 13 ^ (e13 - 1) := by
        calc 13 ^ e13 = 13 ^ 1 * 13 ^ (e13 - 1) := by rw [← pow_add, Nat.add_sub_of_le he13]
          _ = 13 * 13 ^ (e13 - 1) := by ring
      exact ⟨15 * 13 ^ (e13 - 1) * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2,
        by rw [hn_eq]; dsimp only [M8, M7]; rw [hp]; ring⟩
    have h19_n : 19 ∣ n := by
      have hp : 19 ^ e19 = 19 * 19 ^ (e19 - 1) := by
        calc 19 ^ e19 = 19 ^ 1 * 19 ^ (e19 - 1) := by rw [← pow_add, Nat.add_sub_of_le he19]
          _ = 19 * 19 ^ (e19 - 1) := by ring
      exact ⟨15 * 13 ^ e13 * 19 ^ (e19 - 1) * 23 ^ e23 * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2,
        by rw [hn_eq]; dsimp only [M8, M7]; rw [hp]; ring⟩
    have h23_n : 23 ∣ n := by
      have hp : 23 ^ e23 = 23 * 23 ^ (e23 - 1) := by
        calc 23 ^ e23 = 23 ^ 1 * 23 ^ (e23 - 1) := by rw [← pow_add, Nat.add_sub_of_le he23]
          _ = 23 * 23 ^ (e23 - 1) := by ring
      exact ⟨15 * 13 ^ e13 * 19 ^ e19 * 23 ^ (e23 - 1) * 31 ^ e31 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2,
        by rw [hn_eq]; dsimp only [M8, M7]; rw [hp]; ring⟩
    have h31_n : 31 ∣ n := by
      have hp : 31 ^ e31 = 31 * 31 ^ (e31 - 1) := by
        calc 31 ^ e31 = 31 ^ 1 * 31 ^ (e31 - 1) := by rw [← pow_add, Nat.add_sub_of_le he31]
          _ = 31 * 31 ^ (e31 - 1) := by ring
      exact ⟨15 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 31 ^ (e31 - 1) * 59 ^ e59 * p1 ^ a1 * p2 ^ a2,
        by rw [hn_eq]; dsimp only [M8, M7]; rw [hp]; ring⟩
    have h59_n : 59 ∣ n := by
      have hp : 59 ^ e59 = 59 * 59 ^ (e59 - 1) := by
        calc 59 ^ e59 = 59 ^ 1 * 59 ^ (e59 - 1) := by rw [← pow_add, Nat.add_sub_of_le he59]
          _ = 59 * 59 ^ (e59 - 1) := by ring
      exact ⟨15 * 13 ^ e13 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 59 ^ (e59 - 1) * p1 ^ a1 * p2 ^ a2,
        by rw [hn_eq]; dsimp only [M8, M7]; rw [hp]; ring⟩
    exact hkill_d30 (hnd_S8 h13_n (by decide)) (hnd_S8 h19_n (by decide))
      (hnd_S8 h23_n (by decide)) (hnd_S8 h31_n (by decide)) (hnd_S8 h59_n (by decide))
      hp12 hp2_67 ha2 ha2_le (by rw [← hn_eq]; exact hn_lt) (by rw [← hn_eq]; exact hS30)
  · simp at hlen

end Erdos470NinePrimeCut61H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 :=
  Erdos470NinePrimeCut61H2.h2_proof
