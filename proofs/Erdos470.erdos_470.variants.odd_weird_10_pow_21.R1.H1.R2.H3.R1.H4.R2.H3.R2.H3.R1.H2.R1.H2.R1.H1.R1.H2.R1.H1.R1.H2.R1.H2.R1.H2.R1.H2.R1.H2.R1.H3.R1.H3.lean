import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
Proof of H3 for Erdos problem 470 (odd weird numbers below 10^21):
  closes [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (41, 1, false), (47, 1, false)] 49 3 (10 ^ 21)

Attribution:
- Mathematical background: Erdos problem 470 on odd weird numbers; computational search strategy
  of Wenjie Fang (There is no odd weird number below 10^21, arXiv:2207.12906).
- Defining reduction: R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.
- Formalization: self-contained Lean 4 proof adapting the proper-divisor interval-lifting,
  greedy seed extension, variable-exponent residue-lifting, and kernel-certified three-tail sieve
  framework from earlier checked Erdos 470 proofs.

Proof outline:
1. Cutoff 49 and composite exclusions (49, 51, 55, 57) yield 53 <= p1, 59 <= p2, 61 <= p3.
2. On B = 45825 = 3 * 5^2 * 13 * 47, a 9-divisor seed covers [36, 177] and greedy extension
   across the remaining 14 proper divisors covers [36, 37467]. Residue lifts across 5^(e5 - 2),
   13^(e13 - 1), and 47^(e47 - 1) followed by prime-power lifts across 23^e23, 41^e41, p1^a1,
   p2^a2, and p3^a3 cover [36, U9] with 45825 * U9 = 37467 * n.
   Deficiency of M8 forces 211354660725 <= M8 (for minimal exponents, S8 < 2*M8 excludes p1*p2 < 4891
   across p1 in {53, 59, 61, 67} and p1 >= 71; any raised exponent gives M8 >= 675*10^9). Hence
   45825 * 36 * 10^21 <= 37350 * M8^2, closing the p3^a3 lift directly from M8 * p3 < 10^21.
   Deficiency of M8 and 61 <= p3 give 30 * Delta < n, so Delta <= U9, eliminating all Delta >= 36.
3. Since 4 | sigma(3) | S and Odd n, Delta = 2 (mod 4). Explicit proper-divisor subset sums on
   45825 eliminate all 7 values in {6, 14, 18, 22, 26, 30, 34}, leaving only Delta in {2, 10}.
4. For Delta in {2, 10}, 3 does not divide S = 2*n + Delta, forcing 2 <= e23, 2 <= e41, and
   2 <= e47 (since 3 divides sigma(23)=24, sigma(41)=42, and sigma(47)=48). Also 25, 13, 23, 41,
   47, p1, p2 do not divide S (and 5 does not divide S when Delta = 2). Size bounds give
   e5 <= 6, e13 <= 4, e23 <= 4, e41 <= 4, e47 <= 4, a1 <= 2, a2 <= 2, a3 <= 2.
5. A monotone early-exit kernel sieve over all admissible (e5, e13, e23, e41, e47, p1, a1, p2, a2)
   using the 87-prime table on [53, 557] (with sentinel at 559) eliminates both a3 = 1 and a3 = 2
   (where deficiency of M8 * p3 and abundance of n force p3 = S8 / (2*M8 - S8) + 1).
-/

namespace Erdos470NinePrimeCut49H3B

private def LIMIT : ℕ := 10 ^ 21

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

private lemma sum_divisors_lt_of_deficient {m : ℕ} (hm : 0 < m) (hdef : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  rw [Nat.Deficient] at hdef
  have hsplit : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
    have h1 : ∑ d ∈ m.divisors, d = ∑ d ∈ insert m m.properDivisors, d := by
      rw [Nat.insert_self_properDivisors hm.ne']
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private lemma two_mul_lt_sum_divisors_of_abundant {m : ℕ} (hm : 0 < m) (hab : m.Abundant) :
    2 * m < ∑ d ∈ m.divisors, d := by
  rw [Nat.Abundant] at hab
  have hsplit : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
    have h1 : ∑ d ∈ m.divisors, d = ∑ d ∈ insert m m.properDivisors, d := by
      rw [Nat.insert_self_properDivisors hm.ne']
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private lemma prime_mod_ne_zero_of_lt {p q : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p) :
    p % q ≠ 0 := by
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> omega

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

private lemma not_dvd_S_of_eq {q n S D : ℕ} (hqn : q ∣ n) (hS : S = 2 * n + D) (hqD : ¬ q ∣ D) :
    ¬ q ∣ S := by
  intro hqS
  apply hqD
  have hq2n : q ∣ 2 * n := dvd_mul_of_dvd_right hqn 2
  have : D = S - 2 * n := by omega
  rw [this]
  exact Nat.dvd_sub hqS hq2n


private lemma p1_ge_53 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h49 : 49 ≤ p) : 53 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 24 ∨ k = 25 := by omega
  rcases hk with rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime (2 * 24 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 25 + 1)) hp

private lemma p2_ge_59 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h55 : 55 ≤ p) : 59 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 27 ∨ k = 28 := by omega
  rcases hk with rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime (2 * 27 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 28 + 1)) hp

private lemma mem_2_6 {e : ℕ} (h1 : 2 ≤ e) (h2 : e ≤ 6) :
    e ∈ ([2, 3, 4, 5, 6] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_4 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 4) :
    e ∈ ([1, 2, 3, 4] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_2_4 {e : ℕ} (h1 : 2 ≤ e) (h2 : e ≤ 4) :
    e ∈ ([2, 3, 4] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_2 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 2) :
    e ∈ ([1, 2] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mul_pred_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have h1 : 1 ≤ a := by omega
  have h2 : 1 ≤ b := by omega
  zify [h1, h2]
  nlinarith only [hab]

private lemma ab2_mono {M S a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hle : S * a * (a + 2) ≤ 2 * M * (a - 1) * (a + 1)) :
    S * b * (b + 2) ≤ 2 * M * (b - 1) * (b + 1) := by
  have h1 : b * (a - 1) ≤ a * (b - 1) := mul_pred_mono ha hab
  have h2 : (b + 2) * (a + 1) ≤ (a + 2) * (b + 1) := by nlinarith only [hab]
  have hmul : b * (b + 2) * ((a - 1) * (a + 1)) ≤ a * (a + 2) * ((b - 1) * (b + 1)) := by
    calc b * (b + 2) * ((a - 1) * (a + 1))
        = (b * (a - 1)) * ((b + 2) * (a + 1)) := by ring
      _ ≤ (a * (b - 1)) * ((a + 2) * (b + 1)) := Nat.mul_le_mul h1 h2
      _ = a * (a + 2) * ((b - 1) * (b + 1)) := by ring
  have hstep : S * b * (b + 2) * ((a - 1) * (a + 1)) ≤
      2 * M * (b - 1) * (b + 1) * ((a - 1) * (a + 1)) := by
    calc S * b * (b + 2) * ((a - 1) * (a + 1))
        = S * (b * (b + 2) * ((a - 1) * (a + 1))) := by ring
      _ ≤ S * (a * (a + 2) * ((b - 1) * (b + 1))) := Nat.mul_le_mul_left S hmul
      _ = (S * a * (a + 2)) * ((b - 1) * (b + 1)) := by ring
      _ ≤ (2 * M * (a - 1) * (a + 1)) * ((b - 1) * (b + 1)) := Nat.mul_le_mul_right _ hle
      _ = 2 * M * (b - 1) * (b + 1) * ((a - 1) * (a + 1)) := by ring
  have hpos : 0 < (a - 1) * (a + 1) := Nat.mul_pos (by omega) (by omega)
  exact Nat.le_of_mul_le_mul_right hstep hpos

private lemma ab3_mono {M S a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hle : S * a * (a + 2) * (a + 4) ≤ 2 * M * (a - 1) * (a + 1) * (a + 3)) :
    S * b * (b + 2) * (b + 4) ≤ 2 * M * (b - 1) * (b + 1) * (b + 3) := by
  have h1 : b * (a - 1) ≤ a * (b - 1) := mul_pred_mono ha hab
  have h2 : (b + 2) * (a + 1) ≤ (a + 2) * (b + 1) := by nlinarith only [hab]
  have h3 : (b + 4) * (a + 3) ≤ (a + 4) * (b + 3) := by nlinarith only [hab]
  have hmul : b * (b + 2) * (b + 4) * ((a - 1) * (a + 1) * (a + 3)) ≤
      a * (a + 2) * (a + 4) * ((b - 1) * (b + 1) * (b + 3)) := by
    calc b * (b + 2) * (b + 4) * ((a - 1) * (a + 1) * (a + 3))
        = (b * (a - 1)) * ((b + 2) * (a + 1)) * ((b + 4) * (a + 3)) := by ring
      _ ≤ (a * (b - 1)) * ((a + 2) * (b + 1)) * ((a + 4) * (b + 3)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = a * (a + 2) * (a + 4) * ((b - 1) * (b + 1) * (b + 3)) := by ring
  have hstep : S * b * (b + 2) * (b + 4) * ((a - 1) * (a + 1) * (a + 3)) ≤
      2 * M * (b - 1) * (b + 1) * (b + 3) * ((a - 1) * (a + 1) * (a + 3)) := by
    calc S * b * (b + 2) * (b + 4) * ((a - 1) * (a + 1) * (a + 3))
        = S * (b * (b + 2) * (b + 4) * ((a - 1) * (a + 1) * (a + 3))) := by ring
      _ ≤ S * (a * (a + 2) * (a + 4) * ((b - 1) * (b + 1) * (b + 3))) :=
          Nat.mul_le_mul_left S hmul
      _ = (S * a * (a + 2) * (a + 4)) * ((b - 1) * (b + 1) * (b + 3)) := by ring
      _ ≤ (2 * M * (a - 1) * (a + 1) * (a + 3)) * ((b - 1) * (b + 1) * (b + 3)) :=
          Nat.mul_le_mul_right _ hle
      _ = 2 * M * (b - 1) * (b + 1) * (b + 3) * ((a - 1) * (a + 1) * (a + 3)) := by ring
  have hpos : 0 < (a - 1) * (a + 1) * (a + 3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  exact Nat.le_of_mul_le_mul_right hstep hpos

private lemma pairwise_cons_of_lt {x y : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (hxy : x.1 < y.1) (hpw : (y :: rest).Pairwise (fun a b => a.1 < b.1)) :
    (x :: y :: rest).Pairwise (fun a b => a.1 < b.1) := by
  rw [List.pairwise_cons] at hpw ⊢
  refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hpw⟩
  rcases List.mem_cons.mp hz with rfl | hrest
  · exact hxy
  · exact lt_trans hxy (hpw.1 z hrest)

private lemma pairwise_9 {a b c d e f g h i : ℕ × ℕ}
    (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : c.1 < d.1) (h4 : d.1 < e.1)
    (h5 : e.1 < f.1) (h6 : f.1 < g.1) (h7 : g.1 < h.1) (h8 : h.1 < i.1) :
    [a, b, c, d, e, f, g, h, i].Pairwise (fun x y => x.1 < y.1) :=
  pairwise_cons_of_lt h1 (pairwise_cons_of_lt h2 (pairwise_cons_of_lt h3
    (pairwise_cons_of_lt h4 (pairwise_cons_of_lt h5 (pairwise_cons_of_lt h6
      (pairwise_cons_of_lt h7 (pairwise_cons_of_lt h8 (List.pairwise_singleton _ _))))))))

/- ### Part 2: Proper-divisor interval coverage on 45825 = 3 * 5^2 * 13 * 47 and lifting -/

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


/- ### Part 2b: Base interval [36, 37467] on 45825 = 3 * 5^2 * 13 * 47 and residue lifts -/

private def seed45825 : List ℕ := [65, 47, 39, 25, 15, 13, 5, 3, 1]

private def rem45825 : List ℕ := [75, 141, 195, 235, 325, 611, 705, 975, 1175, 1833, 3055, 3525, 9165, 15275]

private def checkGreedyExtend (seen : List ℕ) (L U : ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest =>
    !seen.elem d && decide (d ≤ U - L + 1) && checkGreedyExtend (d :: seen) L (U + d) rest

private lemma seed45825_nodup : seed45825.Nodup := by decide
private lemma seed45825_cov : coversInterval seed45825 36 177 = true := by decide +kernel
private lemma rem45825_greedy : checkGreedyExtend seed45825 36 177 rem45825 = true := by decide +kernel
private lemma all45825_prop :
    (rem45825 ++ seed45825).all (fun d => decide (45825 % d = 0 ∧ d < 45825)) = true := by
  decide +kernel
private lemma rem45825_sum : rem45825.sum = 37290 := by decide

private lemma coverList_seed :
    ∀ t, 36 ≤ t → t ≤ 177 → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ seed45825) ∧ ∑ x ∈ T, x = t := by
  intro t hL hU
  obtain ⟨T, hT, hsum⟩ := finset_cover_of_coversInterval seed45825_nodup seed45825_cov t hL hU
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

private lemma cover_45825_36_37467 :
    ∀ t, 36 ≤ t → t ≤ 37467 →
      ∃ T : Finset ℕ, T ⊆ (45825 : ℕ).properDivisors ∧ ∑ d ∈ T, d = t := by
  have h0 := coverList_seed
  have h1 := coverList_greedy rem45825 seed45825 177 (by decide) rem45825_greedy h0
  rw [rem45825_sum] at h1
  intro t hL hU
  obtain ⟨T, hT, hsum⟩ := h1 t hL (by omega)
  refine ⟨T, fun x hx => ?_, hsum⟩
  have hmem := hT x hx
  have hall := List.all_eq_true.mp all45825_prop x hmem
  rw [decide_eq_true_eq] at hall
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hall.1, hall.2⟩

private def smallMod4F : ℕ → Finset ℕ
  | 6 => {1, 5}
  | 14 => {1, 13}
  | 18 => {5, 13}
  | 22 => {1, 3, 5, 13}
  | 26 => {1, 25}
  | 30 => {5, 25}
  | 34 => {1, 5, 13, 15}
  | _ => ∅

private lemma smallMod4F_spec :
    ∀ t ∈ ([6, 14, 18, 22, 26, 30, 34] : List ℕ),
      (∀ d ∈ smallMod4F t, d ∣ 45825 ∧ d < 45825) ∧ ∑ d ∈ smallMod4F t, d = t := by decide

private def res5F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {1, 3, 13}
  | 3 => {3}
  | 4 => {1, 3}
  | _ => ∅

private lemma res5F_spec : ∀ r < 5,
    (∀ d ∈ res5F r, d ∣ 1833 ∧ d < 1833 ∧ ¬ 5 ∣ d) ∧
    (∑ d ∈ res5F r, d) ≤ 17 ∧ (∑ d ∈ res5F r, d) % 5 = r := by decide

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
  | 12 => {25}
  | _ => ∅

private lemma res13F_spec : ∀ r < 13,
    (∀ d ∈ res13F r, d ∣ 3525 ∧ d < 3525 ∧ ¬ 13 ∣ d) ∧
    (∑ d ∈ res13F r, d) ≤ 25 ∧ (∑ d ∈ res13F r, d) % 13 = r := by decide

private def res47F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {1, 3, 5, 15, 25}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {5}
  | 6 => {1, 5}
  | 7 => {15, 39}
  | 8 => {3, 5}
  | 9 => {1, 3, 5}
  | 10 => {5, 13, 39}
  | 11 => {5, 13, 15, 25}
  | 12 => {5, 15, 39}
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
  | 23 => {3, 5, 15}
  | 24 => {1, 3, 5, 15}
  | 25 => {25}
  | 26 => {1, 25}
  | 27 => {1, 3, 5, 65}
  | 28 => {13, 15}
  | 29 => {1, 13, 15}
  | 30 => {5, 25}
  | 31 => {3, 13, 15}
  | 32 => {1, 3, 13, 15}
  | 33 => {5, 13, 15}
  | 34 => {1, 5, 13, 15}
  | 35 => {5, 13, 25, 39}
  | 36 => {3, 5, 13, 15}
  | 37 => {1, 3, 5, 13, 15}
  | 38 => {13, 25}
  | 39 => {39}
  | 40 => {15, 25}
  | 41 => {3, 13, 25}
  | 42 => {3, 39}
  | 43 => {5, 13, 25}
  | 44 => {5, 39}
  | 45 => {5, 15, 25}
  | 46 => {3, 5, 13, 25}
  | _ => ∅

private lemma res47F_spec : ∀ r < 47,
    (∀ d ∈ res47F r, d ∣ 975 ∧ d < 975 ∧ ¬ 47 ∣ d) ∧
    (∑ d ∈ res47F r, d) ≤ 82 ∧ (∑ d ∈ res47F r, d) % 47 = r := by decide +kernel

private lemma cover_M4 (e5 e13 e47 : ℕ) (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he47 : 1 ≤ e47) :
    ∀ t, 36 ≤ t → t ≤ 37467 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 47 ^ (e47 - 1) →
      ∃ T ⊆ (3 * 5 ^ e5 * 13 ^ e13 * 47 ^ e47).properDivisors, ∑ d ∈ T, d = t := by
  have h1 := cover_mul_res_pow res5F (by decide : 0 < 5) (by decide : 0 < 45825)
    (by decide : 1833 ∣ 45825) (by decide : 36 * 5 + 17 ≤ 37467)
    res5F_spec cover_45825_36_37467 (e5 - 2)
  have hm1_pos : 0 < 45825 * 5 ^ (e5 - 2) :=
    Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hB13 : 3525 ∣ 45825 * 5 ^ (e5 - 2) :=
    dvd_mul_of_dvd_left (by decide : 3525 ∣ 45825) _
  have hU13 : 36 * 13 + 25 ≤ 37467 * 5 ^ (e5 - 2) :=
    le_trans (by decide : 36 * 13 + 25 ≤ 37467) (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  have h2 := cover_mul_res_pow res13F (by decide : 0 < 13) hm1_pos hB13 hU13 res13F_spec h1 (e13 - 1)
  have hm2_pos : 0 < 45825 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) :=
    Nat.mul_pos hm1_pos (pow_pos (by decide) _)
  have hB47 : 975 ∣ 45825 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 975 ∣ 45825) _) _
  have hU47 : 36 * 47 + 82 ≤ 37467 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) :=
    le_trans (le_trans (by decide : 36 * 47 + 82 ≤ 37467)
      (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 5) _)))
      (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 13) _))
  have h3 := cover_mul_res_pow res47F (by decide : 0 < 47) hm2_pos hB47 hU47 res47F_spec h2 (e47 - 1)
  have heq : 45825 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 47 ^ (e47 - 1) =
      3 * 5 ^ e5 * 13 ^ e13 * 47 ^ e47 := by
    have h5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by
      rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
    have h13 : 13 * 13 ^ (e13 - 1) = 13 ^ e13 := by
      conv_rhs => rw [show e13 = (e13 - 1) + 1 by omega, pow_succ, mul_comm]
    have h47 : 47 * 47 ^ (e47 - 1) = 47 ^ e47 := by
      conv_rhs => rw [show e47 = (e47 - 1) + 1 by omega, pow_succ, mul_comm]
    calc 45825 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 47 ^ (e47 - 1)
        = 3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (13 * 13 ^ (e13 - 1)) * (47 * 47 ^ (e47 - 1)) := by ring
      _ = 3 * 5 ^ e5 * 13 ^ e13 * 47 ^ e47 := by rw [h5, h13, h47]
  rw [← heq]
  exact h3

/- ### Part 3: Certified 87-prime table on [53, 557] -/

private def primes53_557 : List ℕ :=
  [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557]

private def oddSmallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]

private lemma oddSmallPrimes_gt1 : ∀ d ∈ oddSmallPrimes, 1 < d := by decide

private def hasOddSmallDiv (n : ℕ) : Bool :=
  oddSmallPrimes.any (fun d => decide (d < n ∧ n % d = 0))

private lemma not_prime_of_hasOddSmallDiv {n : ℕ} (h : hasOddSmallDiv n = true) : ¬ n.Prime := by
  intro hp
  unfold hasOddSmallDiv at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd_mem, hd_ok⟩ := h
  rw [decide_eq_true_eq] at hd_ok
  exact prime_mod_ne_zero_of_lt hp (oddSmallPrimes_gt1 d hd_mem) hd_ok.1 hd_ok.2

private def checkPrimesOddLinear : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, [] => hasOddSmallDiv n && checkPrimesOddLinear k (n + 2) []
  | k + 1, n, p :: ps =>
    if n == p then checkPrimesOddLinear k (n + 2) ps
    else hasOddSmallDiv n && checkPrimesOddLinear k (n + 2) (p :: ps)

private lemma checkPrimesOddLinear_sound :
    ∀ (k n : ℕ) (ps : List ℕ),
      checkPrimesOddLinear k n ps = true →
      ∀ q : ℕ, q.Prime → Odd q → Odd n → n ≤ q → q < n + 2 * k → q ∈ ps
  | 0, _, _, _, _, _, _, _, _, hlt => by omega
  | k + 1, n, [], hchk, q, hq, hqo, hno, hle, hlt => by
    unfold checkPrimesOddLinear at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hqn : q = n
    · subst hqn; exact absurd hq (not_prime_of_hasOddSmallDiv hchk.1)
    · have hle2 : n + 2 ≤ q := by
        rcases hqo with ⟨a, rfl⟩; rcases hno with ⟨b, rfl⟩; omega
      have hno2 : Odd (n + 2) := by rcases hno with ⟨b, rfl⟩; exact ⟨b + 1, by omega⟩
      exact checkPrimesOddLinear_sound k (n + 2) [] hchk.2 q hq hqo hno2 hle2 (by omega)
  | k + 1, n, p :: ps, hchk, q, hq, hqo, hno, hle, hlt => by
    unfold checkPrimesOddLinear at hchk
    by_cases hnp : n = p
    · subst hnp
      simp only [beq_self_eq_true, ↓reduceIte] at hchk
      by_cases hqn : q = n
      · subst hqn; exact List.mem_cons_self ..
      · have hle2 : n + 2 ≤ q := by
          rcases hqo with ⟨a, rfl⟩; rcases hno with ⟨b, rfl⟩; omega
        have hno2 : Odd (n + 2) := by rcases hno with ⟨b, rfl⟩; exact ⟨b + 1, by omega⟩
        exact List.mem_cons_of_mem n
          (checkPrimesOddLinear_sound k (n + 2) ps hchk q hq hqo hno2 hle2 (by omega))
    · have hbeq : (n == p) = false := beq_false_of_ne hnp
      rw [hbeq] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      by_cases hqn : q = n
      · subst hqn; exact absurd hq (not_prime_of_hasOddSmallDiv hchk.1)
      · have hle2 : n + 2 ≤ q := by
          rcases hqo with ⟨a, rfl⟩; rcases hno with ⟨b, rfl⟩; omega
        have hno2 : Odd (n + 2) := by rcases hno with ⟨b, rfl⟩; exact ⟨b + 1, by omega⟩
        exact checkPrimesOddLinear_sound k (n + 2) (p :: ps) hchk.2 q hq hqo hno2 hle2 (by omega)

private def checkSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && checkSorted (b :: rest)

private lemma checkSorted_sound : ∀ L : List ℕ, checkSorted L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    unfold checkSorted at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := checkSorted_sound (b :: rest) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ih⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (ih.1 x hx')

private lemma primes53_557_complete_chk :
    checkPrimesOddLinear 253 53 primes53_557 = true := by decide +kernel

private lemma primes53_557_sorted_chk :
    checkSorted primes53_557 = true := by decide +kernel

private lemma primes53_557_bounds_chk :
    primes53_557.all (fun q => decide (53 ≤ q ∧ q ≤ 558)) = true := by decide +kernel

private lemma primes53_557_mem_or_big {q : ℕ} (hq : q.Prime) (hqo : Odd q) (hq53 : 53 ≤ q) :
    q ∈ primes53_557 ∨ 559 ≤ q := by
  by_cases hlt : q < 559
  · exact Or.inl (checkPrimesOddLinear_sound 253 53 primes53_557
      primes53_557_complete_chk q hq hqo ⟨26, by omega⟩ hq53 (by omega))
  · exact Or.inr (by omega)

/- ### Part 4: Kernel sieve eliminating Delta in {2, 10} -/

private def checkM8 (M8 S8 p2 : ℕ) : Bool :=
  let den := 2 * M8 - S8
  let okA1_2 :=
    S8 % 5 == 0 || S8 ≤ 2 || (S8 - 2) % den != 0 ||
    let p3 := (S8 - 2) / den
    p3 < p2 + 2 || M8 * p3 ≥ LIMIT
  let okA1_10 :=
    S8 ≤ 10 || (S8 - 10) % den != 0 ||
    let p3 := (S8 - 10) / den
    p3 < p2 + 2 || M8 * p3 ≥ LIMIT
  let p3 := S8 / den + 1
  let okA2 :=
    p3 < p2 + 2 || M8 * p3 ^ 2 ≥ LIMIT ||
    (let n := M8 * p3 ^ 2
     let sn := S8 * sigmaPE p3 2
     sn != 2 * n + 2 && sn != 2 * n + 10)
  okA1_2 && okA1_10 && okA2

private lemma checkM8_sound {M8 S8 p2 p3 a3 : ℕ}
    (hchk : checkM8 M8 S8 p2 = true)
    (hdef : S8 < 2 * M8)
    (hp2_p3 : p2 + 2 ≤ p3)
    (ha3_1 : 1 ≤ a3) (ha3_2 : a3 ≤ 2)
    (hn_lt : M8 * p3 ^ a3 < LIMIT)
    (hdelta : (S8 * sigmaPE p3 a3 = 2 * (M8 * p3 ^ a3) + 2 ∧ S8 % 5 ≠ 0) ∨
              S8 * sigmaPE p3 a3 = 2 * (M8 * p3 ^ a3) + 10)
    (hdef_p3 : 2 ≤ a3 → S8 * (p3 + 1) < 2 * (M8 * p3)) : False := by
  unfold checkM8 at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hok2, hok10⟩, hokA2⟩
  set den := 2 * M8 - S8
  have hden_pos : 0 < den := by omega
  by_cases ha3_eq1 : a3 = 1
  · subst ha3_eq1
    have hsp3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]
    rw [pow_one] at hn_lt; rw [pow_one, hsp3] at hdelta
    rcases hdelta with ⟨h2, h5⟩ | h10
    · have hS8_eq : S8 = den * p3 + 2 := by
        have h1 : S8 * p3 + S8 = 2 * M8 * p3 + 2 := by linarith only [h2]
        have h2m : 2 * M8 = S8 + den := by omega
        nlinarith only [h1, h2m]
      have hS8_gt2 : 2 < S8 := by
        have : 1 ≤ den * p3 := Nat.mul_pos hden_pos (by omega)
        omega
      have hdiv : S8 - 2 = den * p3 := by omega
      have hmod0 : (S8 - 2) % den = 0 := by rw [hdiv, mul_comm]; exact Nat.mul_mod_left p3 den
      have hquot : (S8 - 2) / den = p3 := by rw [hdiv]; exact Nat.mul_div_right p3 hden_pos
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hok2
      rcases hok2 with ((h5' | hle2) | hne0) | (hlt | hge)
      · exact h5 h5'
      · omega
      · exact hne0 hmod0
      · rw [hquot] at hlt; omega
      · rw [hquot] at hge; omega
    · have hS8_eq : S8 = den * p3 + 10 := by
        have h1 : S8 * p3 + S8 = 2 * M8 * p3 + 10 := by linarith only [h10]
        have h2m : 2 * M8 = S8 + den := by omega
        nlinarith only [h1, h2m]
      have hS8_gt10 : 10 < S8 := by
        have : 1 ≤ den * p3 := Nat.mul_pos hden_pos (by omega)
        omega
      have hdiv : S8 - 10 = den * p3 := by omega
      have hmod0 : (S8 - 10) % den = 0 := by rw [hdiv, mul_comm]; exact Nat.mul_mod_left p3 den
      have hquot : (S8 - 10) / den = p3 := by rw [hdiv]; exact Nat.mul_div_right p3 hden_pos
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hok10
      rcases hok10 with (hle10 | hne0) | (hlt | hge)
      · omega
      · exact hne0 hmod0
      · rw [hquot] at hlt; omega
      · rw [hquot] at hge; omega
  · have ha3_eq2 : a3 = 2 := by omega
    subst ha3_eq2
    have hdef1 := hdef_p3 le_rfl
    have hS8_lt_den_p3 : S8 < den * p3 := by
      have : 2 * M8 = S8 + den := by omega
      nlinarith only [hdef1, this]
    have hq_lo : S8 / den + 1 ≤ p3 := by
      have hdm : den * (S8 / den) ≤ S8 := Nat.mul_div_le S8 den
      have : den * (S8 / den) < den * p3 := lt_of_le_of_lt hdm hS8_lt_den_p3
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    have hAb : 2 * (M8 * p3 ^ 2) < S8 * sigmaPE p3 2 := by
      rcases hdelta with ⟨h2, _⟩ | h10 <;> omega
    have hsig_lt : sigmaPE p3 2 * (p3 - 1) < p3 ^ 2 * p3 :=
      sigmaPE_lt_inf (by omega) 2
    have hmul_ab : 2 * M8 * (p3 - 1) * p3 ^ 2 < S8 * p3 * p3 ^ 2 := by
      calc 2 * M8 * (p3 - 1) * p3 ^ 2
          = 2 * (M8 * p3 ^ 2) * (p3 - 1) := by ring
        _ < (S8 * sigmaPE p3 2) * (p3 - 1) := Nat.mul_lt_mul_of_pos_right hAb (by omega)
        _ = S8 * (sigmaPE p3 2 * (p3 - 1)) := by ring
        _ ≤ S8 * (p3 ^ 2 * p3) := Nat.mul_le_mul_left S8 (le_of_lt hsig_lt)
        _ = S8 * p3 * p3 ^ 2 := by ring
    have hab1 : 2 * M8 * (p3 - 1) < S8 * p3 := Nat.lt_of_mul_lt_mul_right hmul_ab
    have hden_pred_lt : den * (p3 - 1) < S8 := by
      have h2m : 2 * M8 = S8 + den := by omega
      have hp3_1 : 1 ≤ p3 := by omega
      zify [hp3_1] at hab1 ⊢
      nlinarith only [hab1, h2m]
    have hq_hi : p3 ≤ S8 / den + 1 := by
      have hdm : S8 < den * (S8 / den + 1) := by
        have h1 := Nat.div_add_mod S8 den
        have h2 := Nat.mod_lt S8 hden_pos
        nlinarith only [h1, h2]
      have : den * (p3 - 1) < den * (S8 / den + 1) := lt_trans hden_pred_lt hdm
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    have hp3_eq : p3 = S8 / den + 1 := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne] at hokA2
    rcases hokA2 with (hlt | hge) | ⟨hne2, hne10⟩
    · rw [← hp3_eq] at hlt; omega
    · rw [← hp3_eq] at hge; omega
    · rw [← hp3_eq] at hne2 hne10
      rcases hdelta with ⟨h2, _⟩ | h10
      · exact hne2 h2
      · exact hne10 h10

private def checkM8Step (M8 S8 p1 p2 : ℕ) : Bool :=
  if M8 * (p2 + 2) ≥ LIMIT then true
  else if S8 ≥ 2 * M8 then true
  else if S8 % 3 == 0 || S8 % 25 == 0 || S8 % 13 == 0 || S8 % 23 == 0 ||
          S8 % 41 == 0 || S8 % 47 == 0 || S8 % p1 == 0 || S8 % p2 == 0 then true
  else checkM8 M8 S8 p2

private def checkA2 (M7 S7 p1 p2 : ℕ) : Bool :=
  ([1, 2] : List ℕ).all fun a2 =>
    checkM8Step (M7 * p2 ^ a2) (S7 * sigmaPE p2 a2) p1 p2

private def checkP2List (M7 S7 p1 : ℕ) : List ℕ → Bool
  | [] =>
    decide (M7 * 559 * 561 ≥ LIMIT) ||
    decide (S7 * 559 * 561 ≤ 2 * M7 * 558 * 560)
  | p2 :: rest =>
    if M7 * p2 * (p2 + 2) ≥ LIMIT then true
    else if S7 * p2 * (p2 + 2) ≤ 2 * M7 * (p2 - 1) * (p2 + 1) then true
    else checkA2 M7 S7 p1 p2 && checkP2List M7 S7 p1 rest

private lemma checkP2List_sound (M7 S7 p1 : ℕ) :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ q ∈ L, 53 ≤ q) → (∀ q ∈ L, q ≤ 558) →
      checkP2List M7 S7 p1 L = true →
      ∀ p2 : ℕ, (p2 ∈ L ∨ 559 ≤ p2) →
        M7 * p2 * (p2 + 2) < LIMIT →
        2 * M7 * (p2 - 1) * (p2 + 1) < S7 * p2 * (p2 + 2) →
        checkA2 M7 S7 p1 p2 = true
  | [], _, _, _, hchk, p2, hp2_mb, hsz, hab => by
    have hp2_big : 559 ≤ p2 := by
      rcases hp2_mb with hmem | hbig
      · simp at hmem
      · exact hbig
    unfold checkP2List at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hsz_ge | hab_le
    · have : M7 * 559 * 561 ≤ M7 * p2 * (p2 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M7 hp2_big) (by omega)
      omega
    · have := ab2_mono (M := M7) (S := S7) (by decide : 2 ≤ 559) hp2_big hab_le
      omega
  | q :: rest, hS, hGe, hLe, hchk, p2, hp2_mb, hsz, hab => by
    rw [List.pairwise_cons] at hS
    have hq_ge : 53 ≤ q := hGe q (List.mem_cons_self ..)
    have hq_le : q ≤ 558 := hLe q (List.mem_cons_self ..)
    have hq_le_p2 : q ≤ p2 := by
      rcases hp2_mb with hmem | hbig
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact le_of_lt (hS.1 p2 hrest)
      · omega
    unfold checkP2List at hchk
    split_ifs at hchk with hsz_q hab_q
    · have : M7 * q * (q + 2) ≤ M7 * p2 * (p2 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M7 hq_le_p2) (by omega)
      omega
    · have := ab2_mono (M := M7) (S := S7) (by omega : 2 ≤ q) hq_le_p2 hab_q
      omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hqp2 : p2 = q
      · subst hqp2; exact hchk.1
      · have hp2_mb' : p2 ∈ rest ∨ 559 ≤ p2 := by
          rcases hp2_mb with hmem | hbig
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact absurd rfl hqp2
            · exact Or.inl hrest
          · exact Or.inr hbig
        exact checkP2List_sound M7 S7 p1 rest hS.2
          (fun x hx => hGe x (List.mem_cons_of_mem q hx))
          (fun x hx => hLe x (List.mem_cons_of_mem q hx))
          hchk.2 p2 hp2_mb' hsz hab

private def checkM7Step (M7 S7 p1 : ℕ) (rest : List ℕ) : Bool :=
  if M7 * (p1 + 2) * (p1 + 4) ≥ LIMIT then true
  else if S7 ≥ 2 * M7 then true
  else if S7 % 3 == 0 || S7 % 25 == 0 || S7 % 13 == 0 || S7 % 23 == 0 ||
          S7 % 41 == 0 || S7 % 47 == 0 || S7 % p1 == 0 then true
  else checkP2List M7 S7 p1 rest

private def checkA1 (M6 S6 p1 : ℕ) (rest : List ℕ) : Bool :=
  ([1, 2] : List ℕ).all fun a1 =>
    checkM7Step (M6 * p1 ^ a1) (S6 * sigmaPE p1 a1) p1 rest

private def checkP1List (M6 S6 : ℕ) : List ℕ → Bool
  | [] =>
    decide (M6 * 559 * 561 * 563 ≥ LIMIT) ||
    decide (S6 * 559 * 561 * 563 ≤ 2 * M6 * 558 * 560 * 562)
  | p1 :: rest =>
    if M6 * p1 * (p1 + 2) * (p1 + 4) ≥ LIMIT then true
    else if S6 * p1 * (p1 + 2) * (p1 + 4) ≤ 2 * M6 * (p1 - 1) * (p1 + 1) * (p1 + 3) then true
    else checkA1 M6 S6 p1 rest && checkP1List M6 S6 rest

private lemma checkP1List_sound (M6 S6 : ℕ) :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ q ∈ L, 53 ≤ q) → (∀ q ∈ L, q ≤ 558) →
      checkP1List M6 S6 L = true →
      ∀ p1 p2 : ℕ, p1 < p2 →
        (p1 ∈ L ∨ 559 ≤ p1) → (p2 ∈ L ∨ 559 ≤ p2) →
        M6 * p1 * (p1 + 2) * (p1 + 4) < LIMIT →
        2 * M6 * (p1 - 1) * (p1 + 1) * (p1 + 3) < S6 * p1 * (p1 + 2) * (p1 + 4) →
        ∃ rest, rest.Pairwise (· < ·) ∧ (∀ q ∈ rest, 53 ≤ q) ∧ (∀ q ∈ rest, q ≤ 558) ∧
          (p2 ∈ rest ∨ 559 ≤ p2) ∧ checkA1 M6 S6 p1 rest = true
  | [], _, _, _, hchk, p1, _, _, hp1_mb, _, hsz, hab => by
    have hp1_big : 559 ≤ p1 := by
      rcases hp1_mb with hmem | hbig
      · simp at hmem
      · exact hbig
    unfold checkP1List at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hsz_ge | hab_le
    · have : M6 * 559 * 561 * 563 ≤ M6 * p1 * (p1 + 2) * (p1 + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 hp1_big) (by omega)) (by omega)
      omega
    · have := ab3_mono (M := M6) (S := S6) (by decide : 2 ≤ 559) hp1_big hab_le
      omega
  | q :: rest, hS, hGe, hLe, hchk, p1, p2, hp12, hp1_mb, hp2_mb, hsz, hab => by
    rw [List.pairwise_cons] at hS
    have hq_ge : 53 ≤ q := hGe q (List.mem_cons_self ..)
    have hq_le : q ≤ 558 := hLe q (List.mem_cons_self ..)
    have hq_le_p1 : q ≤ p1 := by
      rcases hp1_mb with hmem | hbig
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact le_of_lt (hS.1 p1 hrest)
      · omega
    unfold checkP1List at hchk
    split_ifs at hchk with hsz_q hab_q
    · have : M6 * q * (q + 2) * (q + 4) ≤ M6 * p1 * (p1 + 2) * (p1 + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 hq_le_p1) (by omega)) (by omega)
      omega
    · have := ab3_mono (M := M6) (S := S6) (by omega : 2 ≤ q) hq_le_p1 hab_q
      omega
    · simp only [Bool.and_eq_true] at hchk
      have hGe_r : ∀ x ∈ rest, 53 ≤ x := fun x hx => hGe x (List.mem_cons_of_mem q hx)
      have hLe_r : ∀ x ∈ rest, x ≤ 558 := fun x hx => hLe x (List.mem_cons_of_mem q hx)
      have hp2_mb' : p2 ∈ rest ∨ 559 ≤ p2 := by
        rcases hp2_mb with hmem | hbig
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · exact Or.inl hrest
        · exact Or.inr hbig
      by_cases hqp1 : p1 = q
      · subst hqp1
        exact ⟨rest, hS.2, hGe_r, hLe_r, hp2_mb', hchk.1⟩
      · have hp1_mb' : p1 ∈ rest ∨ 559 ≤ p1 := by
          rcases hp1_mb with hmem | hbig
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact absurd rfl hqp1
            · exact Or.inl hrest
          · exact Or.inr hbig
        exact checkP1List_sound M6 S6 rest hS.2 hGe_r hLe_r hchk.2 p1 p2 hp12 hp1_mb' hp2_mb' hsz hab

private def checkM6Step (M6 S6 : ℕ) : Bool :=
  if M6 * 53 * 59 * 61 ≥ LIMIT then true
  else if S6 ≥ 2 * M6 then true
  else if S6 % 3 == 0 || S6 % 25 == 0 || S6 % 13 == 0 ||
          S6 % 23 == 0 || S6 % 41 == 0 || S6 % 47 == 0 then true
  else checkP1List M6 S6 primes53_557

private def checkAllM6 : Bool :=
  ([2, 3, 4, 5, 6] : List ℕ).all fun e5 =>
  ([1, 2, 3, 4] : List ℕ).all fun e13 =>
  ([2, 3, 4] : List ℕ).all fun e23 =>
  ([2, 3, 4] : List ℕ).all fun e41 =>
  ([2, 3, 4] : List ℕ).all fun e47 =>
    checkM6Step (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47)
      (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47)

private lemma ok_all_m6 : checkAllM6 = true := by decide +kernel

/- ### Part 5: Modular lemmas and main proof of H3 -/

private lemma cover_M8_aux {e5 e13 e23 e41 e47 p1 a1 p2 a2 p3 a3 n : ℕ}
    (he5_lo : 2 ≤ e5) (he13_lo : 1 ≤ e13) (he23_lo : 1 ≤ e23) (he41_lo : 1 ≤ e41) (he47_lo : 1 ≤ e47)
    (hp1_53 : 53 ≤ p1) (hp2_59 : 59 ≤ p2) (hp1_lt_p2 : p1 < p2) (hp2_lt_p3 : p2 < p3)
    (hp1_pr : p1.Prime) (hp2_pr : p2.Prime)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3)
    (hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) :
    let M8 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2
    ∃ U8 : ℕ, 45825 * U8 = 37467 * M8 ∧ 135126972825 ≤ M8 ∧
      (∀ t, 36 ≤ t → t ≤ U8 → ∃ T ⊆ M8.properDivisors, ∑ d ∈ T, d = t) := by
  set M4 := 3 * 5 ^ e5 * 13 ^ e13 * 47 ^ e47
  set M5 := M4 * 23 ^ e23
  set M6 := M5 * 41 ^ e41
  set M7 := M6 * p1 ^ a1
  set M8 := M7 * p2 ^ a2
  have hM6_eq : M6 = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 := by
    dsimp only [M6, M5, M4]; ring
  have hM8_eq : M8 = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 := by
    dsimp only [M8, M7]; rw [hM6_eq]
  have hn_M8 : n = M8 * p3 ^ a3 := by rw [hn_eq, hM8_eq]
  have hM4_ge : 45825 ≤ M4 := by
    dsimp only [M4]
    have h5 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5_lo
    have h13 : 13 ≤ 13 ^ e13 := le_self_pow₀ (by decide) (by omega)
    have h47 : 47 ≤ 47 ^ e47 := le_self_pow₀ (by decide) (by omega)
    calc 45825 = 3 * 5 ^ 2 * 13 * 47 := by norm_num
      _ ≤ 3 * 5 ^ e5 * 13 ^ e13 * 47 ^ e47 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5) h13) h47
  have hM5_ge : 1053975 ≤ M5 := by
    dsimp only [M5]
    have h23 : 23 ≤ 23 ^ e23 := le_self_pow₀ (by decide) (by omega)
    calc 1053975 = 45825 * 23 := by norm_num
      _ ≤ M4 * 23 ^ e23 := Nat.mul_le_mul hM4_ge h23
  have hM6_ge : 43212975 ≤ M6 := by
    dsimp only [M6]
    have h41 : 41 ≤ 41 ^ e41 := le_self_pow₀ (by decide) (by omega)
    calc 43212975 = 1053975 * 41 := by norm_num
      _ ≤ M5 * 41 ^ e41 := Nat.mul_le_mul hM5_ge h41
  have hM7_ge : 2290287675 ≤ M7 := by
    dsimp only [M7]
    have hp1 : 53 ≤ p1 ^ a1 := le_trans hp1_53 (le_self_pow₀ (by omega) ha1_pos.ne')
    calc 2290287675 = 43212975 * 53 := by norm_num
      _ ≤ M6 * p1 ^ a1 := Nat.mul_le_mul hM6_ge hp1
  have hM8_ge : 135126972825 ≤ M8 := by
    dsimp only [M8]
    have hp2 : 59 ≤ p2 ^ a2 := le_trans hp2_59 (le_self_pow₀ (by omega) ha2_pos.ne')
    calc 135126972825 = 2290287675 * 59 := by norm_num
      _ ≤ M7 * p2 ^ a2 := Nat.mul_le_mul hM7_ge hp2
  set U4 := 37467 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 47 ^ (e47 - 1)
  have hU4_eq : 45825 * U4 = 37467 * M4 := by
    dsimp only [U4, M4]
    have h5 : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by
      rw [← pow_add, show 2 + (e5 - 2) = e5 by omega]
    have h13 : 13 * 13 ^ (e13 - 1) = 13 ^ e13 := by
      conv_rhs => rw [show e13 = (e13 - 1) + 1 by omega, pow_succ, mul_comm]
    have h47 : 47 * 47 ^ (e47 - 1) = 47 ^ e47 := by
      conv_rhs => rw [show e47 = (e47 - 1) + 1 by omega, pow_succ, mul_comm]
    calc 45825 * (37467 * 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 47 ^ (e47 - 1))
        = 37467 * (3 * (5 ^ 2 * 5 ^ (e5 - 2)) * (13 * 13 ^ (e13 - 1)) * (47 * 47 ^ (e47 - 1))) := by ring
      _ = 37467 * (3 * 5 ^ e5 * 13 ^ e13 * 47 ^ e47) := by rw [h5, h13, h47]
  have hU4_ge : 37467 ≤ U4 := by nlinarith only [hU4_eq, hM4_ge]
  have hcov4 : ∀ t, 36 ≤ t → t ≤ U4 → ∃ T ⊆ M4.properDivisors, ∑ d ∈ T, d = t :=
    cover_M4 e5 e13 e47 he5_lo he13_lo he47_lo
  -- Lift 23^e23
  set U5 := U4 * 23 ^ e23
  have hU5_eq : 45825 * U5 = 37467 * M5 := by
    dsimp only [U5, M5]; linarith only [congrArg (· * 23 ^ e23) hU4_eq]
  have hU5_ge : 861741 ≤ U5 := by nlinarith only [hU5_eq, hM5_ge]
  have hcov5 : ∀ t, 36 ≤ t → t ≤ U5 → ∃ T ⊆ M5.properDivisors, ∑ d ∈ T, d = t := by
    have h23_ndvd : ¬ 23 ∣ M4 := by
      dsimp only [M4]
      have hpr : Nat.Prime 23 := by decide
      have h47_ndvd : ¬ 23 ∣ 47 ^ e47 := fun h => by
        have hd := hpr.dvd_of_dvd_pow h
        rcases (by decide : Nat.Prime 47).eq_one_or_self_of_dvd 23 hd with h1 | h2 <;> omega
      refine prime_not_dvd_mul hpr (prime_not_dvd_mul hpr
        (prime_not_dvd_mul hpr (by decide) (prime_not_dvd_pow_of_lt hpr (by decide) (by decide)))
        (prime_not_dvd_pow_of_lt hpr (by decide) (by decide))) h47_ndvd
    exact cover_mul_prime_pow (lt_of_lt_of_le (by norm_num) hM4_ge) (by decide) he23_lo (by decide)
      h23_ndvd (by linarith only [hU4_ge]) hcov4
  -- Lift 41^e41
  set U6 := U5 * 41 ^ e41
  have hU6_eq : 45825 * U6 = 37467 * M6 := by
    dsimp only [U6, M6]; linarith only [congrArg (· * 41 ^ e41) hU5_eq]
  have hU6_ge : 35331381 ≤ U6 := by nlinarith only [hU6_eq, hM6_ge]
  have hcov6 : ∀ t, 36 ≤ t → t ≤ U6 → ∃ T ⊆ M6.properDivisors, ∑ d ∈ T, d = t := by
    have h41_ndvd : ¬ 41 ∣ M5 := by
      dsimp only [M5, M4]
      have hpr : Nat.Prime 41 := by decide
      have h47_ndvd : ¬ 41 ∣ 47 ^ e47 := fun h => by
        have hd := hpr.dvd_of_dvd_pow h
        rcases (by decide : Nat.Prime 47).eq_one_or_self_of_dvd 41 hd with h1 | h2 <;> omega
      refine prime_not_dvd_mul hpr (prime_not_dvd_mul hpr (prime_not_dvd_mul hpr
        (prime_not_dvd_mul hpr (by decide) (prime_not_dvd_pow_of_lt hpr (by decide) (by decide)))
        (prime_not_dvd_pow_of_lt hpr (by decide) (by decide))) h47_ndvd)
        (prime_not_dvd_pow_of_lt hpr (by decide) (by decide))
    exact cover_mul_prime_pow (lt_of_lt_of_le (by norm_num) hM5_ge) (by decide) he41_lo (by decide)
      h41_ndvd (by linarith only [hU5_ge]) hcov5
  -- Lift p1^a1
  have hp1_le_cap : p1 ≤ 28496 := by
    by_contra hgt; push Not at hgt
    have hp1_pow : p1 ≤ p1 ^ a1 := le_self_pow₀ (by linarith only [hp1_53]) ha1_pos.ne'
    have hp2_pow : p1 ≤ p2 ^ a2 := le_trans (le_of_lt hp1_lt_p2) (le_self_pow₀ (by linarith only [hp2_59]) ha2_pos.ne')
    have hp3_pow : p1 ≤ p3 ^ a3 := le_trans (le_of_lt (lt_trans hp1_lt_p2 hp2_lt_p3)) (le_self_pow₀ (by linarith only [hp2_59, hp2_lt_p3]) ha3_pos.ne')
    have hlb : 43212975 * 28497 ^ 3 ≤ n := by
      rw [hn_M8]; dsimp only [M8, M7]
      have h1 : 28497 ≤ p1 ^ a1 := le_trans hgt hp1_pow
      have h2 : 28497 ≤ p2 ^ a2 := le_trans hgt hp2_pow
      have h3 : 28497 ≤ p3 ^ a3 := le_trans hgt hp3_pow
      calc 43212975 * 28497 ^ 3 = 43212975 * 28497 * 28497 * 28497 := by ring
        _ ≤ M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM6_ge h1) h2) h3
    have : LIMIT ≤ 43212975 * 28497 ^ 3 := by norm_num [LIMIT]
    linarith only [hn_lt, hlb, this]
  set U7 := U6 * p1 ^ a1
  have hU7_eq : 45825 * U7 = 37467 * M7 := by
    dsimp only [U7, M7]; linarith only [congrArg (· * p1 ^ a1) hU6_eq]
  have hU7_ge : 1872563193 ≤ U7 := by nlinarith only [hU7_eq, hM7_ge]
  have hcov7 : ∀ t, 36 ≤ t → t ≤ U7 → ∃ T ⊆ M7.properDivisors, ∑ d ∈ T, d = t := by
    have hp1_ndvd : ¬ p1 ∣ M6 := by
      dsimp only [M6, M5, M4]
      refine prime_not_dvd_mul hp1_pr (prime_not_dvd_mul hp1_pr (prime_not_dvd_mul hp1_pr
        (prime_not_dvd_mul hp1_pr (prime_not_dvd_mul hp1_pr
          (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp1_53, this])
          (prime_not_dvd_pow_of_lt hp1_pr (by decide) (by linarith only [hp1_53])))
          (prime_not_dvd_pow_of_lt hp1_pr (by decide) (by linarith only [hp1_53])))
          (prime_not_dvd_pow_of_lt hp1_pr (by decide) (by linarith only [hp1_53])))
          (prime_not_dvd_pow_of_lt hp1_pr (by decide) (by linarith only [hp1_53])))
        (prime_not_dvd_pow_of_lt hp1_pr (by decide) (by linarith only [hp1_53]))
    exact cover_mul_prime_pow (lt_of_lt_of_le (by norm_num) hM6_ge) (by linarith only [hp1_53]) ha1_pos
      (by decide) hp1_ndvd (by linarith only [hp1_le_cap, hU6_ge]) hcov6
  -- Lift p2^a2
  have hp2_le_cap : p2 ≤ 660777 := by
    by_contra hgt; push Not at hgt
    have hp2_pow : p2 ≤ p2 ^ a2 := le_self_pow₀ (by linarith only [hp2_59]) ha2_pos.ne'
    have hp3_pow : p2 ≤ p3 ^ a3 := le_trans (le_of_lt hp2_lt_p3) (le_self_pow₀ (by linarith only [hp2_59, hp2_lt_p3]) ha3_pos.ne')
    have hlb : 2290287675 * 660778 ^ 2 ≤ n := by
      rw [hn_M8]; dsimp only [M8]
      have h2 : 660778 ≤ p2 ^ a2 := le_trans hgt hp2_pow
      have h3 : 660778 ≤ p3 ^ a3 := le_trans hgt hp3_pow
      calc 2290287675 * 660778 ^ 2 = 2290287675 * 660778 * 660778 := by ring
        _ ≤ M7 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul hM7_ge h2) h3
    have : LIMIT ≤ 2290287675 * 660778 ^ 2 := by norm_num [LIMIT]
    linarith only [hn_lt, hlb, this]
  set U8 := U7 * p2 ^ a2
  have hU8_eq : 45825 * U8 = 37467 * M8 := by
    dsimp only [U8, M8]; linarith only [congrArg (· * p2 ^ a2) hU7_eq]
  have hcov8 : ∀ t, 36 ≤ t → t ≤ U8 → ∃ T ⊆ M8.properDivisors, ∑ d ∈ T, d = t := by
    have hp2_ndvd : ¬ p2 ∣ M7 := by
      dsimp only [M7, M6, M5, M4]
      refine prime_not_dvd_mul hp2_pr (prime_not_dvd_mul hp2_pr (prime_not_dvd_mul hp2_pr
        (prime_not_dvd_mul hp2_pr (prime_not_dvd_mul hp2_pr (prime_not_dvd_mul hp2_pr
          (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp2_59, this])
          (prime_not_dvd_pow_of_lt hp2_pr (by decide) (by linarith only [hp2_59])))
          (prime_not_dvd_pow_of_lt hp2_pr (by decide) (by linarith only [hp2_59])))
          (prime_not_dvd_pow_of_lt hp2_pr (by decide) (by linarith only [hp2_59])))
          (prime_not_dvd_pow_of_lt hp2_pr (by decide) (by linarith only [hp2_59])))
          (prime_not_dvd_pow_of_lt hp2_pr (by decide) (by linarith only [hp2_59])))
        (prime_not_dvd_pow_of_lt hp2_pr hp1_pr hp1_lt_p2)
    exact cover_mul_prime_pow (lt_of_lt_of_le (by norm_num) hM7_ge) (by linarith only [hp2_59]) ha2_pos
      (by decide) hp2_ndvd (by linarith only [hp2_le_cap, hU7_ge]) hcov7
  refine ⟨U8, ?_, ?_, ?_⟩
  · rw [← hM8_eq]; exact hU8_eq
  · rw [← hM8_eq]; exact hM8_ge
  · rw [← hM8_eq]; exact hcov8

private lemma M8_ge_211354660725_of_def {e5 e13 e23 e41 e47 p1 a1 p2 a2 : ℕ}
    (he5_lo : 2 ≤ e5) (he13_lo : 1 ≤ e13) (he23_lo : 1 ≤ e23) (he41_lo : 1 ≤ e41) (he47_lo : 1 ≤ e47)
    (hp1_53 : 53 ≤ p1) (hp2_59 : 59 ≤ p2) (hp2_ge : p1 + 2 ≤ p2)
    (hp1_pr : p1.Prime) (hp1_odd : Odd p1)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2)
    (hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 *
      sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2)) :
    211354660725 ≤ 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 := by
  by_contra hM8_small; push Not at hM8_small
  have h5_lb : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5_lo
  have h13_lb : 13 ≤ 13 ^ e13 := le_self_pow₀ (by decide) (by omega)
  have h23_lb : 23 ≤ 23 ^ e23 := le_self_pow₀ (by decide) (by omega)
  have h41_lb : 41 ≤ 41 ^ e41 := le_self_pow₀ (by decide) (by omega)
  have h47_lb : 47 ≤ 47 ^ e47 := le_self_pow₀ (by decide) (by omega)
  have hp1_lb : 53 ≤ p1 ^ a1 := le_trans hp1_53 (le_self_pow₀ (by omega) ha1_pos.ne')
  have hp2_lb : 59 ≤ p2 ^ a2 := le_trans hp2_59 (le_self_pow₀ (by omega) ha2_pos.ne')
  have he5_eq : e5 = 2 := by
    by_contra hne
    have h5 : 5 ^ 3 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) (by omega)
    have hlb : 3 * 5 ^ 3 * 13 * 23 * 41 * 47 * 53 * 59 ≤
        3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5) h13_lb) h23_lb) h41_lb) h47_lb) hp1_lb) hp2_lb
    have : 211354660725 ≤ 3 * 5 ^ 3 * 13 * 23 * 41 * 47 * 53 * 59 := by norm_num
    omega
  have he13_eq : e13 = 1 := by
    by_contra hne
    have h13 : 13 ^ 2 ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide) (by omega)
    have hlb : 3 * 5 ^ 2 * 13 ^ 2 * 23 * 41 * 47 * 53 * 59 ≤
        3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5_lb) h13) h23_lb) h41_lb) h47_lb) hp1_lb) hp2_lb
    have : 211354660725 ≤ 3 * 5 ^ 2 * 13 ^ 2 * 23 * 41 * 47 * 53 * 59 := by norm_num
    omega
  have he23_eq : e23 = 1 := by
    by_contra hne
    have h23 : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) (by omega)
    have hlb : 3 * 5 ^ 2 * 13 * 23 ^ 2 * 41 * 47 * 53 * 59 ≤
        3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5_lb) h13_lb) h23) h41_lb) h47_lb) hp1_lb) hp2_lb
    have : 211354660725 ≤ 3 * 5 ^ 2 * 13 * 23 ^ 2 * 41 * 47 * 53 * 59 := by norm_num
    omega
  have he41_eq : e41 = 1 := by
    by_contra hne
    have h41 : 41 ^ 2 ≤ 41 ^ e41 := Nat.pow_le_pow_right (by decide) (by omega)
    have hlb : 3 * 5 ^ 2 * 13 * 23 * 41 ^ 2 * 47 * 53 * 59 ≤
        3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5_lb) h13_lb) h23_lb) h41) h47_lb) hp1_lb) hp2_lb
    have : 211354660725 ≤ 3 * 5 ^ 2 * 13 * 23 * 41 ^ 2 * 47 * 53 * 59 := by norm_num
    omega
  have he47_eq : e47 = 1 := by
    by_contra hne
    have h47 : 47 ^ 2 ≤ 47 ^ e47 := Nat.pow_le_pow_right (by decide) (by omega)
    have hlb : 3 * 5 ^ 2 * 13 * 23 * 41 * 47 ^ 2 * 53 * 59 ≤
        3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5_lb) h13_lb) h23_lb) h41_lb) h47) hp1_lb) hp2_lb
    have : 211354660725 ≤ 3 * 5 ^ 2 * 13 * 23 * 41 * 47 ^ 2 * 53 * 59 := by norm_num
    omega
  have ha1_eq : a1 = 1 := by
    by_contra hne
    have hp1 : 53 ^ 2 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left hp1_53 a1)
    have hlb : 3 * 5 ^ 2 * 13 * 23 * 41 * 47 * 53 ^ 2 * 59 ≤
        3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5_lb) h13_lb) h23_lb) h41_lb) h47_lb) hp1) hp2_lb
    have : 211354660725 ≤ 3 * 5 ^ 2 * 13 * 23 * 41 * 47 * 53 ^ 2 * 59 := by norm_num
    omega
  have ha2_eq : a2 = 1 := by
    by_contra hne
    have hp2 : 59 ^ 2 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left hp2_59 a2)
    have hlb : 3 * 5 ^ 2 * 13 * 23 * 41 * 47 * 53 * 59 ^ 2 ≤
        3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5_lb) h13_lb) h23_lb) h41_lb) h47_lb) hp1_lb) hp2
    have : 211354660725 ≤ 3 * 5 ^ 2 * 13 * 23 * 41 * 47 * 53 * 59 ^ 2 := by norm_num
    omega
  subst he5_eq he13_eq he23_eq he41_eq he47_eq ha1_eq ha2_eq
  have hprod_lt : p1 * p2 < 4891 := by
    have : 43212975 * (p1 * p2) < 43212975 * 4891 := by
      have h1 : 3 * 5 ^ 2 * 13 ^ 1 * 23 ^ 1 * 41 ^ 1 * 47 ^ 1 * p1 ^ 1 * p2 ^ 1 = 43212975 * (p1 * p2) := by ring
      rw [h1] at hM8_small
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hdef_simp : 83994624 * (p1 + 1) * (p2 + 1) < 86425950 * p1 * p2 := by
    have hL : 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 23 1 * sigmaPE 41 1 * sigmaPE 47 1 *
        sigmaPE p1 1 * sigmaPE p2 1 = 83994624 * (p1 + 1) * (p2 + 1) := by simp only [sigmaPE]; ring
    have hR : 2 * (3 * 5 ^ 2 * 13 ^ 1 * 23 ^ 1 * 41 ^ 1 * 47 ^ 1 * p1 ^ 1 * p2 ^ 1) = 86425950 * p1 * p2 := by ring
    rw [hL, hR] at hM8_def
    exact hM8_def
  by_cases hp1_71 : 71 ≤ p1
  · have : 71 * 73 ≤ p1 * p2 := Nat.mul_le_mul hp1_71 (by omega)
    omega
  · rcases hp1_odd with ⟨k, rfl⟩
    have hk : k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact (by norm_num : ¬ Nat.Prime (2 * 27 + 1)) hp1_pr
    · exact (by norm_num : ¬ Nat.Prime (2 * 28 + 1)) hp1_pr
    · omega
    · omega
    · exact (by norm_num : ¬ Nat.Prime (2 * 31 + 1)) hp1_pr
    · exact (by norm_num : ¬ Nat.Prime (2 * 32 + 1)) hp1_pr
    · omega
    · exact (by norm_num : ¬ Nat.Prime (2 * 34 + 1)) hp1_pr

private lemma delta_lt_36 {e5 e13 e23 e41 e47 p1 a1 p2 a2 p3 a3 n S : ℕ}
    (he5_lo : 2 ≤ e5) (he13_lo : 1 ≤ e13) (he23_lo : 1 ≤ e23) (he41_lo : 1 ≤ e41) (he47_lo : 1 ≤ e47)
    (hp1_53 : 53 ≤ p1) (hp2_59 : 59 ≤ p2) (hp3_61 : 61 ≤ p3)
    (hp2_ge : p1 + 2 ≤ p2) (hp1_lt_p2 : p1 < p2) (hp2_lt_p3 : p2 < p3)
    (hp1_pr : p1.Prime) (hp1_odd : Odd p1) (hp2_pr : p2.Prime) (hp3_pr : p3.Prime)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3)
    (hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hS_eq : S = ∑ d ∈ n.divisors, d)
    (hS_prod : S = 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 *
      sigmaPE 47 e47 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hAb : 2 * n < S) (hNotPseudo : ¬ n.Pseudoperfect)
    (hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 *
      sigmaPE 47 e47 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2)) :
    S - 2 * n < 36 := by
  set M8 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2
  set S8 := 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 *
    sigmaPE 47 e47 * sigmaPE p1 a1 * sigmaPE p2 a2
  have hn_M8 : n = M8 * p3 ^ a3 := by rw [hn_eq]
  have hS_S8 : S = S8 * sigmaPE p3 a3 := by rw [hS_prod]
  obtain ⟨U8, hU8_eq, _, hcov8⟩ :=
    cover_M8_aux he5_lo he13_lo he23_lo he41_lo he47_lo hp1_53 hp2_59 hp1_lt_p2 hp2_lt_p3
      hp1_pr hp2_pr ha1_pos ha2_pos ha3_pos hn_eq hn_lt
  change 45825 * U8 = 37467 * M8 at hU8_eq
  change ∀ t, 36 ≤ t → t ≤ U8 → ∃ T ⊆ M8.properDivisors, ∑ d ∈ T, d = t at hcov8
  have hM8_ge : 211354660725 ≤ M8 :=
    M8_ge_211354660725_of_def he5_lo he13_lo he23_lo he41_lo he47_lo hp1_53 hp2_59 hp2_ge
      hp1_pr hp1_odd ha1_pos ha2_pos hM8_def
  have hM8_pos : 0 < M8 := lt_of_lt_of_le (by norm_num) hM8_ge
  have hp3_pos : 0 < p3 := lt_of_lt_of_le (by decide) hp3_61
  have hp3_ge2 : 2 ≤ p3 := le_trans (by decide) hp3_61
  have hp3_eq : p3 = (p3 - 1) + 1 := by omega
  have hp3_sub : 60 ≤ p3 - 1 := by omega
  have hn_pos : 0 < n := by rw [hn_M8]; exact Nat.mul_pos hM8_pos (pow_pos hp3_pos a3)
  have hU8_lift : 36 + p3 * 36 ≤ U8 + 1 := by
    have hM8_p3_lt : M8 * p3 < 10 ^ 21 := by
      have : M8 * p3 ≤ n := by
        rw [hn_M8]; exact Nat.mul_le_mul_left M8 (le_self_pow₀ (by linarith only [hp3_61]) ha3_pos.ne')
      exact lt_of_le_of_lt this hn_lt
    have hmul : 45825 * (36 + p3 * 36) * M8 ≤ 45825 * (U8 + 1) * M8 := by
      have h1 : 45825 * (36 + p3 * 36) * M8 = 45825 * 36 * M8 + 45825 * 36 * (M8 * p3) := by ring
      have h2 : 45825 * (U8 + 1) * M8 = 37467 * M8 * M8 + 45825 * M8 := by
        calc 45825 * (U8 + 1) * M8 = (45825 * U8) * M8 + 45825 * M8 := by ring
          _ = (37467 * M8) * M8 + 45825 * M8 := by rw [hU8_eq]
          _ = 37467 * M8 * M8 + 45825 * M8 := by ring
      rw [h1, h2]
      have hpart1 : 45825 * 36 * M8 ≤ 117 * M8 * M8 := by
        calc 45825 * 36 * M8 = 1649700 * M8 := by ring
          _ ≤ (117 * 211354660725) * M8 := Nat.mul_le_mul_right M8 (by norm_num)
          _ ≤ (117 * M8) * M8 := Nat.mul_le_mul_right M8 (Nat.mul_le_mul_left 117 hM8_ge)
          _ = 117 * M8 * M8 := by ring
      have hpart2 : 45825 * 36 * (M8 * p3) ≤ 37350 * M8 * M8 := by
        calc 45825 * 36 * (M8 * p3) ≤ 45825 * 36 * 10 ^ 21 :=
              Nat.mul_le_mul_left _ (le_of_lt hM8_p3_lt)
          _ ≤ 37350 * 211354660725 * 211354660725 := by norm_num
          _ ≤ 37350 * M8 * M8 := Nat.mul_le_mul (Nat.mul_le_mul_left 37350 hM8_ge) hM8_ge
      have hsum : 37350 * M8 * M8 + 117 * M8 * M8 = 37467 * M8 * M8 := by ring
      linarith only [hpart1, hpart2, hsum]
    have h2 : 45825 * (36 + p3 * 36) ≤ 45825 * (U8 + 1) :=
      Nat.le_of_mul_le_mul_right hmul hM8_pos
    exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
  set U9 := U8 * p3 ^ a3
  have hU9_eq : 45825 * U9 = 37467 * n := by
    dsimp only [U9]; rw [hn_M8]; linarith only [congrArg (· * p3 ^ a3) hU8_eq]
  have hcov9 : ∀ t, 36 ≤ t → t ≤ U9 → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
    have hp3_ndvd : ¬ p3 ∣ M8 := by
      dsimp only [M8]
      refine prime_not_dvd_mul hp3_pr (prime_not_dvd_mul hp3_pr (prime_not_dvd_mul hp3_pr
        (prime_not_dvd_mul hp3_pr (prime_not_dvd_mul hp3_pr (prime_not_dvd_mul hp3_pr
          (prime_not_dvd_mul hp3_pr
            (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp3_61, this])
            (prime_not_dvd_pow_of_lt hp3_pr (by decide) (by linarith only [hp3_61])))
            (prime_not_dvd_pow_of_lt hp3_pr (by decide) (by linarith only [hp3_61])))
            (prime_not_dvd_pow_of_lt hp3_pr (by decide) (by linarith only [hp3_61])))
            (prime_not_dvd_pow_of_lt hp3_pr (by decide) (by linarith only [hp3_61])))
            (prime_not_dvd_pow_of_lt hp3_pr (by decide) (by linarith only [hp3_61])))
          (prime_not_dvd_pow_of_lt hp3_pr hp1_pr (lt_trans hp1_lt_p2 hp2_lt_p3)))
        (prime_not_dvd_pow_of_lt hp3_pr hp2_pr hp2_lt_p3)
    rw [hn_M8]
    exact cover_mul_prime_pow hM8_pos hp3_ge2 ha3_pos (by decide) hp3_ndvd hU8_lift hcov8
  have hDelta_le_U9 : S - 2 * n ≤ U9 := by
    have hsig_lt : sigmaPE p3 a3 * (p3 - 1) < p3 ^ a3 * p3 := sigmaPE_lt_inf hp3_ge2 a3
    have hS_bd : S * (p3 - 1) < 2 * n * p3 := by
      rw [hS_S8, hn_M8]
      calc S8 * sigmaPE p3 a3 * (p3 - 1)
          = S8 * (sigmaPE p3 a3 * (p3 - 1)) := by ring
        _ ≤ S8 * (p3 ^ a3 * p3) := Nat.mul_le_mul_left S8 (le_of_lt hsig_lt)
        _ < (2 * M8) * (p3 ^ a3 * p3) :=
            Nat.mul_lt_mul_of_pos_right hM8_def (Nat.mul_pos (pow_pos hp3_pos a3) hp3_pos)
        _ = 2 * (M8 * p3 ^ a3) * p3 := by ring
    have hD_bd : (S - 2 * n) * (p3 - 1) < 2 * n := by
      have hS_add : S = 2 * n + (S - 2 * n) := (Nat.add_sub_of_le (le_of_lt hAb)).symm
      have h1 : (2 * n + (S - 2 * n)) * (p3 - 1) < 2 * n * ((p3 - 1) + 1) := by
        rw [← hS_add, ← hp3_eq]; exact hS_bd
      nlinarith only [h1]
    have h30 : 30 * (S - 2 * n) < n := by nlinarith only [hD_bd, hp3_sub]
    nlinarith only [h30, hU9_eq]
  by_contra hge; push Not at hge
  obtain ⟨T, hTsub, hTsum⟩ := hcov9 (S - 2 * n) hge hDelta_le_U9
  rw [hS_eq] at hAb hTsum
  exact hNotPseudo (pseudoperfect_of_complement hn_pos hAb hTsub hTsum)

private lemma size_bounds_8 {e5 e13 e23 e41 e47 p1 a1 p2 a2 p3 a3 n : ℕ}
    (he5_lo : 2 ≤ e5) (he13_lo : 1 ≤ e13) (he23_ge2 : 2 ≤ e23) (he41_ge2 : 2 ≤ e41) (he47_ge2 : 2 ≤ e47)
    (hp1_53 : 53 ≤ p1) (hp2_59 : 59 ≤ p2) (hp3_61 : 61 ≤ p3)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3)
    (hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) :
    (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47) * 53 * 59 * 61 < LIMIT ∧
    e5 ≤ 6 ∧ e13 ≤ 4 ∧ e23 ≤ 4 ∧ e41 ≤ 4 ∧ e47 ≤ 4 ∧ a1 ≤ 2 ∧ a2 ≤ 2 ∧ a3 ≤ 2 := by
  set M6 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47
  have h5_lb : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5_lo
  have h13_lb : 13 ≤ 13 ^ e13 := le_self_pow₀ (by decide) (by omega)
  have h23_lb : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23_ge2
  have h41_lb : 41 ^ 2 ≤ 41 ^ e41 := Nat.pow_le_pow_right (by decide) he41_ge2
  have h47_lb : 47 ^ 2 ≤ 47 ^ e47 := Nat.pow_le_pow_right (by decide) he47_ge2
  have hp1_lb : 53 ≤ p1 ^ a1 := le_trans hp1_53 (le_self_pow₀ (by omega) ha1_pos.ne')
  have hp2_lb : 59 ≤ p2 ^ a2 := le_trans hp2_59 (le_self_pow₀ (by omega) ha2_pos.ne')
  have hp3_lb : 61 ≤ p3 ^ a3 := le_trans hp3_61 (le_self_pow₀ (by omega) ha3_pos.ne')
  have hM6_tail_lt : M6 * 53 * 59 * 61 < LIMIT := by
    have : M6 * 53 * 59 * 61 ≤ n := by
      rw [hn_eq]; dsimp only [M6]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1_lb) hp2_lb) hp3_lb
    exact lt_of_le_of_lt this hn_lt
  have hM6_ge : 1915242264975 ≤ M6 := by
    dsimp only [M6]
    calc 1915242264975 = 3 * 5 ^ 2 * 13 * 23 ^ 2 * 41 ^ 2 * 47 ^ 2 := by norm_num
      _ ≤ 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left 3 h5_lb) h13_lb) h23_lb) h41_lb) h47_lb
  have he5_le6 : e5 ≤ 6 := by
    by_contra hgt; push Not at hgt
    have h5 : 5 ^ 7 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) hgt
    have hlb : 3 * 5 ^ 7 * 13 * 23 ^ 2 * 41 ^ 2 * 47 ^ 2 * 53 * 59 * 61 ≤ M6 * 53 * 59 * 61 := by
      dsimp only [M6]
      exact Nat.mul_le_mul_right 61 (Nat.mul_le_mul_right 59 (Nat.mul_le_mul_right 53
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 3 h5) h13_lb) h23_lb) h41_lb) h47_lb)))
    have : LIMIT ≤ 3 * 5 ^ 7 * 13 * 23 ^ 2 * 41 ^ 2 * 47 ^ 2 * 53 * 59 * 61 := by norm_num [LIMIT]
    omega
  have he13_le4 : e13 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have h13 : 13 ^ 5 ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide) hgt
    have hlb : 3 * 5 ^ 2 * 13 ^ 5 * 23 ^ 2 * 41 ^ 2 * 47 ^ 2 * 53 * 59 * 61 ≤ M6 * 53 * 59 * 61 := by
      dsimp only [M6]
      exact Nat.mul_le_mul_right 61 (Nat.mul_le_mul_right 59 (Nat.mul_le_mul_right 53
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 3 h5_lb) h13) h23_lb) h41_lb) h47_lb)))
    have : LIMIT ≤ 3 * 5 ^ 2 * 13 ^ 5 * 23 ^ 2 * 41 ^ 2 * 47 ^ 2 * 53 * 59 * 61 := by norm_num [LIMIT]
    omega
  have he23_le4 : e23 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have h23 : 23 ^ 5 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) hgt
    have hlb : 3 * 5 ^ 2 * 13 * 23 ^ 5 * 41 ^ 2 * 47 ^ 2 * 53 * 59 * 61 ≤ M6 * 53 * 59 * 61 := by
      dsimp only [M6]
      exact Nat.mul_le_mul_right 61 (Nat.mul_le_mul_right 59 (Nat.mul_le_mul_right 53
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 3 h5_lb) h13_lb) h23) h41_lb) h47_lb)))
    have : LIMIT ≤ 3 * 5 ^ 2 * 13 * 23 ^ 5 * 41 ^ 2 * 47 ^ 2 * 53 * 59 * 61 := by norm_num [LIMIT]
    omega
  have he41_le4 : e41 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have h41 : 41 ^ 5 ≤ 41 ^ e41 := Nat.pow_le_pow_right (by decide) hgt
    have hlb : 3 * 5 ^ 2 * 13 * 23 ^ 2 * 41 ^ 5 * 47 ^ 2 * 53 * 59 * 61 ≤ M6 * 53 * 59 * 61 := by
      dsimp only [M6]
      exact Nat.mul_le_mul_right 61 (Nat.mul_le_mul_right 59 (Nat.mul_le_mul_right 53
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 3 h5_lb) h13_lb) h23_lb) h41) h47_lb)))
    have : LIMIT ≤ 3 * 5 ^ 2 * 13 * 23 ^ 2 * 41 ^ 5 * 47 ^ 2 * 53 * 59 * 61 := by norm_num [LIMIT]
    omega
  have he47_le4 : e47 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have h47 : 47 ^ 5 ≤ 47 ^ e47 := Nat.pow_le_pow_right (by decide) hgt
    have hlb : 3 * 5 ^ 2 * 13 * 23 ^ 2 * 41 ^ 2 * 47 ^ 5 * 53 * 59 * 61 ≤ M6 * 53 * 59 * 61 := by
      dsimp only [M6]
      exact Nat.mul_le_mul_right 61 (Nat.mul_le_mul_right 59 (Nat.mul_le_mul_right 53
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 3 h5_lb) h13_lb) h23_lb) h41_lb) h47)))
    have : LIMIT ≤ 3 * 5 ^ 2 * 13 * 23 ^ 2 * 41 ^ 2 * 47 ^ 5 * 53 * 59 * 61 := by norm_num [LIMIT]
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hp1 : 53 ^ 3 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by decide) hgt)
      (Nat.pow_le_pow_left hp1_53 a1)
    have hlb : 1915242264975 * 53 ^ 3 * 59 * 61 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM6_ge hp1) hp2_lb) hp3_lb
    have : LIMIT ≤ 1915242264975 * 53 ^ 3 * 59 * 61 := by norm_num [LIMIT]
    omega
  have ha2_le2 : a2 ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hp2 : 59 ^ 3 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by decide) hgt)
      (Nat.pow_le_pow_left hp2_59 a2)
    have hlb : 1915242264975 * 53 * 59 ^ 3 * 61 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM6_ge hp1_lb) hp2) hp3_lb
    have : LIMIT ≤ 1915242264975 * 53 * 59 ^ 3 * 61 := by norm_num [LIMIT]
    omega
  have ha3_le2 : a3 ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hp3 : 61 ^ 3 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_right (by decide) hgt)
      (Nat.pow_le_pow_left hp3_61 a3)
    have hlb : 1915242264975 * 53 * 59 * 61 ^ 3 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM6_ge hp1_lb) hp2_lb) hp3
    have : LIMIT ≤ 1915242264975 * 53 * 59 * 61 ^ 3 := by norm_num [LIMIT]
    omega
  exact ⟨hM6_tail_lt, he5_le6, he13_le4, he23_le4, he41_le4, he47_le4, ha1_le2, ha2_le2, ha3_le2⟩

private lemma elim_delta_small {e5 e13 e23 e41 e47 p1 a1 p2 a2 p3 a3 n S : ℕ}
    (he5_lo : 2 ≤ e5) (he13_lo : 1 ≤ e13) (he23_ge2 : 2 ≤ e23) (he41_ge2 : 2 ≤ e41) (he47_ge2 : 2 ≤ e47)
    (hp1_53 : 53 ≤ p1) (hp2_ge : p1 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3)
    (hp2_59 : 59 ≤ p2) (hp3_61 : 61 ≤ p3)
    (hp1_pr : p1.Prime) (hp1_odd : Odd p1) (hp2_pr : p2.Prime) (hp2_odd : Odd p2)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3)
    (hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hS_prod : S = 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 *
      sigmaPE 47 e47 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT)
    (hDelta : S = 2 * n + 2 ∨ S = 2 * n + 10)
    (hM6_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47))
    (hM7_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 *
      sigmaPE p1 a1 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1))
    (hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 *
      sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2))
    (hdef_p3 : 2 ≤ a3 →
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * (p3 + 1) <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 * p3)) : False := by
  set M6 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47
  set M7 := M6 * p1 ^ a1
  set M8 := M7 * p2 ^ a2
  set S6 := 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47
  set S7 := S6 * sigmaPE p1 a1
  set S8 := S7 * sigmaPE p2 a2
  have hn_M8 : n = M8 * p3 ^ a3 := by rw [hn_eq]
  have hS_S8 : S = S8 * sigmaPE p3 a3 := by rw [hS_prod]
  have hAb : 2 * n < S := by rcases hDelta with h | h <;> omega
  obtain ⟨hM6_tail_lt, he5_le6, he13_le4, he23_le4, he41_le4, he47_le4, ha1_le2, ha2_le2, ha3_le2⟩ :=
    size_bounds_8 he5_lo he13_lo he23_ge2 he41_ge2 he47_ge2 hp1_53 hp2_59 hp3_61
      ha1_pos ha2_pos ha3_pos hn_eq hn_lt
  have hndvd_S_of : ∀ {q : ℕ}, q ∣ n → (¬ q ∣ 2) → (¬ q ∣ 10) → ¬ q ∣ S :=
    fun hqn h2 h10 => by
      rcases hDelta with h | h
      · exact not_dvd_S_of_eq hqn h h2
      · exact not_dvd_S_of_eq hqn h h10
  have h3_ndvd_S : ¬ 3 ∣ S := by
    have hM6_dvd_n : M6 ∣ n := dvd_trans ⟨p1 ^ a1, rfl⟩ (dvd_trans ⟨p2 ^ a2, rfl⟩ ⟨p3 ^ a3, hn_M8⟩)
    have hq : 3 ∣ n := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right 3 (5 ^ e5)) _) _) _) _) hM6_dvd_n
    exact hndvd_S_of hq (by decide) (by decide)
  have h25_ndvd_S : ¬ 25 ∣ S := by
    have hM6_dvd_n : M6 ∣ n := dvd_trans ⟨p1 ^ a1, rfl⟩ (dvd_trans ⟨p2 ^ a2, rfl⟩ ⟨p3 ^ a3, hn_M8⟩)
    have h25_5 : 25 ∣ 5 ^ e5 := Nat.pow_dvd_pow 5 he5_lo
    have hq : 25 ∣ n := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h25_5 3) _) _) _) _) hM6_dvd_n
    exact hndvd_S_of hq (by decide) (by decide)
  have h13_ndvd_S : ¬ 13 ∣ S := by
    have hM6_dvd_n : M6 ∣ n := dvd_trans ⟨p1 ^ a1, rfl⟩ (dvd_trans ⟨p2 ^ a2, rfl⟩ ⟨p3 ^ a3, hn_M8⟩)
    have hq : 13 ∣ n := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 13 (Nat.pos_iff_ne_zero.mp he13_lo)) _) _) _) _) hM6_dvd_n
    exact hndvd_S_of hq (by decide) (by decide)
  have h23_ndvd_S : ¬ 23 ∣ S := by
    have hM6_dvd_n : M6 ∣ n := dvd_trans ⟨p1 ^ a1, rfl⟩ (dvd_trans ⟨p2 ^ a2, rfl⟩ ⟨p3 ^ a3, hn_M8⟩)
    have hq : 23 ∣ n := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 23 (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by decide) he23_ge2))) _) _) _) hM6_dvd_n
    exact hndvd_S_of hq (by decide) (by decide)
  have h41_ndvd_S : ¬ 41 ∣ S := by
    have hM6_dvd_n : M6 ∣ n := dvd_trans ⟨p1 ^ a1, rfl⟩ (dvd_trans ⟨p2 ^ a2, rfl⟩ ⟨p3 ^ a3, hn_M8⟩)
    have hq : 41 ∣ n := dvd_trans (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 41 (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by decide) he41_ge2))) _) _) hM6_dvd_n
    exact hndvd_S_of hq (by decide) (by decide)
  have h47_ndvd_S : ¬ 47 ∣ S := by
    have hM6_dvd_n : M6 ∣ n := dvd_trans ⟨p1 ^ a1, rfl⟩ (dvd_trans ⟨p2 ^ a2, rfl⟩ ⟨p3 ^ a3, hn_M8⟩)
    have hq : 47 ∣ n := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self 47 (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by decide) he47_ge2))) _) hM6_dvd_n
    exact hndvd_S_of hq (by decide) (by decide)
  have hp1_ndvd_S : ¬ p1 ∣ S := by
    have hM7_dvd_n : M7 ∣ n := dvd_trans ⟨p2 ^ a2, rfl⟩ ⟨p3 ^ a3, hn_M8⟩
    have hq : p1 ∣ n := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self p1 ha1_pos.ne') M6) hM7_dvd_n
    exact hndvd_S_of hq
      (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp1_53, this])
      (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp1_53, this])
  have hp2_ndvd_S : ¬ p2 ∣ S := by
    have hM8_dvd_n : M8 ∣ n := ⟨p3 ^ a3, hn_M8⟩
    have hq : p2 ∣ n := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self p2 ha2_pos.ne') M7) hM8_dvd_n
    exact hndvd_S_of hq
      (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp2_59, this])
      (fun h => by have := Nat.le_of_dvd (by decide) h; linarith only [hp2_59, this])
  have hS8_dvd_S : S8 ∣ S := ⟨sigmaPE p3 a3, hS_S8⟩
  have hS7_dvd_S : S7 ∣ S := dvd_trans ⟨sigmaPE p2 a2, rfl⟩ hS8_dvd_S
  have hS6_dvd_S : S6 ∣ S := dvd_trans ⟨sigmaPE p1 a1, rfl⟩ hS7_dvd_S
  have hndvd_mod : ∀ {q X : ℕ}, X ∣ S → ¬ q ∣ S → X % q ≠ 0 := fun hXS hqS hmod =>
    hqS (dvd_trans (Nat.dvd_of_mod_eq_zero hmod) hXS)
  -- Unpack kernel sieve ok_all_m6
  have hP1_chk : checkP1List M6 S6 primes53_557 = true := by
    have hall := ok_all_m6
    unfold checkAllM6 at hall
    simp only [List.all_eq_true] at hall
    have h1 := hall e5 (mem_2_6 he5_lo he5_le6) e13 (mem_1_4 he13_lo he13_le4)
      e23 (mem_2_4 he23_ge2 he23_le4) e41 (mem_2_4 he41_ge2 he41_le4) e47 (mem_2_4 he47_ge2 he47_le4)
    unfold checkM6Step at h1
    dsimp only [M6, S6] at hM6_tail_lt hM6_def hS6_dvd_S ⊢
    split_ifs at h1 with hsz_ge hab_ge hmod_bad
    · exact absurd hM6_tail_lt (not_lt.mpr hsz_ge)
    · exact absurd hM6_def (not_lt.mpr hab_ge)
    · simp only [Bool.or_eq_true, beq_iff_eq] at hmod_bad
      rcases hmod_bad with (((((h | h) | h) | h) | h) | h)
      · exact absurd h (hndvd_mod hS6_dvd_S h3_ndvd_S)
      · exact absurd h (hndvd_mod hS6_dvd_S h25_ndvd_S)
      · exact absurd h (hndvd_mod hS6_dvd_S h13_ndvd_S)
      · exact absurd h (hndvd_mod hS6_dvd_S h23_ndvd_S)
      · exact absurd h (hndvd_mod hS6_dvd_S h41_ndvd_S)
      · exact absurd h (hndvd_mod hS6_dvd_S h47_ndvd_S)
    · exact h1
  have hM6_p1_sz : M6 * p1 * (p1 + 2) * (p1 + 4) < LIMIT := by
    have h1 : p1 ≤ p1 ^ a1 := le_self_pow₀ (by linarith only [hp1_53]) ha1_pos.ne'
    have h2 : p1 + 2 ≤ p2 ^ a2 := le_trans hp2_ge (le_self_pow₀ (by linarith only [hp2_59]) ha2_pos.ne')
    have h3 : p1 + 4 ≤ p3 ^ a3 := le_trans (by linarith only [hp2_ge, hp3_ge]) (le_self_pow₀ (by linarith only [hp3_61]) ha3_pos.ne')
    have hle : M6 * p1 * (p1 + 2) * (p1 + 4) ≤ n := by
      rw [hn_M8]; dsimp only [M8, M7]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 h1) h2) h3
    exact lt_of_le_of_lt hle hn_lt
  have hM6_p1_ab : 2 * M6 * (p1 - 1) * (p1 + 1) * (p1 + 3) < S6 * p1 * (p1 + 2) * (p1 + 4) := by
    have hs1 := sigmaPE_lt_inf (by linarith only [hp1_53] : 2 ≤ p1) a1
    have hs2 := sigmaPE_lt_inf (by linarith only [hp2_59] : 2 ≤ p2) a2
    have hs3 := sigmaPE_lt_inf (by linarith only [hp3_61] : 2 ≤ p3) a3
    have hmul_ab : 2 * M6 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
        S6 * p1 * p2 * p3 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      have hpos_p : 0 < (p1 - 1) * (p2 - 1) * (p3 - 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt (by linarith only [hp1_53]))
          (Nat.sub_pos_of_lt (by linarith only [hp2_59])))
          (Nat.sub_pos_of_lt (by linarith only [hp3_61]))
      have h1 : 2 * n * ((p1 - 1) * (p2 - 1) * (p3 - 1)) < S * ((p1 - 1) * (p2 - 1) * (p3 - 1)) :=
        Nat.mul_lt_mul_of_pos_right hAb hpos_p
      have h2 : S * ((p1 - 1) * (p2 - 1) * (p3 - 1)) ≤
          S6 * (p1 ^ a1 * p1) * (p2 ^ a2 * p2) * (p3 ^ a3 * p3) := by
        rw [hS_S8]; dsimp only [S8, S7]
        calc S6 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((p1 - 1) * (p2 - 1) * (p3 - 1))
            = S6 * (sigmaPE p1 a1 * (p1 - 1)) * (sigmaPE p2 a2 * (p2 - 1)) *
              (sigmaPE p3 a3 * (p3 - 1)) := by ring
          _ ≤ S6 * (p1 ^ a1 * p1) * (p2 ^ a2 * p2) * (p3 ^ a3 * p3) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left S6 (le_of_lt hs1))
                (le_of_lt hs2)) (le_of_lt hs3)
      have hlt := lt_of_lt_of_le h1 h2
      rw [hn_M8] at hlt; dsimp only [M8, M7] at hlt
      linarith only [hlt]
    have hab_exact : 2 * M6 * (p1 - 1) * (p2 - 1) * (p3 - 1) < S6 * p1 * p2 * p3 :=
      Nat.lt_of_mul_lt_mul_right hmul_ab
    have hm2 : p2 * (p1 + 1) ≤ (p1 + 2) * (p2 - 1) := by
      have hp2_1 : 1 ≤ p2 := by linarith only [hp2_59]
      zify [hp2_1]; nlinarith only [hp2_ge]
    have hm3 : p3 * (p1 + 3) ≤ (p1 + 4) * (p3 - 1) := by
      have h14 : p1 + 4 ≤ p3 := by linarith only [hp2_ge, hp3_ge]
      have hp3_1 : 1 ≤ p3 := by linarith only [hp3_61]
      zify [hp3_1]; nlinarith only [h14]
    have hstep : 2 * M6 * (p1 - 1) * (p1 + 1) * (p1 + 3) * ((p2 - 1) * (p3 - 1)) <
        S6 * p1 * (p1 + 2) * (p1 + 4) * ((p2 - 1) * (p3 - 1)) := by
      calc 2 * M6 * (p1 - 1) * (p1 + 1) * (p1 + 3) * ((p2 - 1) * (p3 - 1))
          = (2 * M6 * (p1 - 1) * (p2 - 1) * (p3 - 1)) * ((p1 + 1) * (p1 + 3)) := by ring
        _ < (S6 * p1 * p2 * p3) * ((p1 + 1) * (p1 + 3)) :=
            Nat.mul_lt_mul_of_pos_right hab_exact (Nat.mul_pos (by linarith only [hp1_53]) (by linarith only [hp1_53]))
        _ = S6 * p1 * (p2 * (p1 + 1)) * (p3 * (p1 + 3)) := by ring
        _ ≤ S6 * p1 * ((p1 + 2) * (p2 - 1)) * ((p1 + 4) * (p3 - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (S6 * p1) hm2) hm3
        _ = S6 * p1 * (p1 + 2) * (p1 + 4) * ((p2 - 1) * (p3 - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hstep
  have hP_sorted := checkSorted_sound primes53_557 primes53_557_sorted_chk
  have hP_ge : ∀ q ∈ primes53_557, 53 ≤ q := fun q hq =>
    ((decide_eq_true_eq.mp (List.all_eq_true.mp primes53_557_bounds_chk q hq))).1
  have hP_le : ∀ q ∈ primes53_557, q ≤ 558 := fun q hq =>
    ((decide_eq_true_eq.mp (List.all_eq_true.mp primes53_557_bounds_chk q hq))).2
  obtain ⟨rest, hrest_sorted, hrest_ge, hrest_le, hp2_rest, hA1_chk⟩ :=
    checkP1List_sound M6 S6 primes53_557 hP_sorted hP_ge hP_le hP1_chk p1 p2 (by linarith only [hp2_ge])
      (primes53_557_mem_or_big hp1_pr hp1_odd hp1_53)
      (primes53_557_mem_or_big hp2_pr hp2_odd (by linarith only [hp2_59]))
      hM6_p1_sz hM6_p1_ab
  have hM7_sz : M7 * (p1 + 2) * (p1 + 4) < LIMIT := by
    have h2 : p1 + 2 ≤ p2 ^ a2 := le_trans hp2_ge (le_self_pow₀ (by linarith only [hp2_59]) ha2_pos.ne')
    have h3 : p1 + 4 ≤ p3 ^ a3 := le_trans (by linarith only [hp2_ge, hp3_ge]) (le_self_pow₀ (by linarith only [hp3_61]) ha3_pos.ne')
    have hle : M7 * (p1 + 2) * (p1 + 4) ≤ n := by
      rw [hn_M8]; dsimp only [M8]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 h2) h3
    exact lt_of_le_of_lt hle hn_lt
  have hP2_chk : checkP2List M7 S7 p1 rest = true := by
    unfold checkA1 at hA1_chk
    rw [List.all_eq_true] at hA1_chk
    have h1 := hA1_chk a1 (mem_1_2 ha1_pos ha1_le2)
    unfold checkM7Step at h1
    dsimp only [M7, S7] at hM7_sz hM7_def hS7_dvd_S ⊢
    split_ifs at h1 with hsz_ge hab_ge hmod_bad
    · exact absurd hM7_sz (not_lt.mpr hsz_ge)
    · exact absurd hM7_def (not_lt.mpr hab_ge)
    · simp only [Bool.or_eq_true, beq_iff_eq] at hmod_bad
      rcases hmod_bad with ((((((h | h) | h) | h) | h) | h) | h)
      · exact absurd h (hndvd_mod hS7_dvd_S h3_ndvd_S)
      · exact absurd h (hndvd_mod hS7_dvd_S h25_ndvd_S)
      · exact absurd h (hndvd_mod hS7_dvd_S h13_ndvd_S)
      · exact absurd h (hndvd_mod hS7_dvd_S h23_ndvd_S)
      · exact absurd h (hndvd_mod hS7_dvd_S h41_ndvd_S)
      · exact absurd h (hndvd_mod hS7_dvd_S h47_ndvd_S)
      · exact absurd h (hndvd_mod hS7_dvd_S hp1_ndvd_S)
    · exact h1
  have hM7_p2_sz : M7 * p2 * (p2 + 2) < LIMIT := by
    have h2 : p2 ≤ p2 ^ a2 := le_self_pow₀ (by linarith only [hp2_59]) ha2_pos.ne'
    have h3 : p2 + 2 ≤ p3 ^ a3 := le_trans hp3_ge (le_self_pow₀ (by linarith only [hp3_61]) ha3_pos.ne')
    have hle : M7 * p2 * (p2 + 2) ≤ n := by
      rw [hn_M8]; dsimp only [M8]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 h2) h3
    exact lt_of_le_of_lt hle hn_lt
  have hM7_p2_ab : 2 * M7 * (p2 - 1) * (p2 + 1) < S7 * p2 * (p2 + 2) := by
    have hs2 := sigmaPE_lt_inf (by linarith only [hp2_59] : 2 ≤ p2) a2
    have hs3 := sigmaPE_lt_inf (by linarith only [hp3_61] : 2 ≤ p3) a3
    have hmul_ab : 2 * M7 * (p2 - 1) * (p3 - 1) * (p2 ^ a2 * p3 ^ a3) <
        S7 * p2 * p3 * (p2 ^ a2 * p3 ^ a3) := by
      have hpos_p : 0 < (p2 - 1) * (p3 - 1) :=
        Nat.mul_pos (Nat.sub_pos_of_lt (by linarith only [hp2_59]))
          (Nat.sub_pos_of_lt (by linarith only [hp3_61]))
      have h1 : 2 * n * ((p2 - 1) * (p3 - 1)) < S * ((p2 - 1) * (p3 - 1)) :=
        Nat.mul_lt_mul_of_pos_right hAb hpos_p
      have h2 : S * ((p2 - 1) * (p3 - 1)) ≤ S7 * (p2 ^ a2 * p2) * (p3 ^ a3 * p3) := by
        rw [hS_S8]; dsimp only [S8]
        calc S7 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((p2 - 1) * (p3 - 1))
            = S7 * (sigmaPE p2 a2 * (p2 - 1)) * (sigmaPE p3 a3 * (p3 - 1)) := by ring
          _ ≤ S7 * (p2 ^ a2 * p2) * (p3 ^ a3 * p3) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left S7 (le_of_lt hs2)) (le_of_lt hs3)
      have hlt := lt_of_lt_of_le h1 h2
      rw [hn_M8] at hlt; dsimp only [M8] at hlt
      linarith only [hlt]
    have hab_exact : 2 * M7 * (p2 - 1) * (p3 - 1) < S7 * p2 * p3 :=
      Nat.lt_of_mul_lt_mul_right hmul_ab
    have hm3 : p3 * (p2 + 1) ≤ (p2 + 2) * (p3 - 1) := by
      have hp3_1 : 1 ≤ p3 := by linarith only [hp3_61]
      zify [hp3_1]; nlinarith only [hp3_ge]
    have hstep : 2 * M7 * (p2 - 1) * (p2 + 1) * (p3 - 1) <
        S7 * p2 * (p2 + 2) * (p3 - 1) := by
      calc 2 * M7 * (p2 - 1) * (p2 + 1) * (p3 - 1)
          = (2 * M7 * (p2 - 1) * (p3 - 1)) * (p2 + 1) := by ring
        _ < (S7 * p2 * p3) * (p2 + 1) := Nat.mul_lt_mul_of_pos_right hab_exact (by linarith only [hp2_59])
        _ = S7 * p2 * (p3 * (p2 + 1)) := by ring
        _ ≤ S7 * p2 * ((p2 + 2) * (p3 - 1)) := Nat.mul_le_mul_left (S7 * p2) hm3
        _ = S7 * p2 * (p2 + 2) * (p3 - 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right hstep
  have hA2_chk : checkA2 M7 S7 p1 p2 = true :=
    checkP2List_sound M7 S7 p1 rest hrest_sorted hrest_ge hrest_le hP2_chk p2 hp2_rest hM7_p2_sz hM7_p2_ab
  have hM8_sz : M8 * (p2 + 2) < LIMIT := by
    have h3 : p2 + 2 ≤ p3 ^ a3 := le_trans hp3_ge (le_self_pow₀ (by linarith only [hp3_61]) ha3_pos.ne')
    have hle : M8 * (p2 + 2) ≤ n := by rw [hn_M8]; exact Nat.mul_le_mul_left M8 h3
    exact lt_of_le_of_lt hle hn_lt
  have hM8_chk : checkM8 M8 S8 p2 = true := by
    unfold checkA2 at hA2_chk
    rw [List.all_eq_true] at hA2_chk
    have h1 := hA2_chk a2 (mem_1_2 ha2_pos ha2_le2)
    unfold checkM8Step at h1
    dsimp only [M8, S8] at hM8_sz hM8_def hS8_dvd_S ⊢
    split_ifs at h1 with hsz_ge hab_ge hmod_bad
    · exact absurd hM8_sz (not_lt.mpr hsz_ge)
    · exact absurd hM8_def (not_lt.mpr hab_ge)
    · simp only [Bool.or_eq_true, beq_iff_eq] at hmod_bad
      rcases hmod_bad with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · exact absurd h (hndvd_mod hS8_dvd_S h3_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S h25_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S h13_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S h23_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S h41_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S h47_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S hp1_ndvd_S)
      · exact absurd h (hndvd_mod hS8_dvd_S hp2_ndvd_S)
    · exact h1
  have hdelta_for_chk :
      (S8 * sigmaPE p3 a3 = 2 * (M8 * p3 ^ a3) + 2 ∧ S8 % 5 ≠ 0) ∨
      S8 * sigmaPE p3 a3 = 2 * (M8 * p3 ^ a3) + 10 := by
    have h5_dvd_n : 5 ∣ n := by
      have hM6_dvd_n : M6 ∣ n := dvd_trans ⟨p1 ^ a1, rfl⟩ (dvd_trans ⟨p2 ^ a2, rfl⟩ ⟨p3 ^ a3, hn_M8⟩)
      exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5
          (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by decide) he5_lo))) 3) _) _) _) _) hM6_dvd_n
    rcases hDelta with h2 | h10
    · left
      refine ⟨by rw [← hS_S8, ← hn_M8]; exact h2, ?_⟩
      exact hndvd_mod hS8_dvd_S (not_dvd_S_of_eq h5_dvd_n h2 (by decide))
    · right
      rw [← hS_S8, ← hn_M8]; exact h10
  exact checkM8_sound hM8_chk hM8_def hp3_ge ha3_pos ha3_le2 (by rw [← hn_M8]; exact hn_lt)
    hdelta_for_chk hdef_p3

private lemma main_H3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hproper
  -- Unpack fixed 6-element prefix xs
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨q3, e3⟩, xs1, ⟨_, hq3, he3_lo, he3_eq⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨q5, e5⟩, xs2, ⟨_, hq5, he5_lo, _⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨q13, e13⟩, xs3, ⟨_, hq13, he13_lo, _⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨q23, e23⟩, xs4, ⟨_, hq23, he23_lo, _⟩, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨q41, e41⟩, xs5, ⟨_, hq41, he41_lo, _⟩, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨q47, e47⟩, xs6, ⟨_, hq47, he47_lo, _⟩, hxs6, rfl⟩
  have hxs6_nil : xs6 = [] := List.forall₂_nil_left_iff.mp hxs6
  subst hxs6_nil
  dsimp only at hq3 he3_lo he3_eq hq5 he5_lo hq13 he13_lo hq23 he23_lo hq41 he41_lo hq47 he47_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  subst hq3 he3 hq5 hq13 hq23 hq41 hq47
  -- Unpack 3-element tail ys
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hys_len
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨hp1_49, _, hp1_pr, hp1_odd, ha1_pos, hp2_ge, _, hp2_pr, hp2_odd, ha2_pos,
    hp3_ge, _, hp3_pr, hp3_odd, ha3_pos, _⟩
  have hp1_53 : 53 ≤ p1 := p1_ge_53 hp1_pr hp1_odd hp1_49
  have hp2_59 : 59 ≤ p2 := p2_ge_59 hp2_pr hp2_odd (by omega)
  have hp3_61 : 61 ≤ p3 := by omega
  have hp1_lt_p2 : p1 < p2 := by omega
  have hp2_lt_p3 : p2 < p3 := by omega
  have hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil]
    ring
  have htail_gt1 : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    have h1 : 1 < p1 ^ a1 := one_lt_pow₀ (by omega) (by omega)
    have h2 : 1 ≤ p2 ^ a2 := Nat.one_le_pow a2 p2 (by omega)
    have h3 : 1 ≤ p3 ^ a3 := Nat.one_le_pow a3 p3 (by omega)
    have h12 : 1 < p1 ^ a1 * p2 ^ a2 := by nlinarith only [h1, h2]
    nlinarith only [h12, h3]
  set S := ∑ d ∈ n.divisors, d
  have hS_prod : S =
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have hsum := sum_divisors_pair_list
      ([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47)] ++
       [(p1, a1), (p2, a2), (p3, a3)]) hpw hprimes
    change S = _ at hsum
    rw [hsum]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, sigmaPE]
    ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 : 0 < 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 := by positivity
    have h2 : 0 < p1 ^ a1 := pow_pos (by omega) a1
    have h3 : 0 < p2 ^ a2 := pow_pos (by omega) a2
    have h4 : 0 < p3 ^ a3 := pow_pos (by omega) a3
    positivity
  have hAb : 2 * n < S := two_mul_lt_sum_divisors_of_abundant hn_pos hweird.1
  -- Deficiency of M6, M7, M8 and M8 * p3
  have hM6_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47) := by
    set M6 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47
    have hM6_pos : 0 < M6 := by dsimp only [M6]; positivity
    have hdvd : M6 ∣ n := ⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; dsimp only [M6]; ring⟩
    have hlt : M6 < n := by
      rw [show n = M6 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) by rw [hn_eq]; dsimp only [M6]; ring]
      nlinarith only [hM6_pos, htail_gt1]
    have hdef : ∑ d ∈ M6.divisors, d < 2 * M6 :=
      sum_divisors_lt_of_deficient hM6_pos (hproper M6 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    have hsub : ([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47)] : List (ℕ × ℕ)).Sublist
        ([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47)] ++
         [(p1, a1), (p2, a2), (p3, a3)]) := List.sublist_append_left _ _
    have hprod6 : (([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47)] : List (ℕ × ℕ)).map
        fun x => x.1 ^ x.2).prod = M6 := by
      dsimp only [M6]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hsum6 : ∑ d ∈ M6.divisors, d =
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 := by
      rw [← hprod6, sum_divisors_pair_list _ (hpw.sublist hsub) (fun x hx => hprimes x (hsub.subset hx))]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]
      ring
    omega
  have hM7_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 *
      sigmaPE p1 a1 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1) := by
    set M7 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1
    have hM7_pos : 0 < M7 := by
      dsimp only [M7]
      have h1 : 0 < 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 := by positivity
      have h2 : 0 < p1 ^ a1 := pow_pos (by omega) a1
      positivity
    have hdvd : M7 ∣ n := ⟨p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; dsimp only [M7]; ring⟩
    have hlt : M7 < n := by
      have h23 : 1 < p2 ^ a2 * p3 ^ a3 := by
        have h2 : 1 < p2 ^ a2 := one_lt_pow₀ (by omega) (by omega)
        have h3 : 1 ≤ p3 ^ a3 := Nat.one_le_pow a3 p3 (by omega)
        nlinarith only [h2, h3]
      rw [show n = M7 * (p2 ^ a2 * p3 ^ a3) by rw [hn_eq]; dsimp only [M7]; ring]
      nlinarith only [hM7_pos, h23]
    have hdef : ∑ d ∈ M7.divisors, d < 2 * M7 :=
      sum_divisors_lt_of_deficient hM7_pos (hproper M7 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    have hsub : ([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47),
        (p1, a1)] : List (ℕ × ℕ)).Sublist
        ([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47)] ++
         [(p1, a1), (p2, a2), (p3, a3)]) := by
      simp only [List.cons_append, List.nil_append]
      repeat apply List.Sublist.cons_cons
      exact List.Sublist.cons _ (List.Sublist.cons _ List.Sublist.slnil)
    have hprod7 : (([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47),
        (p1, a1)] : List (ℕ × ℕ)).map fun x => x.1 ^ x.2).prod = M7 := by
      dsimp only [M7]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hsum7 : ∑ d ∈ M7.divisors, d =
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 *
        sigmaPE p1 a1 := by
      rw [← hprod7, sum_divisors_pair_list _ (hpw.sublist hsub) (fun x hx => hprimes x (hsub.subset hx))]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]
      ring
    omega
  have hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 *
      sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2) := by
    set M8 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2
    have hM8_pos : 0 < M8 := by
      dsimp only [M8]
      have h1 : 0 < 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 := by positivity
      have h2 : 0 < p1 ^ a1 := pow_pos (by omega) a1
      have h3 : 0 < p2 ^ a2 := pow_pos (by omega) a2
      positivity
    have hdvd : M8 ∣ n := ⟨p3 ^ a3, hn_eq⟩
    have hlt : M8 < n := by
      rw [hn_eq]
      have : 1 < p3 ^ a3 := one_lt_pow₀ (by omega) (by omega)
      nlinarith only [hM8_pos, this]
    have hdef : ∑ d ∈ M8.divisors, d < 2 * M8 :=
      sum_divisors_lt_of_deficient hM8_pos (hproper M8 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    have hsub : ([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47),
        (p1, a1), (p2, a2)] : List (ℕ × ℕ)).Sublist
        ([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47)] ++
         [(p1, a1), (p2, a2), (p3, a3)]) := by
      simp only [List.cons_append, List.nil_append]
      repeat apply List.Sublist.cons_cons
      exact List.Sublist.cons _ List.Sublist.slnil
    have hprod8 : (([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47),
        (p1, a1), (p2, a2)] : List (ℕ × ℕ)).map fun x => x.1 ^ x.2).prod = M8 := by
      dsimp only [M8]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hsum8 : ∑ d ∈ M8.divisors, d =
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 *
        sigmaPE p1 a1 * sigmaPE p2 a2 := by
      rw [← hprod8, sum_divisors_pair_list _ (hpw.sublist hsub) (fun x hx => hprimes x (hsub.subset hx))]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]
      ring
    omega
  -- Step 1: Delta < 36 via symbolic interval lifting
  have hDelta_lt_36 : S - 2 * n < 36 :=
    delta_lt_36 he5_lo he13_lo he23_lo he41_lo he47_lo hp1_53 hp2_59 hp3_61 hp2_ge hp1_lt_p2 hp2_lt_p3
      hp1_pr hp1_odd hp2_pr hp3_pr ha1_pos ha2_pos ha3_pos hn_eq rfl hS_prod hn_lt hAb hweird.2 hM8_def
  -- Step 2: Eliminate 7 small values via explicit 45825 proper-divisor subset sums
  have hDelta_not_small : S - 2 * n ∉ ([6, 14, 18, 22, 26, 30, 34] : List ℕ) := by
    intro hmem
    have h45825_dvd_n : 45825 ∣ n := by
      have h5 : 5 ^ 2 ∣ 5 ^ e5 := Nat.pow_dvd_pow 5 he5_lo
      have h13 : 13 ∣ 13 ^ e13 := dvd_pow_self 13 (Nat.pos_iff_ne_zero.mp he13_lo)
      have h47 : 47 ∣ 47 ^ e47 := dvd_pow_self 47 (Nat.pos_iff_ne_zero.mp he47_lo)
      have hbase : 45825 ∣ 3 * 5 ^ e5 * 13 ^ e13 * 47 ^ e47 := by
        rw [show (45825 : ℕ) = 3 * 5 ^ 2 * 13 * 47 by norm_num]
        exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 3 h5) h13) h47
      have hrew : n = (3 * 5 ^ e5 * 13 ^ e13 * 47 ^ e47) * (23 ^ e23 * 41 ^ e41 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
        rw [hn_eq]; ring
      rw [hrew]
      exact dvd_mul_of_dvd_left hbase _
    have hsp := smallMod4F_spec (S - 2 * n) hmem
    have hTsub : smallMod4F (S - 2 * n) ⊆ n.properDivisors := by
      intro d hd
      have hd3 := hsp.1 d hd
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd3.1 h45825_dvd_n,
        lt_of_lt_of_le hd3.2 (Nat.le_of_dvd hn_pos h45825_dvd_n)⟩
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb hTsub hsp.2)
  have hDelta_small : S = 2 * n + 2 ∨ S = 2 * n + 10 := by
    have h4_S : 4 ∣ S := by
      rw [show S = 4 * (sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) by rw [hS_prod]; ring]
      exact dvd_mul_right 4 _
    have hn_odd : Odd n := by
      rw [hn_eq]
      have h3 : Odd 3 := ⟨1, rfl⟩
      have h5 : Odd (5 ^ e5) := Odd.pow ⟨2, rfl⟩
      have h13 : Odd (13 ^ e13) := Odd.pow ⟨6, rfl⟩
      have h23 : Odd (23 ^ e23) := Odd.pow ⟨11, rfl⟩
      have h41 : Odd (41 ^ e41) := Odd.pow ⟨20, rfl⟩
      have h47 : Odd (47 ^ e47) := Odd.pow ⟨23, rfl⟩
      exact (((((((h3.mul h5).mul h13).mul h23).mul h41).mul h47).mul
        (Odd.pow hp1_odd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hDelta_not_small
    rcases h4_S with ⟨k4, hk4⟩
    rcases hn_odd with ⟨kn, hkn⟩
    omega
  -- Step 3: Force 2 <= e23, 2 <= e41, and 2 <= e47 from 3 not dividing S
  have h3_ndvd_S : ¬ 3 ∣ S := by
    have h3_dvd_n : 3 ∣ n :=
      ⟨5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; ring⟩
    rcases hDelta_small with h | h
    · exact not_dvd_S_of_eq h3_dvd_n h (by decide)
    · exact not_dvd_S_of_eq h3_dvd_n h (by decide)
  have he23_ge2 : 2 ≤ e23 := by
    by_contra hlt; push Not at hlt
    have he23_1 : e23 = 1 := by omega
    apply h3_ndvd_S
    have h24 : 3 ∣ sigmaPE 23 e23 := by rw [he23_1]; decide
    have hd : sigmaPE 23 e23 ∣ S := by
      rw [show S = sigmaPE 23 e23 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 41 e41 * sigmaPE 47 e47 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) by rw [hS_prod]; ring]
      exact dvd_mul_right _ _
    exact dvd_trans h24 hd
  have he41_ge2 : 2 ≤ e41 := by
    by_contra hlt; push Not at hlt
    have he41_1 : e41 = 1 := by omega
    apply h3_ndvd_S
    have h42 : 3 ∣ sigmaPE 41 e41 := by rw [he41_1]; decide
    have hd : sigmaPE 41 e41 ∣ S := by
      rw [show S = sigmaPE 41 e41 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 47 e47 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) by rw [hS_prod]; ring]
      exact dvd_mul_right _ _
    exact dvd_trans h42 hd
  have he47_ge2 : 2 ≤ e47 := by
    by_contra hlt; push Not at hlt
    have he47_1 : e47 = 1 := by omega
    apply h3_ndvd_S
    have h48 : 3 ∣ sigmaPE 47 e47 := by rw [he47_1]; decide
    have hd : sigmaPE 47 e47 ∣ S := by
      rw [show S = sigmaPE 47 e47 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) by rw [hS_prod]; ring]
      exact dvd_mul_right _ _
    exact dvd_trans h48 hd
  -- Deficiency of M8 * p3 for a3 >= 2
  have hdef_p3 : 2 ≤ a3 →
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * (p3 + 1) <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2 * p3) := by
    intro ha3_ge2
    set M8 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 * p1 ^ a1 * p2 ^ a2
    have hM8_pos : 0 < M8 := by
      dsimp only [M8]
      have h1 : 0 < 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 47 ^ e47 := by positivity
      have h2 : 0 < p1 ^ a1 := pow_pos (by omega) a1
      have h3 : 0 < p2 ^ a2 := pow_pos (by omega) a2
      positivity
    have hdvd : M8 * p3 ∣ n := by
      rw [hn_eq]; exact Nat.mul_dvd_mul_left M8 (dvd_pow_self p3 (by omega))
    have hlt : M8 * p3 < n := by
      rw [hn_eq]
      have hpow : p3 < p3 ^ a3 := by
        calc p3 = p3 ^ 1 := (pow_one p3).symm
          _ < p3 ^ a3 := Nat.pow_lt_pow_right (by omega) (by omega)
      exact Nat.mul_lt_mul_of_pos_left hpow hM8_pos
    have hdef : ∑ d ∈ (M8 * p3).divisors, d < 2 * (M8 * p3) :=
      sum_divisors_lt_of_deficient (Nat.mul_pos hM8_pos (by omega))
        (hproper (M8 * p3) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
    have hpw8p : ([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47),
        (p1, a1), (p2, a2), (p3, 1)] : List (ℕ × ℕ)).Pairwise (fun a b => a.1 < b.1) :=
      pairwise_9 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) hp1_lt_p2 hp2_lt_p3
    have hpr8p : ∀ x ∈ ([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47),
        (p1, a1), (p2, a2), (p3, 1)] : List (ℕ × ℕ)), x.1.Prime := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by decide : Nat.Prime 3)
      · exact (by decide : Nat.Prime 5)
      · exact (by decide : Nat.Prime 13)
      · exact (by decide : Nat.Prime 23)
      · exact (by decide : Nat.Prime 41)
      · exact (by decide : Nat.Prime 47)
      · exact hp1_pr
      · exact hp2_pr
      · exact hp3_pr
    have hprod8p : (([(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (47, e47),
        (p1, a1), (p2, a2), (p3, 1)] : List (ℕ × ℕ)).map fun x => x.1 ^ x.2).prod = M8 * p3 := by
      dsimp only [M8]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hsum8p : ∑ d ∈ (M8 * p3).divisors, d =
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 47 e47 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * (p3 + 1) := by
      rw [← hprod8p, sum_divisors_pair_list _ hpw8p hpr8p]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]
      ring
    omega
  exact elim_delta_small he5_lo he13_lo he23_ge2 he41_ge2 he47_ge2 hp1_53 hp2_ge hp3_ge hp2_59 hp3_61
    hp1_pr hp1_odd hp2_pr hp2_odd ha1_pos ha2_pos ha3_pos hn_eq hS_prod hn_lt hDelta_small
    hM6_def hM7_def hM8_def hdef_p3

end Erdos470NinePrimeCut49H3B

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 :=
  Erdos470NinePrimeCut49H3B.main_H3
