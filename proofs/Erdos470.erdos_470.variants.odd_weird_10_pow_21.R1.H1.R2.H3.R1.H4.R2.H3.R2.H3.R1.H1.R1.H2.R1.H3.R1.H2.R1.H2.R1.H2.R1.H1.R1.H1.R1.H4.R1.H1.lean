import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
# Proof of `OMA.R_Erdos470_..._R1_H4_R1.H1` (prefix `3 * 7^e7 * 11^e11 * 17^e17 * 23^e23 * 29^3`, cutoff 31, three tails below `10^21`)

This file proves the H1 implication:
from `closes [(3,1,true),(7,1,false),(11,1,false),(17,1,false),(23,1,false),(29,1,false),(37,1,false)] 39 2 (10^21)`
and `closes [(3,1,true),(7,1,false),(11,1,false),(17,1,false),(23,1,false),(29,1,false)] 39 3 (10^21)`,
deduce `closes [(3,1,true),(7,1,false),(11,1,false),(17,1,false),(23,1,false),(29,3,true)] 31 3 (10^21)`.

Attribution:
- Mathematical background: Erdos problem 470 on odd weird numbers; interval-lifting and search
  framework of Wenjie Fang (`arXiv:2207.12906`).
- Defining reduction: `reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.lean` (PR #283583).

Proof outline:
1. Dispatching the two antecedent `closes` clauses rules out `39 ≤ p0` and `p0 = 37`, forcing `p0 = 31`.
2. A 6912-bit divisor-sum bitmask on `3927 = 3 * 7 * 11 * 17` covers `[68, 2917]` and
   `[0, 67] \ {2, 5, 6, 9, 13, 16, 23, 26, 30, 67}`. Complete residue systems on `231` (mod `17`),
   `357` (mod `11`), and `561` (mod `7`) lift `17^(e17 - 1)`, `11^(e11 - 1)`, and `7^(e7 - 1)`.
   Coprime prime-power lifting across `23^e23, 29^3, 31^a0, p1^a1, p2^a2` (where `69 * p + 66 ≤ R`
   always holds since `3 * 7 * 11 * 17 * 23 * 29^3 * 31 * 37 > 2.52 * 10^12`) covers `[68, R]`
   on `n` with `3927 * R = 2917 * n`, forcing `E = σ(n) - 2*n < 68`.
3. Since `3 ∣ n`, `4 ∣ σ(3) ∣ σ(n)`, `3 ∣ 25260 = σ(29^3) ∣ σ(n)`, and `n` is odd, `E % 12 = 6`.
   The `3927` seed covers `18, 42, 54, 66`, and `{7, 23} ⊆ n.divisors` covers `30`, leaving `E = 6`.
4. None of `7, 11, 17, 23, 29, 31` divides `6`, so none divides `σ(n)`. For the last prime power
   `p2^a2`, `a2 = 1` solves `p2 = (cur_s - 6) / D` and `a2 ≥ 2` uniquely forces `p2 = cur_s / D + 1`.
   A binary-split kernel-checked certificate over odd `p1 ∈ [37, 4133)` across all surviving
   deficient prefixes closes every remaining case.
-/

namespace Erdos470Cut31P29E3H1

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Prime-power divisor sums and weird-number helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e * p + 1

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [sigmaPE, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    have hmul : (∑ i ∈ Finset.range (k + 1), p ^ i) * p =
        ∑ i ∈ Finset.range (k + 1), p ^ (i + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]
    rw [hmul, pow_zero]

private lemma sigmaPE_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaPE p e = ArithmeticFunction.sigma 1 (p ^ e) := by
  rw [sigmaPE_eq_sum, ArithmeticFunction.sigma_one_apply_prime_pow hp]

private lemma sigmaPE_lt_inf {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ e * p := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    rw [sigmaPE, add_mul, one_mul, pow_succ]
    have hmul : sigmaPE p k * p * (p - 1) = (sigmaPE p k * (p - 1)) * p := by ring
    rw [hmul]
    have h1 : sigmaPE p k * (p - 1) + 1 ≤ p ^ k * p := ih
    have h2 : (sigmaPE p k * (p - 1)) * p + p ≤ p ^ k * p * p := by
      calc (sigmaPE p k * (p - 1)) * p + p
          = (sigmaPE p k * (p - 1) + 1) * p := by ring
        _ ≤ (p ^ k * p) * p := Nat.mul_le_mul_right p h1
    omega

private lemma sigmaPE_lt_mono {p q a : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    sigmaPE p a * (q - 1) < p ^ a * q := by
  have hp2 : 2 ≤ p := le_trans hq hqp
  have h1 := sigmaPE_lt_inf hp2 a
  have h2 : sigmaPE p a * (p - 1) * q < p ^ a * p * q :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h3 : (q - 1) * p ≤ (p - 1) * q := by
    zify [show 1 ≤ q by omega, show 1 ≤ p by omega]
    nlinarith
  have h4 : sigmaPE p a * (q - 1) * p ≤ sigmaPE p a * (p - 1) * q := by
    calc sigmaPE p a * (q - 1) * p
        = sigmaPE p a * ((q - 1) * p) := by ring
      _ ≤ sigmaPE p a * ((p - 1) * q) := Nat.mul_le_mul_left _ h3
      _ = sigmaPE p a * (p - 1) * q := by ring
  have h5 : sigmaPE p a * (q - 1) * p < p ^ a * q * p := by
    calc sigmaPE p a * (q - 1) * p
        ≤ sigmaPE p a * (p - 1) * q := h4
      _ < p ^ a * p * q := h2
      _ = p ^ a * q * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma sigmaPE_ge_two_terms {q a : ℕ} (ha : 2 ≤ a) :
    q ^ a + q ^ (a - 1) + 1 ≤ sigmaPE q a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
  clear ha
  induction k with
  | zero =>
    show q ^ 2 + q ^ 1 + 1 ≤ ((1 * q + 1) * q + 1)
    nlinarith
  | succ k ih =>
    have hstep : sigmaPE q (k + 3) = sigmaPE q (k + 2) * q + 1 := rfl
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub] at ih
    have hmul : (q ^ (k + 2) + q ^ (k + 1) + 1) * q ≤ sigmaPE q (k + 2) * q :=
      Nat.mul_le_mul_right q ih
    have h1 : q ^ (k + 3) = q ^ (k + 2) * q := pow_succ q (k + 2)
    have h2 : q ^ (k + 2) = q ^ (k + 1) * q := pow_succ q (k + 1)
    have hsub3 : k + 3 - 1 = k + 2 := by omega
    rw [hstep, hsub3]
    nlinarith

private lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ArithmeticFunction.sigma 1 (a * b) =
      ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_eq_sum_properDivisors_add {n : ℕ} (hn : 0 < n) :
    ArithmeticFunction.sigma 1 n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [ArithmeticFunction.sigma_apply]
  have hpow : ∑ d ∈ n.divisors, d ^ 1 = ∑ d ∈ n.divisors, d :=
    Finset.sum_congr rfl fun _ _ => pow_one _
  rw [hpow, ← Nat.insert_self_properDivisors hn.ne',
    Finset.sum_insert (by simp [Nat.mem_properDivisors]), add_comm]

private lemma deficient_iff_sigma_lt {n : ℕ} (hn : 0 < n) :
    n.Deficient ↔ ArithmeticFunction.sigma 1 n < 2 * n := by
  rw [Nat.Deficient, sigma_eq_sum_properDivisors_add hn]
  omega

private def IsDivSum (n s : ℕ) : Prop :=
  ∃ S ⊆ n.divisors, ∑ d ∈ S, d = s

private lemma IsDivSum.of_dvd {a b s : ℕ} (h : IsDivSum a s) (hab : a ∣ b) (hb : 0 < b) :
    IsDivSum b s := by
  rcases h with ⟨S, hS, hsum⟩
  refine ⟨S, fun d hd => ?_, hsum⟩
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors (hS hd)).trans hab, hb.ne'⟩

private lemma not_weird_of_excess_isDivSum {n : ℕ} (hw : n.Weird)
    (hlt : ArithmeticFunction.sigma 1 n < 3 * n)
    (hs : IsDivSum n (ArithmeticFunction.sigma 1 n - 2 * n)) : False := by
  rcases hw with ⟨hab, hnp⟩
  rw [Nat.Abundant] at hab
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hab
  have hsig := sigma_eq_sum_properDivisors_add hn_pos
  rcases hs with ⟨S, hS, hsum⟩
  have hSprop : S ⊆ n.properDivisors := by
    intro d hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors (hS hd)
    have hd_le : d ≤ ∑ x ∈ S, x :=
      Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
    exact Nat.mem_properDivisors.mpr ⟨hd_dvd, by omega⟩
  apply hnp
  refine ⟨hn_pos, n.properDivisors \ S, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hSprop (f := fun x : ℕ => x)
  omega

private lemma coprime_pow_of_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)).pow a b

private lemma coprime_one_pow {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime p (q ^ b) := by
  simpa using coprime_pow_of_lt hp hq hlt (a := 1) (b := b)

private lemma coprime_pow_one {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) q := by
  simpa using coprime_pow_of_lt hp hq hlt (a := a) (b := 1)

private lemma coprime_one_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime p q :=
  (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)

private lemma not_dvd_sigma_of_not_dvd_delta {n S p : ℕ}
    (hpn : p ∣ n) (hS : 2 * n < S) (hpd : ¬ p ∣ S - 2 * n) : ¬ p ∣ S := by
  intro hpS
  apply hpd
  have h2n : p ∣ 2 * n := dvd_mul_of_dvd_right hpn 2
  exact (Nat.dvd_sub_iff_left (le_of_lt hS) h2n).mpr hpS

/- ### Part 2: Bitmask divisor-sum seed on 3927, CRS lifting (17, 11, 7), and coprime lifting -/

private def reachMask (ds : List ℕ) : ℕ :=
  ds.foldl (fun m d => m ||| (m <<< d)) 1

private lemma reachMask_foldl_sound (n : ℕ) (hn : 0 < n) :
    ∀ (ds : List ℕ) (acc : Finset ℕ) (m : ℕ),
      (∀ d ∈ acc, d ∣ n) →
      ds.Nodup →
      (∀ d ∈ ds, d ∣ n ∧ d ∉ acc) →
      (∀ s, m.testBit s = true → ∃ S ⊆ acc, ∑ x ∈ S, x = s) →
      ∀ s, (ds.foldl (fun cur d => cur ||| (cur <<< d)) m).testBit s = true →
        ∃ S ⊆ acc ∪ ds.toFinset, ∑ x ∈ S, x = s
  | [], acc, m, _, _, _, hm, s, hs => by
    simp only [List.foldl_nil, List.toFinset_nil, Finset.union_empty] at hs ⊢
    exact hm s hs
  | d :: rest, acc, m, hacc, hnd, hds, hm, s, hs => by
    rw [List.nodup_cons] at hnd
    have hd_dvd : d ∣ n := (hds d (List.mem_cons_self ..)).1
    have hd_nmem : d ∉ acc := (hds d (List.mem_cons_self ..)).2
    have hacc' : ∀ x ∈ insert d acc, x ∣ n := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hd_dvd
      · exact hacc x hx
    have hrest : ∀ x ∈ rest, x ∣ n ∧ x ∉ insert d acc := by
      intro x hx
      have h1 := hds x (List.mem_cons_of_mem d hx)
      refine ⟨h1.1, fun hx' => ?_⟩
      rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact hnd.1 hx
      · exact h1.2 hx''
    have hm' : ∀ t, (m ||| (m <<< d)).testBit t = true →
        ∃ S ⊆ insert d acc, ∑ x ∈ S, x = t := by
      intro t ht
      rw [Nat.testBit_or, Bool.or_eq_true] at ht
      rcases ht with ht1 | ht2
      · rcases hm t ht1 with ⟨S, hS, hsum⟩
        exact ⟨S, hS.trans (Finset.subset_insert d acc), hsum⟩
      · rw [Nat.testBit_shiftLeft] at ht2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht2
        rcases hm (t - d) ht2.2 with ⟨S, hS, hsum⟩
        have hd_nS : d ∉ S := fun h => hd_nmem (hS h)
        refine ⟨insert d S, Finset.insert_subset_insert d hS, ?_⟩
        rw [Finset.sum_insert hd_nS, hsum]
        omega
    have hrec := reachMask_foldl_sound n hn rest (insert d acc) (m ||| (m <<< d))
      hacc' hnd.2 hrest hm' s hs
    rcases hrec with ⟨S, hS, hsum⟩
    refine ⟨S, fun x hx => ?_, hsum⟩
    have hx' := hS hx
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx' ⊢
    tauto

private lemma reachMask_sound {n : ℕ} (hn : 0 < n) {ds : List ℕ}
    (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ n)
    {s : ℕ} (hs : (reachMask ds).testBit s = true) :
    IsDivSum n s := by
  have hm0 : ∀ t, (1 : ℕ).testBit t = true → ∃ S ⊆ (∅ : Finset ℕ), ∑ x ∈ S, x = t := by
    intro t ht
    cases t with
    | zero => exact ⟨∅, Finset.Subset.refl _, by simp⟩
    | succ k => simp [Nat.testBit_succ] at ht
  rcases reachMask_foldl_sound n hn ds ∅ 1 (by simp) hnd
      (fun d hd => ⟨hdvd d hd, by simp⟩) hm0 s hs with ⟨S, hS, hsum⟩
  refine ⟨S, fun d hd => ?_, hsum⟩
  have hmem : d ∈ ds := by
    have := hS hd
    simpa using this
  exact Nat.mem_divisors.mpr ⟨hdvd d hmem, hn.ne'⟩

private def divs3927 : List ℕ :=
  [1, 3, 7, 11, 17, 21, 33, 51, 77, 119, 187, 231, 357, 561, 1309, 3927]

private def mask3927 : ℕ := reachMask divs3927

private lemma divs3927_nodup : divs3927.Nodup := by decide

private lemma divs3927_dvd : ∀ d ∈ divs3927, d ∣ 3927 := by decide

private lemma mask3927_covers_main :
    (mask3927 >>> 68) &&& ((1 <<< 2850) - 1) = (1 <<< 2850) - 1 := by decide

private lemma mask3927_covers_18_42_54_66 :
    mask3927.testBit 18 = true ∧ mask3927.testBit 42 = true ∧
    mask3927.testBit 54 = true ∧ mask3927.testBit 66 = true := by decide

private lemma testBit_one_shiftLeft_sub_one (k i : ℕ) :
    ((1 <<< k) - 1).testBit i = decide (i < k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private lemma isDivSum_3927_main {s : ℕ} (hlo : 68 ≤ s) (hhi : s ≤ 2917) :
    IsDivSum 3927 s := by
  apply reachMask_sound (by norm_num : 0 < 3927) divs3927_nodup divs3927_dvd
  have hbit := congrArg (fun x : ℕ => x.testBit (s - 68)) mask3927_covers_main
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    show 68 + (s - 68) = s by omega] at hbit
  have hones : ((1 <<< 2850) - 1).testBit (s - 68) = true := by
    rw [testBit_one_shiftLeft_sub_one]
    exact decide_eq_true (by omega)
  rw [hones, Bool.and_true] at hbit
  exact hbit

private lemma isDivSum_3927_of_testBit {s : ℕ} (h : mask3927.testBit s = true) :
    IsDivSum 3927 s :=
  reachMask_sound (by norm_num : 0 < 3927) divs3927_nodup divs3927_dvd h

private def divs561 : List ℕ := [1, 3, 11, 17, 33, 51, 187, 561]
private def crs7_vals : List ℕ := [0, 1, 37, 3, 4, 12, 20]

private lemma crs7_ok :
    divs561.Nodup ∧ (∀ d ∈ divs561, d ∣ 561) ∧ crs7_vals.length = 7 ∧
    (List.range 7).all (fun r =>
      let v := crs7_vals.getD r 0
      v ≤ 37 && v % 7 == r && (reachMask divs561).testBit v) = true := by decide

private lemma crs7_sound (r : ℕ) (hr : r < 7) :
    ∃ v ≤ 37, v % 7 = r ∧ IsDivSum 561 v := by
  have hall := (List.all_eq_true.mp crs7_ok.2.2.2) r (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  exact ⟨crs7_vals.getD r 0, hall.1.1, hall.1.2,
    reachMask_sound (by norm_num) crs7_ok.1 crs7_ok.2.1 hall.2⟩

private def divs357 : List ℕ := [1, 3, 7, 17, 21, 51, 119, 357]
private def crs11_vals : List ℕ := [0, 1, 24, 3, 4, 27, 17, 7, 8, 20, 21]

private lemma crs11_ok :
    divs357.Nodup ∧ (∀ d ∈ divs357, d ∣ 357) ∧ crs11_vals.length = 11 ∧
    (List.range 11).all (fun r =>
      let v := crs11_vals.getD r 0
      v ≤ 27 && v % 11 == r && (reachMask divs357).testBit v) = true := by decide

private lemma crs11_sound (r : ℕ) (hr : r < 11) :
    ∃ v ≤ 27, v % 11 = r ∧ IsDivSum 357 v := by
  have hall := (List.all_eq_true.mp crs11_ok.2.2.2) r (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  exact ⟨crs11_vals.getD r 0, hall.1.1, hall.1.2,
    reachMask_sound (by norm_num) crs11_ok.1 crs11_ok.2.1 hall.2⟩

private def divs231 : List ℕ := [1, 3, 7, 11, 21, 33, 77, 231]
private def crs17_vals : List ℕ := [0, 1, 19, 3, 4, 22, 40, 7, 8, 43, 10, 11, 12, 47, 14, 15, 33]

private lemma crs17_ok :
    divs231.Nodup ∧ (∀ d ∈ divs231, d ∣ 231) ∧ crs17_vals.length = 17 ∧
    (List.range 17).all (fun r =>
      let v := crs17_vals.getD r 0
      v ≤ 47 && v % 17 == r && (reachMask divs231).testBit v) = true := by decide

private lemma crs17_sound (r : ℕ) (hr : r < 17) :
    ∃ v ≤ 47, v % 17 = r ∧ IsDivSum 231 v := by
  have hall := (List.all_eq_true.mp crs17_ok.2.2.2) r (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  exact ⟨crs17_vals.getD r 0, hall.1.1, hall.1.2,
    reachMask_sound (by norm_num) crs17_ok.1 crs17_ok.2.1 hall.2⟩

private lemma isDivSum_combine_coprime {A B p r q : ℕ}
    (hB : 0 < B) (hp : 0 < p)
    (hnd : ∀ d ∈ A.divisors, ¬ p ∣ d) (hAB : A ∣ B * p)
    (hr : IsDivSum A r) (hq : IsDivSum B q) :
    IsDivSum (B * p) (r + p * q) := by
  rcases hr with ⟨S1, hS1, hsum1⟩
  rcases hq with ⟨S2, hS2, hsum2⟩
  let S2' := S2.image (fun d => p * d)
  have hdisj : Disjoint S1 S2' := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
    exact hnd (p * y) (hS1 hx1) ⟨y, rfl⟩
  refine ⟨S1 ∪ S2', ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors (hS1 hx1)).trans hAB, (Nat.mul_pos hB hp).ne'⟩
    · rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
      have hy_dvd : y ∣ B := Nat.dvd_of_mem_divisors (hS2 hy)
      refine Nat.mem_divisors.mpr ⟨?_, (Nat.mul_pos hB hp).ne'⟩
      rcases hy_dvd with ⟨c, hc⟩
      exact ⟨c, by rw [hc]; ring⟩
  · rw [Finset.sum_union hdisj, hsum1, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h),
      ← Finset.mul_sum, hsum2]

private lemma lift_crs {A C p R vmax : ℕ}
    (hA : 0 < A) (hp : 2 ≤ p) (hC_dvd : C ∣ A) (hC_nd : ¬ p ∣ C)
    (hR_lo : vmax + p * 68 ≤ R)
    (hcrs : ∀ r < p, ∃ v ≤ vmax, v % p = r ∧ IsDivSum C v)
    (hcov : ∀ s, 68 ≤ s → s ≤ R → IsDivSum A s) :
    ∀ k s, 68 ≤ s → s ≤ p ^ k * R → IsDivSum (A * p ^ k) s := by
  intro k
  induction k with
  | zero =>
    intro s hlo hhi
    simp only [pow_zero, one_mul, mul_one] at hhi ⊢
    exact hcov s hlo hhi
  | succ a ih =>
    intro s hlo hhi
    have hp_pos : 0 < p := by omega
    by_cases hle : s ≤ p ^ a * R
    · have hdvd : A * p ^ a ∣ A * p ^ (a + 1) := by
        refine ⟨p, ?_⟩
        rw [pow_succ]; ring
      exact (ih s hlo hle).of_dvd hdvd (by positivity)
    · have hmod_lt : s % p < p := Nat.mod_lt s hp_pos
      rcases hcrs (s % p) hmod_lt with ⟨v, hv_le, hv_mod, hv_sum⟩
      have hpa_ge1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp_pos
      have hv_lt_s : v ≤ s := by
        have : vmax + p * 68 ≤ p ^ a * R := le_trans hR_lo (Nat.le_mul_of_pos_left R hpa_ge1)
        omega
      set q := (s - v) / p
      have hdvd_p : p ∣ s - v := by
        refine Nat.dvd_of_mod_eq_zero ?_
        have h1 : s = p * (s / p) + s % p := (Nat.div_add_mod s p).symm
        have h2 : v = p * (v / p) + v % p := (Nat.div_add_mod v p).symm
        have h3 : s - v = p * (s / p - v / p) := by
          have hdiv_le : v / p ≤ s / p := Nat.div_le_div_right hv_lt_s
          zify [hv_lt_s, hdiv_le]
          have h1z : (s : ℤ) = p * (s / p) + s % p := by exact_mod_cast h1
          have h2z : (v : ℤ) = p * (v / p) + v % p := by exact_mod_cast h2
          have hm : (v % p : ℤ) = s % p := by exact_mod_cast hv_mod
          nlinarith
        rw [h3]
        exact Nat.mul_mod_right p _
      have hsq : v + p * q = s := by
        have hmul : p * q = s - v := Nat.mul_div_cancel' hdvd_p
        omega
      have hq_lo : 68 ≤ q := by
        have hge : 68 * p ≤ s - v := by
          have : vmax + p * 68 ≤ p ^ a * R := le_trans hR_lo (Nat.le_mul_of_pos_left R hpa_ge1)
          omega
        have := Nat.div_le_div_right (c := p) hge
        rwa [Nat.mul_div_cancel _ hp_pos] at this
      have hq_hi : q ≤ p ^ a * R := by
        have hle' : s - v ≤ p ^ a * R * p := by
          have : p ^ (a + 1) * R = p ^ a * R * p := by rw [pow_succ]; ring
          omega
        have := Nat.div_le_div_right (c := p) hle'
        rwa [Nat.mul_div_cancel _ hp_pos] at this
      have hC_dvd_B : C ∣ A * p ^ a * p :=
        hC_dvd.trans ⟨p ^ a * p, by ring⟩
      have hc := isDivSum_combine_coprime
        (A := C) (B := A * p ^ a) (p := p) (r := v) (q := q)
        (by positivity) hp_pos
        (fun d hd hpd => hC_nd (hpd.trans (Nat.dvd_of_mem_divisors hd)))
        hC_dvd_B hv_sum (ih q hq_lo hq_hi)
      have hprod : A * p ^ a * p = A * p ^ (a + 1) := by rw [pow_succ]; ring
      rw [hprod, hsq] at hc
      exact hc

private lemma lift_coprime_pow_68 {A p R : ℕ}
    (hA : 0 < A) (hp : 2 ≤ p) (hcop : ¬ p ∣ A) (hR : 69 * p + 66 ≤ R)
    (hcov : ∀ s, 68 ≤ s → s ≤ R → IsDivSum A s) :
    ∀ k s, 68 ≤ s → s ≤ p ^ k * R → IsDivSum (A * p ^ k) s := by
  intro k
  induction k with
  | zero =>
    intro s hlo hhi
    simp only [pow_zero, one_mul, mul_one] at hhi ⊢
    exact hcov s hlo hhi
  | succ a ih =>
    intro s hlo hhi
    have hp_pos : 0 < p := by omega
    by_cases hle : s ≤ p ^ a * R
    · have hdvd : A * p ^ a ∣ A * p ^ (a + 1) := by
        refine ⟨p, ?_⟩
        rw [pow_succ]; ring
      exact (ih s hlo hle).of_dvd hdvd (by positivity)
    · set r := 68 + (s - 68) % p
      have hmod : (s - 68) % p < p := Nat.mod_lt _ hp_pos
      have hr_lo : 68 ≤ r := by omega
      have hr_hi : r ≤ R := by omega
      set k := (s - r) / p
      have hsq : r + p * k = s := by
        have hmod_le : (s - 68) % p ≤ s - 68 := Nat.mod_le _ _
        have hd : p ∣ s - r := by
          refine Nat.dvd_of_mod_eq_zero ?_
          have hs1 : s - r = (s - 68) - (s - 68) % p := by omega
          rw [hs1]
          exact Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm
        have hmul : p * k = s - r := Nat.mul_div_cancel' hd
        omega
      have hk_lo : 68 ≤ k := by
        have hpa_ge1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp_pos
        have hR_le : R ≤ p ^ a * R := Nat.le_mul_of_pos_left R hpa_ge1
        have hge : 68 * p ≤ s - r := by omega
        have := Nat.div_le_div_right (c := p) hge
        rwa [Nat.mul_div_cancel _ hp_pos] at this
      have hk_hi : k ≤ p ^ a * R := by
        have hle' : s - r ≤ p ^ a * R * p := by
          have : p ^ (a + 1) * R = p ^ a * R * p := by rw [pow_succ]; ring
          omega
        have := Nat.div_le_div_right (c := p) hle'
        rwa [Nat.mul_div_cancel _ hp_pos] at this
      have hc := isDivSum_combine_coprime
        (A := A) (B := A * p ^ a) (p := p) (r := r) (q := k)
        (by positivity) hp_pos
        (fun d hd hpd => hcop (hpd.trans (Nat.dvd_of_mem_divisors hd)))
        ⟨p ^ a * p, by ring⟩
        (hcov r hr_lo hr_hi) (ih k hk_lo hk_hi)
      have hprod : A * p ^ a * p = A * p ^ (a + 1) := by rw [pow_succ]; ring
      rw [hprod, hsq] at hc
      exact hc

/- ### Part 3: Binary-split p1-range + unique-q p2 certificate for E = 6 -/

private def okPE (p a : ℕ) : Bool :=
  let s := sigmaPE p a
  (s % 7 != 0) && (s % 11 != 0) && (s % 17 != 0) && (s % 23 != 0) && (s % 29 != 0) && (s % 31 != 0)

private def checkA2Loop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, cur_n, cur_s, q, a, qa =>
    if cur_n * qa ≥ LIMIT then true
    else
      let nn := cur_n * qa
      let ss := cur_s * sigmaPE q a
      if ss == 2 * nn + 6 then false
      else checkA2Loop fuel cur_n cur_s q (a + 1) (qa * q)

private lemma checkA2Loop_sound :
    ∀ (fuel cur_n cur_s q a qa b : ℕ),
      0 < q → qa = q ^ a → a ≤ b → cur_n * q ^ b < LIMIT →
      checkA2Loop fuel cur_n cur_s q a qa = true →
      cur_s * sigmaPE q b ≠ 2 * (cur_n * q ^ b) + 6
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [checkA2Loop] at h
  | fuel + 1, cur_n, cur_s, q, a, qa, b, hq, hqa, hab, hlt, h => by
    subst hqa
    simp only [checkA2Loop] at h
    by_cases hge : cur_n * q ^ a ≥ LIMIT
    · have hpow : q ^ a ≤ q ^ b := Nat.pow_le_pow_right hq hab
      have := Nat.mul_le_mul_left cur_n hpow
      omega
    · rw [if_neg hge] at h
      by_cases hbad : (cur_s * sigmaPE q a == 2 * (cur_n * q ^ a) + 6) = true
      · rw [if_pos hbad] at h
        exact absurd h (by decide)
      · rw [if_neg hbad] at h
        by_cases heq : b = a
        · subst heq
          simpa [beq_iff_eq] using hbad
        · exact checkA2Loop_sound fuel cur_n cur_s q (a + 1) (q ^ a * q) b hq
            (by rw [pow_succ]) (by omega) hlt h

private lemma unique_q_of_ge2_6 {cur_n cur_s q b : ℕ}
    (hcur_lt : cur_s < 2 * cur_n) (hcur_gt6 : 6 < cur_s)
    (hq2 : 2 ≤ q) (hb2 : 2 ≤ b)
    (hex : cur_s * sigmaPE q b = 2 * (cur_n * q ^ b) + 6) :
    cur_s % (2 * cur_n - cur_s) ≠ 0 ∧ q = cur_s / (2 * cur_n - cur_s) + 1 := by
  set D := 2 * cur_n - cur_s
  have hD_pos : 0 < D := by omega
  have h2n : 2 * cur_n = cur_s + D := by omega
  have hqb_eq : q ^ b = q * q ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
    ring
  have hge2 := sigmaPE_ge_two_terms (q := q) hb2
  have hlo_mul : cur_s * q ^ (b - 1) < D * q * q ^ (b - 1) := by
    have h1 : cur_s * (q ^ b + q ^ (b - 1) + 1) ≤ cur_s * sigmaPE q b :=
      Nat.mul_le_mul_left cur_s hge2
    have h2 : 2 * (cur_n * q ^ b) = cur_s * q ^ b + D * q ^ b := by
      calc 2 * (cur_n * q ^ b) = (2 * cur_n) * q ^ b := by ring
        _ = (cur_s + D) * q ^ b := by rw [h2n]
        _ = cur_s * q ^ b + D * q ^ b := by ring
    have h3 : cur_s * q ^ (b - 1) < D * q ^ b := by nlinarith
    rw [hqb_eq] at h3
    calc cur_s * q ^ (b - 1) < D * (q * q ^ (b - 1)) := h3
      _ = D * q * q ^ (b - 1) := by ring
  have hlo : cur_s < D * q := Nat.lt_of_mul_lt_mul_right hlo_mul
  have hhi_mul : (2 * cur_n * (q - 1)) * q ^ b < (cur_s * q) * q ^ b := by
    have hsig_lt := sigmaPE_lt_inf hq2 b
    have h2 : 2 * (cur_n * q ^ b) * (q - 1) ≤ cur_s * sigmaPE q b * (q - 1) :=
      Nat.mul_le_mul_right (q - 1) (by omega)
    have h3 : cur_s * (sigmaPE q b * (q - 1)) < cur_s * (q ^ b * q) :=
      Nat.mul_lt_mul_of_pos_left hsig_lt (by omega)
    calc (2 * cur_n * (q - 1)) * q ^ b
        = 2 * (cur_n * q ^ b) * (q - 1) := by ring
      _ ≤ cur_s * sigmaPE q b * (q - 1) := h2
      _ = cur_s * (sigmaPE q b * (q - 1)) := by ring
      _ < cur_s * (q ^ b * q) := h3
      _ = (cur_s * q) * q ^ b := by ring
  have hhi' : 2 * cur_n * (q - 1) < cur_s * q := Nat.lt_of_mul_lt_mul_right hhi_mul
  have hhi : D * q < cur_s + D := by
    have hq1 : 1 ≤ q := by omega
    zify [hq1] at hhi' ⊢
    have h2nz : (2 : ℤ) * cur_n = cur_s + D := by exact_mod_cast h2n
    nlinarith
  have hmod_ne : cur_s % D ≠ 0 := by
    intro h0
    have hdm : D * (cur_s / D) = cur_s := by
      have := Nat.div_add_mod cur_s D
      omega
    have hgt : cur_s / D < q := Nat.lt_of_mul_lt_mul_left (by omega : D * (cur_s / D) < D * q)
    have hle : cur_s / D + 1 ≤ q := hgt
    have : D * (cur_s / D + 1) ≤ D * q := Nat.mul_le_mul_left D hle
    have : D * (cur_s / D + 1) = cur_s + D := by rw [mul_add, mul_one, hdm]
    omega
  have hq_eq : q = cur_s / D + 1 := by
    have hdiv_le : D * (cur_s / D) ≤ cur_s := Nat.mul_div_le cur_s D
    have hlt1 : cur_s / D < q := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hdiv_le hlo)
    have hdiv_gt : cur_s < D * (cur_s / D + 1) := by
      have := Nat.lt_div_mul_add (a := cur_s) hD_pos
      nlinarith
    have hlt2 : q < cur_s / D + 2 := by
      have : D * q < D * (cur_s / D + 2) := by
        have heq : D * (cur_s / D + 2) = D * (cur_s / D + 1) + D := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    omega
  exact ⟨hmod_ne, hq_eq⟩

private def checkLast (cur_n cur_s q0 : ℕ) : Bool :=
  if cur_s ≥ 2 * cur_n then true
  else if cur_s ≤ 6 then false
  else
    let D := 2 * cur_n - cur_s
    let a1_ok :=
      if (cur_s - 6) % D == 0 then
        let q := (cur_s - 6) / D
        !(decide (q ≥ q0) && decide (cur_n * q < LIMIT) && okPE q 1)
      else true
    let a2_ok :=
      if cur_s % D == 0 then true
      else
        let q := cur_s / D + 1
        if q < q0 then true
        else checkA2Loop 14 cur_n cur_s q 2 (q * q)
    a1_ok && a2_ok

private lemma checkLast_sound {cur_n cur_s q0 q b : ℕ}
    (hq0_le : q0 ≤ q) (hq2 : 2 ≤ q) (hb1 : 1 ≤ b)
    (hok : okPE q b = true)
    (hlt : cur_n * q ^ b < LIMIT)
    (hdef : cur_s < 2 * cur_n)
    (hex : cur_s * sigmaPE q b = 2 * (cur_n * q ^ b) + 6)
    (hchk : checkLast cur_n cur_s q0 = true) : False := by
  unfold checkLast at hchk
  rw [if_neg (by omega : ¬ cur_s ≥ 2 * cur_n)] at hchk
  have hcur_gt6 : 6 < cur_s := by
    by_contra hle6
    rw [if_pos (by omega : cur_s ≤ 6)] at hchk
    exact absurd hchk (by decide)
  rw [if_neg (by omega : ¬ cur_s ≤ 6), Bool.and_eq_true] at hchk
  rcases hchk with ⟨ha1_ok, ha2_ok⟩
  set D := 2 * cur_n - cur_s
  have hD_pos : 0 < D := by omega
  by_cases hb : b = 1
  · subst hb
    have hsig1 : sigmaPE q 1 = q + 1 := by simp [sigmaPE]
    rw [hsig1, pow_one] at hex
    rw [pow_one] at hlt
    have hmul : D * q = cur_s - 6 := by
      have h_eq : cur_s = D * q + 6 := by
        dsimp only [D]
        zify [hdef.le] at hex ⊢
        nlinarith
      omega
    have hmod0 : (cur_s - 6) % D = 0 := Nat.mod_eq_zero_of_dvd ⟨q, hmul.symm⟩
    have hdiv_eq : (cur_s - 6) / D = q := by
      rw [← hmul, Nat.mul_div_cancel_left q hD_pos]
    have hcond : ((cur_s - 6) % D == 0) = true := beq_iff_eq.mpr hmod0
    rw [if_pos hcond, hdiv_eq] at ha1_ok
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      not_le, not_lt] at ha1_ok
    rcases ha1_ok with (h1 | h2) | h3
    · omega
    · omega
    · rw [hok] at h3; cases h3
  · have hb2 : 2 ≤ b := by omega
    have huniq := unique_q_of_ge2_6 hdef hcur_gt6 hq2 hb2 hex
    have hmod_f : ¬ (cur_s % D == 0) = true := by
      simp only [beq_iff_eq]; exact huniq.1
    rw [if_neg hmod_f, ← huniq.2, if_neg (by omega : ¬ q < q0)] at ha2_ok
    exact checkA2Loop_sound 14 cur_n cur_s q 2 (q * q) b (by omega) (by ring) hb2 hlt ha2_ok hex

private def checkExpLoop (k : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, p, mp_rest, cur_n, cur_s, a, pa =>
    if cur_n * pa * mp_rest ≥ LIMIT then true
    else
      (if okPE p a then k (cur_n * pa) (cur_s * sigmaPE p a) else true) &&
      checkExpLoop k fuel p mp_rest cur_n cur_s (a + 1) (pa * p)

private lemma checkExpLoop_sound (k : ℕ → ℕ → Bool) :
    ∀ (fuel p mp_rest cur_n cur_s a pa b : ℕ),
      0 < p → pa = p ^ a → a ≤ b →
      cur_n * p ^ b * mp_rest < LIMIT →
      okPE p b = true →
      checkExpLoop k fuel p mp_rest cur_n cur_s a pa = true →
      k (cur_n * p ^ b) (cur_s * sigmaPE p b) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [checkExpLoop] at h
  | fuel + 1, p, mp_rest, cur_n, cur_s, a, pa, b, hp, hpa, hab, hlt, hok, h => by
    subst hpa
    simp only [checkExpLoop] at h
    by_cases hge : cur_n * p ^ a * mp_rest ≥ LIMIT
    · have hpow : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp hab
      have := Nat.mul_le_mul_right mp_rest (Nat.mul_le_mul_left cur_n hpow)
      omega
    · rw [if_neg hge, Bool.and_eq_true] at h
      by_cases heq : b = a
      · subst heq
        simpa [hok] using h.1
      · exact checkExpLoop_sound k fuel p mp_rest cur_n cur_s (a + 1) (p ^ a * p) b
          hp (by rw [pow_succ]) (by omega) hlt hok h.2

private def checkP1Range (cur_n cur_s : ℕ) : ℕ → ℕ → Bool
  | 0, p0 =>
    if cur_n * p0 * (p0 + 2) ≥ LIMIT || cur_s * p0 * (p0 + 2) ≤ 2 * cur_n * (p0 - 1) * (p0 + 1) then true
    else checkExpLoop (fun n1 s1 => checkLast n1 s1 (p0 + 2)) 12 p0 (p0 + 2) cur_n cur_s 1 p0
  | d + 1, p0 =>
    if cur_n * p0 * (p0 + 2) ≥ LIMIT || cur_s * p0 * (p0 + 2) ≤ 2 * cur_n * (p0 - 1) * (p0 + 1) then true
    else checkP1Range cur_n cur_s d p0 && checkP1Range cur_n cur_s d (p0 + 2 * 2 ^ d)

private lemma p1_prune_sound {cur_n cur_s p0 p1 a1 p2 a2 : ℕ}
    (hp02 : 2 ≤ p0) (h1 : p0 ≤ p1) (h12 : p1 + 2 ≤ p2)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hlt : cur_n * p1 ^ a1 * p2 ^ a2 < LIMIT)
    (hex : cur_s * sigmaPE p1 a1 * sigmaPE p2 a2 = 2 * (cur_n * p1 ^ a1 * p2 ^ a2) + 6)
    (hprune : (cur_n * p0 * (p0 + 2) ≥ LIMIT ||
      cur_s * p0 * (p0 + 2) ≤ 2 * cur_n * (p0 - 1) * (p0 + 1)) = true) : False := by
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hprune
  rcases hprune with hsz | hab
  · have hp1_ge : p0 ≤ p1 ^ a1 := le_trans h1 (Nat.le_self_pow (by omega) p1)
    have hp2_ge : p0 + 2 ≤ p2 ^ a2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have hmul : cur_n * p0 * (p0 + 2) ≤ cur_n * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left cur_n hp1_ge) hp2_ge
    omega
  · have hs1 : sigmaPE p1 a1 * (p0 - 1) < p1 ^ a1 * p0 := sigmaPE_lt_mono hp02 h1
    have hs2 : sigmaPE p2 a2 * (p0 + 1) < p2 ^ a2 * (p0 + 2) := by
      have := sigmaPE_lt_mono (p := p2) (q := p0 + 2) (a := a2) (by omega) (by omega)
      simpa [Nat.add_sub_cancel] using this
    have hprod : (sigmaPE p1 a1 * (p0 - 1)) * (sigmaPE p2 a2 * (p0 + 1)) ≤
        (p1 ^ a1 * p0) * (p2 ^ a2 * (p0 + 2)) :=
      Nat.mul_le_mul hs1.le hs2.le
    have hmul_s : cur_s * ((sigmaPE p1 a1 * (p0 - 1)) * (sigmaPE p2 a2 * (p0 + 1))) ≤
        cur_s * ((p1 ^ a1 * p0) * (p2 ^ a2 * (p0 + 2))) :=
      Nat.mul_le_mul_left cur_s hprod
    have hmul_ab : (cur_s * p0 * (p0 + 2)) * (p1 ^ a1 * p2 ^ a2) ≤
        (2 * cur_n * (p0 - 1) * (p0 + 1)) * (p1 ^ a1 * p2 ^ a2) :=
      Nat.mul_le_mul_right _ hab
    have hcomb : (cur_s * sigmaPE p1 a1 * sigmaPE p2 a2) * ((p0 - 1) * (p0 + 1)) ≤
        (2 * (cur_n * p1 ^ a1 * p2 ^ a2)) * ((p0 - 1) * (p0 + 1)) := by
      calc (cur_s * sigmaPE p1 a1 * sigmaPE p2 a2) * ((p0 - 1) * (p0 + 1))
          = cur_s * ((sigmaPE p1 a1 * (p0 - 1)) * (sigmaPE p2 a2 * (p0 + 1))) := by ring
        _ ≤ cur_s * ((p1 ^ a1 * p0) * (p2 ^ a2 * (p0 + 2))) := hmul_s
        _ = (cur_s * p0 * (p0 + 2)) * (p1 ^ a1 * p2 ^ a2) := by ring
        _ ≤ (2 * cur_n * (p0 - 1) * (p0 + 1)) * (p1 ^ a1 * p2 ^ a2) := hmul_ab
        _ = (2 * (cur_n * p1 ^ a1 * p2 ^ a2)) * ((p0 - 1) * (p0 + 1)) := by ring
    have hpos : 0 < (p0 - 1) * (p0 + 1) := Nat.mul_pos (by omega) (by omega)
    have hle := Nat.le_of_mul_le_mul_right hcomb hpos
    omega

private lemma checkP1Range_sound (cur_n cur_s : ℕ) :
    ∀ (d p0 p1 a1 p2 a2 : ℕ),
      2 ≤ p0 → Odd p0 → Odd p1 → p0 ≤ p1 → p1 < p0 + 2 * 2 ^ d →
      p1 + 2 ≤ p2 → 1 ≤ a1 → 1 ≤ a2 →
      okPE p1 a1 = true → okPE p2 a2 = true →
      cur_n * p1 ^ a1 * p2 ^ a2 < LIMIT →
      cur_s * sigmaPE p1 a1 < 2 * (cur_n * p1 ^ a1) →
      cur_s * sigmaPE p1 a1 * sigmaPE p2 a2 = 2 * (cur_n * p1 ^ a1 * p2 ^ a2) + 6 →
      checkP1Range cur_n cur_s d p0 = true → False
  | 0, p0, p1, a1, p2, a2, hp02, hp0o, hp1o, hle, hlt_hi, h12, ha1, ha2, hok1, hok2, hlt, hdef1, hex, h => by
    simp only [checkP1Range] at h
    by_cases hprune : (cur_n * p0 * (p0 + 2) ≥ LIMIT ||
        cur_s * p0 * (p0 + 2) ≤ 2 * cur_n * (p0 - 1) * (p0 + 1)) = true
    · exact p1_prune_sound hp02 hle h12 ha1 ha2 hlt hex hprune
    · rw [if_neg hprune] at h
      have heq : p1 = p0 := by
        rcases hp0o with ⟨k1, rfl⟩; rcases hp1o with ⟨k2, rfl⟩
        simp only [pow_zero, mul_one] at hlt_hi
        omega
      subst heq
      have hlt_exp : cur_n * p1 ^ a1 * (p1 + 2) < LIMIT := by
        have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans h12 (Nat.le_self_pow (by omega) p2)
        have h1 : cur_n * p1 ^ a1 * (p1 + 2) ≤ cur_n * p1 ^ a1 * p2 ^ a2 :=
          Nat.mul_le_mul_left _ hp2_ge
        exact lt_of_le_of_lt h1 hlt
      have hlast := checkExpLoop_sound (fun n1 s1 => checkLast n1 s1 (p1 + 2)) 12 p1 (p1 + 2)
        cur_n cur_s 1 p1 a1 (by omega) (by rw [pow_one]) ha1 hlt_exp hok1 h
      exact checkLast_sound h12 (by omega) ha2 hok2 hlt hdef1 hex hlast
  | d + 1, p0, p1, a1, p2, a2, hp02, hp0o, hp1o, hle, hlt_hi, h12, ha1, ha2, hok1, hok2, hlt, hdef1, hex, h => by
    simp only [checkP1Range] at h
    by_cases hprune : (cur_n * p0 * (p0 + 2) ≥ LIMIT ||
        cur_s * p0 * (p0 + 2) ≤ 2 * cur_n * (p0 - 1) * (p0 + 1)) = true
    · exact p1_prune_sound hp02 hle h12 ha1 ha2 hlt hex hprune
    · rw [if_neg hprune, Bool.and_eq_true] at h
      by_cases hmid : p1 < p0 + 2 * 2 ^ d
      · exact checkP1Range_sound cur_n cur_s d p0 p1 a1 p2 a2
          hp02 hp0o hp1o hle hmid h12 ha1 ha2 hok1 hok2 hlt hdef1 hex h.1
      · have hodd_mid : Odd (p0 + 2 * 2 ^ d) := by
          rcases hp0o with ⟨k, rfl⟩
          exact ⟨k + 2 ^ d, by ring⟩
        have hlt_right : p1 < (p0 + 2 * 2 ^ d) + 2 * 2 ^ d := by
          rw [pow_succ] at hlt_hi
          omega
        exact checkP1Range_sound cur_n cur_s d (p0 + 2 * 2 ^ d) p1 a1 p2 a2
          (by omega) hodd_mid hp1o (by omega) hlt_right h12 ha1 ha2 hok1 hok2 hlt hdef1 hex h.2

private def checkPrefixHalf (pStart : ℕ) (cur_n cur_s : ℕ) : Bool :=
  if cur_s ≥ 2 * cur_n then true
  else checkP1Range cur_n cur_s 10 pStart

private def checkPrefixEnd (cur_n cur_s : ℕ) : Bool :=
  if cur_s ≥ 2 * cur_n then true
  else
    let pEnd := 4133
    cur_n * pEnd * (pEnd + 2) ≥ LIMIT || cur_s * pEnd * (pEnd + 2) ≤ 2 * cur_n * (pEnd - 1) * (pEnd + 1)

private def checkPrefixFull (cur_n cur_s : ℕ) : Bool :=
  checkPrefixEnd cur_n cur_s && checkPrefixHalf 37 cur_n cur_s && checkPrefixHalf 2085 cur_n cur_s

private lemma checkPrefix_sound {cur_n cur_s p1 a1 p2 a2 : ℕ}
    (h37 : 37 ≤ p1) (ho1 : Odd p1) (h12 : p1 + 2 ≤ p2)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hok1 : okPE p1 a1 = true) (hok2 : okPE p2 a2 = true)
    (hlt : cur_n * p1 ^ a1 * p2 ^ a2 < LIMIT)
    (hdef0 : cur_s < 2 * cur_n)
    (hdef1 : cur_s * sigmaPE p1 a1 < 2 * (cur_n * p1 ^ a1))
    (hex : cur_s * sigmaPE p1 a1 * sigmaPE p2 a2 = 2 * (cur_n * p1 ^ a1 * p2 ^ a2) + 6)
    (hend : checkPrefixEnd cur_n cur_s = true)
    (hlo : checkPrefixHalf 37 cur_n cur_s = true)
    (hhi : checkPrefixHalf 2085 cur_n cur_s = true) : False := by
  unfold checkPrefixEnd at hend
  unfold checkPrefixHalf at hlo hhi
  rw [if_neg (by omega : ¬ cur_s ≥ 2 * cur_n)] at hend hlo hhi
  by_cases h1 : p1 < 2085
  · exact checkP1Range_sound cur_n cur_s 10 37 p1 a1 p2 a2
      (by norm_num) ⟨18, rfl⟩ ho1 h37 (by omega) h12 ha1 ha2 hok1 hok2 hlt hdef1 hex hlo
  · by_cases h2 : p1 < 4133
    · exact checkP1Range_sound cur_n cur_s 10 2085 p1 a1 p2 a2
        (by norm_num) ⟨1042, rfl⟩ ho1 (by omega) (by omega) h12 ha1 ha2 hok1 hok2 hlt hdef1 hex hhi
    · exact p1_prune_sound (p0 := 4133) (by norm_num) (by omega) h12 ha1 ha2 hlt hex hend

private def checkFromE17 (k : ℕ → ℕ → Bool) (n11 s11 : ℕ) : Bool :=
  checkExpLoop (fun n17 s17 =>
    checkExpLoop (fun n23 s23 =>
      checkExpLoop k 10 31 (37 * 41) n23 s23 1 31)
      10 23 (31 * 37 * 41) n17 s17 1 23)
    10 17 (23 * 31 * 37 * 41) n11 s11 1 17

private def checkE7E11 (k : ℕ → ℕ → Bool) (e7 e11 : ℕ) : Bool :=
  checkFromE17 k (3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11) (4 * 25260 * sigmaPE 7 e7 * sigmaPE 11 e11)

private def checkE7Tail (k : ℕ → ℕ → Bool) (e7 e11Start : ℕ) : Bool :=
  checkExpLoop (checkFromE17 k) 12 11 (17 * 23 * 31 * 37 * 41)
    (3 * 29 ^ 3 * 7 ^ e7) (4 * 25260 * sigmaPE 7 e7) e11Start (11 ^ e11Start)

-- Split certificates so every single `decide` runs in < 2 seconds:
private lemma chk_1_1_end : checkE7E11 checkPrefixEnd 1 1 = true := by decide
private lemma chk_1_1_lo : checkE7E11 (checkPrefixHalf 37) 1 1 = true := by decide
private lemma chk_1_1_hi : checkE7E11 (checkPrefixHalf 2085) 1 1 = true := by decide
private lemma chk_1_3_end : checkE7E11 checkPrefixEnd 1 3 = true := by decide
private lemma chk_1_3_lo : checkE7E11 (checkPrefixHalf 37) 1 3 = true := by decide
private lemma chk_1_3_hi : checkE7E11 (checkPrefixHalf 2085) 1 3 = true := by decide
private lemma chk_1_4_full : checkE7E11 checkPrefixFull 1 4 = true := by decide
private lemma chk_1_6p_full : checkE7Tail checkPrefixFull 1 6 = true := by decide

private lemma chk_2_1_end : checkE7E11 checkPrefixEnd 2 1 = true := by decide
private lemma chk_2_1_lo : checkE7E11 (checkPrefixHalf 37) 2 1 = true := by decide
private lemma chk_2_1_hi : checkE7E11 (checkPrefixHalf 2085) 2 1 = true := by decide
private lemma chk_2_3p_full : checkE7Tail checkPrefixFull 2 3 = true := by decide

private lemma chk_3_full : checkE7Tail checkPrefixFull 3 1 = true := by decide
private lemma chk_4_full : checkE7Tail checkPrefixFull 4 1 = true := by decide
private lemma chk_5_full : checkE7Tail checkPrefixFull 5 1 = true := by decide
private lemma chk_7_full : checkE7Tail checkPrefixFull 7 1 = true := by decide
private lemma chk_8_full : checkE7Tail checkPrefixFull 8 1 = true := by decide

private lemma from_full_to_parts {k_n k_s : ℕ}
    (h : checkPrefixFull k_n k_s = true) :
    checkPrefixEnd k_n k_s = true ∧ checkPrefixHalf 37 k_n k_s = true ∧ checkPrefixHalf 2085 k_n k_s = true := by
  unfold checkPrefixFull at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma checkFromE17_sound {k : ℕ → ℕ → Bool} {n11 s11 e17 e23 a0 : ℕ}
    (he17 : 1 ≤ e17) (he23 : 1 ≤ e23) (ha0 : 1 ≤ a0)
    (hok17 : okPE 17 e17 = true) (hok23 : okPE 23 e23 = true) (hok31 : okPE 31 a0 = true)
    (hlt17 : n11 * 17 ^ e17 * (23 * 31 * 37 * 41) < LIMIT)
    (hlt23 : n11 * 17 ^ e17 * 23 ^ e23 * (31 * 37 * 41) < LIMIT)
    (hlt31 : n11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0 * (37 * 41) < LIMIT)
    (hchk : checkFromE17 k n11 s11 = true) :
    k (n11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0)
      (s11 * sigmaPE 17 e17 * sigmaPE 23 e23 * sigmaPE 31 a0) = true := by
  unfold checkFromE17 at hchk
  have h1 := checkExpLoop_sound _ 10 17 (23 * 31 * 37 * 41) n11 s11 1 17 e17
    (by norm_num) (by ring) he17 hlt17 hok17 hchk
  have h2 := checkExpLoop_sound _ 10 23 (31 * 37 * 41) (n11 * 17 ^ e17) (s11 * sigmaPE 17 e17) 1 23 e23
    (by norm_num) (by ring) he23 hlt23 hok23 h1
  exact checkExpLoop_sound k 10 31 (37 * 41)
    (n11 * 17 ^ e17 * 23 ^ e23) (s11 * sigmaPE 17 e17 * sigmaPE 23 e23) 1 31 a0
    (by norm_num) (by ring) ha0 hlt31 hok31 h2

private lemma checkE7_dispatch {e7 e11 e17 e23 a0 : ℕ}
    (he7 : 1 ≤ e7) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17) (he23 : 1 ≤ e23) (ha0 : 1 ≤ a0)
    (hok7 : okPE 7 e7 = true) (hok11 : okPE 11 e11 = true)
    (hok17 : okPE 17 e17 = true) (hok23 : okPE 23 e23 = true) (hok31 : okPE 31 a0 = true)
    (hlt7 : 3 * 29 ^ 3 * 7 ^ e7 * (11 * 17 * 23 * 31 * 37 * 41) < LIMIT)
    (hlt11 : 3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * (17 * 23 * 31 * 37 * 41) < LIMIT)
    (hlt17 : 3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * (23 * 31 * 37 * 41) < LIMIT)
    (hlt23 : 3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * (31 * 37 * 41) < LIMIT)
    (hlt31 : 3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0 * (37 * 41) < LIMIT) :
    let n0 := 3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0
    let s0 := 4 * 25260 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * sigmaPE 31 a0
    checkPrefixEnd n0 s0 = true ∧ checkPrefixHalf 37 n0 s0 = true ∧ checkPrefixHalf 2085 n0 s0 = true := by
  have he7_le9 : e7 ≤ 9 := by
    by_contra hgt
    have hge10 : 10 ≤ e7 := by omega
    have hpow : 7 ^ 10 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by norm_num) hge10
    have h1 : 3 * 29 ^ 3 * 7 ^ 10 * (11 * 17 * 23 * 31 * 37 * 41) ≤
        3 * 29 ^ 3 * 7 ^ e7 * (11 * 17 * 23 * 31 * 37 * 41) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    have hlim : LIMIT ≤ 3 * 29 ^ 3 * 7 ^ 10 * (11 * 17 * 23 * 31 * 37 * 41) := by
      unfold LIMIT; norm_num
    omega
  have run_full : ∀ (h : checkFromE17 checkPrefixFull (3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11)
      (4 * 25260 * sigmaPE 7 e7 * sigmaPE 11 e11) = true),
      checkPrefixEnd (3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0)
        (4 * 25260 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * sigmaPE 31 a0) = true ∧
      checkPrefixHalf 37 (3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0)
        (4 * 25260 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * sigmaPE 31 a0) = true ∧
      checkPrefixHalf 2085 (3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0)
        (4 * 25260 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * sigmaPE 31 a0) = true :=
    fun h => from_full_to_parts (checkFromE17_sound he17 he23 ha0 hok17 hok23 hok31 hlt17 hlt23 hlt31 h)
  interval_cases e7
  · -- e7 = 1
    by_cases h11_1 : e11 = 1
    · subst h11_1
      exact ⟨checkFromE17_sound he17 he23 ha0 hok17 hok23 hok31 hlt17 hlt23 hlt31 chk_1_1_end,
             checkFromE17_sound he17 he23 ha0 hok17 hok23 hok31 hlt17 hlt23 hlt31 chk_1_1_lo,
             checkFromE17_sound he17 he23 ha0 hok17 hok23 hok31 hlt17 hlt23 hlt31 chk_1_1_hi⟩
    · by_cases h11_2 : e11 = 2
      · subst h11_2; exfalso; have hb : okPE 11 2 = false := by decide
        rw [hb] at hok11; cases hok11
      · by_cases h11_3 : e11 = 3
        · subst h11_3
          exact ⟨checkFromE17_sound he17 he23 ha0 hok17 hok23 hok31 hlt17 hlt23 hlt31 chk_1_3_end,
                 checkFromE17_sound he17 he23 ha0 hok17 hok23 hok31 hlt17 hlt23 hlt31 chk_1_3_lo,
                 checkFromE17_sound he17 he23 ha0 hok17 hok23 hok31 hlt17 hlt23 hlt31 chk_1_3_hi⟩
        · by_cases h11_4 : e11 = 4
          · subst h11_4; exact run_full chk_1_4_full
          · by_cases h11_5 : e11 = 5
            · subst h11_5; exfalso; have hb : okPE 11 5 = false := by decide
              rw [hb] at hok11; cases hok11
            · exact run_full (checkExpLoop_sound _ 12 11 (17 * 23 * 31 * 37 * 41) _ _ 6 (11 ^ 6) e11
                (by norm_num) rfl (by omega) hlt11 hok11 chk_1_6p_full)
  · -- e7 = 2
    by_cases h11_1 : e11 = 1
    · subst h11_1
      exact ⟨checkFromE17_sound he17 he23 ha0 hok17 hok23 hok31 hlt17 hlt23 hlt31 chk_2_1_end,
             checkFromE17_sound he17 he23 ha0 hok17 hok23 hok31 hlt17 hlt23 hlt31 chk_2_1_lo,
             checkFromE17_sound he17 he23 ha0 hok17 hok23 hok31 hlt17 hlt23 hlt31 chk_2_1_hi⟩
    · by_cases h11_2 : e11 = 2
      · subst h11_2; exfalso; have hb : okPE 11 2 = false := by decide
        rw [hb] at hok11; cases hok11
      · exact run_full (checkExpLoop_sound _ 12 11 (17 * 23 * 31 * 37 * 41) _ _ 3 (11 ^ 3) e11
          (by norm_num) rfl (by omega) hlt11 hok11 chk_2_3p_full)
  · exact run_full (checkExpLoop_sound _ 12 11 (17 * 23 * 31 * 37 * 41) _ _ 1 (11 ^ 1) e11
      (by norm_num) rfl he11 hlt11 hok11 chk_3_full)
  · exact run_full (checkExpLoop_sound _ 12 11 (17 * 23 * 31 * 37 * 41) _ _ 1 (11 ^ 1) e11
      (by norm_num) rfl he11 hlt11 hok11 chk_4_full)
  · exact run_full (checkExpLoop_sound _ 12 11 (17 * 23 * 31 * 37 * 41) _ _ 1 (11 ^ 1) e11
      (by norm_num) rfl he11 hlt11 hok11 chk_5_full)
  · exfalso; have hb : okPE 7 6 = false := by decide
    rw [hb] at hok7; cases hok7
  · exact run_full (checkExpLoop_sound _ 12 11 (17 * 23 * 31 * 37 * 41) _ _ 1 (11 ^ 1) e11
      (by norm_num) rfl he11 hlt11 hok11 chk_7_full)
  · exact run_full (checkExpLoop_sound _ 12 11 (17 * 23 * 31 * 37 * 41) _ _ 1 (11 ^ 1) e11
      (by norm_num) rfl he11 hlt11 hok11 chk_8_full)
  · exfalso; have hb : okPE 7 9 = false := by decide
    rw [hb] at hok7; cases hok7

/- ### Part 4: Sigma factorization, interval lifting to E = 6, and closure -/

private lemma sigma_seven_h1 {e7 e11 e17 e23 a0 : ℕ} :
    ArithmeticFunction.sigma 1 (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0) =
      4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 * sigmaPE 31 a0 := by
  have hp3 : (3 : ℕ).Prime := by norm_num
  have hp7 : (7 : ℕ).Prime := by norm_num
  have hp11 : (11 : ℕ).Prime := by norm_num
  have hp17 : (17 : ℕ).Prime := by norm_num
  have hp23 : (23 : ℕ).Prime := by norm_num
  have hp29 : (29 : ℕ).Prime := by norm_num
  have hp31 : (31 : ℕ).Prime := by norm_num
  have hc1 : Nat.Coprime 3 (7 ^ e7) := coprime_one_pow hp3 hp7 (by norm_num)
  have hc2 : Nat.Coprime (3 * 7 ^ e7) (11 ^ e11) :=
    (coprime_one_pow hp3 hp11 (by norm_num)).mul_left (coprime_pow_of_lt hp7 hp11 (by norm_num))
  have hc3 : Nat.Coprime (3 * 7 ^ e7 * 11 ^ e11) (17 ^ e17) :=
    ((coprime_one_pow hp3 hp17 (by norm_num)).mul_left
      (coprime_pow_of_lt hp7 hp17 (by norm_num))).mul_left (coprime_pow_of_lt hp11 hp17 (by norm_num))
  have hc4 : Nat.Coprime (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17) (23 ^ e23) :=
    (((coprime_one_pow hp3 hp23 (by norm_num)).mul_left
      (coprime_pow_of_lt hp7 hp23 (by norm_num))).mul_left
      (coprime_pow_of_lt hp11 hp23 (by norm_num))).mul_left (coprime_pow_of_lt hp17 hp23 (by norm_num))
  have hc5 : Nat.Coprime (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23) (29 ^ 3) :=
    ((((coprime_one_pow hp3 hp29 (by norm_num)).mul_left
      (coprime_pow_of_lt hp7 hp29 (by norm_num))).mul_left
      (coprime_pow_of_lt hp11 hp29 (by norm_num))).mul_left
      (coprime_pow_of_lt hp17 hp29 (by norm_num))).mul_left (coprime_pow_of_lt hp23 hp29 (by norm_num))
  have hc6 : Nat.Coprime (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3) (31 ^ a0) :=
    (((((coprime_one_pow hp3 hp31 (by norm_num)).mul_left
      (coprime_pow_of_lt hp7 hp31 (by norm_num))).mul_left
      (coprime_pow_of_lt hp11 hp31 (by norm_num))).mul_left
      (coprime_pow_of_lt hp17 hp31 (by norm_num))).mul_left
      (coprime_pow_of_lt hp23 hp31 (by norm_num))).mul_left (coprime_pow_of_lt hp29 hp31 (by norm_num))
  rw [sigma_mul_of_coprime hc6, sigma_mul_of_coprime hc5, sigma_mul_of_coprime hc4,
      sigma_mul_of_coprime hc3, sigma_mul_of_coprime hc2, sigma_mul_of_coprime hc1]
  have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by
    have := (sigmaPE_eq_sigma hp3 1).symm; simp [sigmaPE] at this; exact this
  have hs29 : ArithmeticFunction.sigma 1 (29 ^ 3) = 25260 := by
    have := (sigmaPE_eq_sigma hp29 3).symm; simp [sigmaPE] at this; exact this
  rw [hs3, hs29, ← sigmaPE_eq_sigma hp7, ← sigmaPE_eq_sigma hp11,
      ← sigmaPE_eq_sigma hp17, ← sigmaPE_eq_sigma hp23, ← sigmaPE_eq_sigma hp31]

private lemma sigma_eight_h1 {e7 e11 e17 e23 a0 p1 a1 : ℕ}
    (hp1 : p1.Prime) (h37 : 37 ≤ p1) :
    ArithmeticFunction.sigma 1 (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1) =
      4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 * sigmaPE 31 a0 * sigmaPE p1 a1 := by
  have hp3 : (3 : ℕ).Prime := by norm_num
  have hp7 : (7 : ℕ).Prime := by norm_num
  have hp11 : (11 : ℕ).Prime := by norm_num
  have hp17 : (17 : ℕ).Prime := by norm_num
  have hp23 : (23 : ℕ).Prime := by norm_num
  have hp29 : (29 : ℕ).Prime := by norm_num
  have hp31 : (31 : ℕ).Prime := by norm_num
  have hc : Nat.Coprime (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0) (p1 ^ a1) :=
    ((((((coprime_one_pow hp3 hp1 (by omega)).mul_left
      (coprime_pow_of_lt hp7 hp1 (by omega))).mul_left
      (coprime_pow_of_lt hp11 hp1 (by omega))).mul_left
      (coprime_pow_of_lt hp17 hp1 (by omega))).mul_left
      (coprime_pow_of_lt hp23 hp1 (by omega))).mul_left
      (coprime_pow_of_lt hp29 hp1 (by omega))).mul_left (coprime_pow_of_lt hp31 hp1 (by omega))
  rw [sigma_mul_of_coprime hc, sigma_seven_h1, ← sigmaPE_eq_sigma hp1]

private lemma sigma_nine_h1 {e7 e11 e17 e23 a0 p1 a1 p2 a2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (h37 : 37 ≤ p1) (h12 : p1 < p2) :
    ArithmeticFunction.sigma 1 (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2) =
      4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 * sigmaPE 31 a0 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
  have hp3 : (3 : ℕ).Prime := by norm_num
  have hp7 : (7 : ℕ).Prime := by norm_num
  have hp11 : (11 : ℕ).Prime := by norm_num
  have hp17 : (17 : ℕ).Prime := by norm_num
  have hp23 : (23 : ℕ).Prime := by norm_num
  have hp29 : (29 : ℕ).Prime := by norm_num
  have hp31 : (31 : ℕ).Prime := by norm_num
  have hc : Nat.Coprime (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1) (p2 ^ a2) :=
    (((((((coprime_one_pow hp3 hp2 (by omega)).mul_left
      (coprime_pow_of_lt hp7 hp2 (by omega))).mul_left
      (coprime_pow_of_lt hp11 hp2 (by omega))).mul_left
      (coprime_pow_of_lt hp17 hp2 (by omega))).mul_left
      (coprime_pow_of_lt hp23 hp2 (by omega))).mul_left
      (coprime_pow_of_lt hp29 hp2 (by omega))).mul_left
      (coprime_pow_of_lt hp31 hp2 (by omega))).mul_left (coprime_pow_of_lt hp1 hp2 h12)
  rw [sigma_mul_of_coprime hc, sigma_eight_h1 hp1 h37, ← sigmaPE_eq_sigma hp2]

private lemma sigma_abundancy_bound_h1 {e7 e11 e17 e23 a0 p1 a1 p2 a2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (h37 : 37 ≤ p1) (h12 : p1 + 2 ≤ p2) :
    ArithmeticFunction.sigma 1 (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2) * 3927 <
      10771 * (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2) := by
  rw [sigma_nine_h1 hp1 hp2 h37 (by omega)]
  have hs7 : sigmaPE 7 e7 * 6 < 7 ^ e7 * 7 := sigmaPE_lt_inf (by norm_num) e7
  have hs11 : sigmaPE 11 e11 * 10 < 11 ^ e11 * 11 := sigmaPE_lt_inf (by norm_num) e11
  have hs17 : sigmaPE 17 e17 * 16 < 17 ^ e17 * 17 := sigmaPE_lt_inf (by norm_num) e17
  have hs23 : sigmaPE 23 e23 * 22 < 23 ^ e23 * 23 := sigmaPE_lt_inf (by norm_num) e23
  have hs31 : sigmaPE 31 a0 * 30 < 31 ^ a0 * 31 := sigmaPE_lt_inf (by norm_num) a0
  have hsp1 : sigmaPE p1 a1 * 36 < p1 ^ a1 * 37 := sigmaPE_lt_mono (by norm_num) h37
  have hsp2 : sigmaPE p2 a2 * 38 < p2 ^ a2 * 39 := sigmaPE_lt_mono (q := 39) (by norm_num) (by omega)
  have hprod : (sigmaPE 7 e7 * 6) * (sigmaPE 11 e11 * 10) * (sigmaPE 17 e17 * 16) *
      (sigmaPE 23 e23 * 22) * (sigmaPE 31 a0 * 30) * (sigmaPE p1 a1 * 36) * (sigmaPE p2 a2 * 38) <
      (7 ^ e7 * 7) * (11 ^ e11 * 11) * (17 ^ e17 * 17) *
      (23 ^ e23 * 23) * (31 ^ a0 * 31) * (p1 ^ a1 * 37) * (p2 ^ a2 * 39) :=
    Nat.mul_lt_mul_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hs7.le hs11.le) hs17.le) hs23.le) hs31.le) hsp1.le)
      hsp2 (by positivity)
  have hnum : 4 * 25260 * 3927 * (7 * 11 * 17 * 23 * 31 * 37 * 39) ≤
      10771 * (3 * 29 ^ 3) * (6 * 10 * 16 * 22 * 30 * 36 * 38) := by norm_num
  set C : ℕ := 6 * 10 * 16 * 22 * 30 * 36 * 38
  have hC_pos : 0 < C := by positivity
  have h1 : (4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 *
      sigmaPE 31 a0 * sigmaPE p1 a1 * sigmaPE p2 a2 * 3927) * C <
      (10771 * (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2)) * C := by
    have hmul1 : 4 * 25260 * 3927 *
        ((sigmaPE 7 e7 * 6) * (sigmaPE 11 e11 * 10) * (sigmaPE 17 e17 * 16) *
         (sigmaPE 23 e23 * 22) * (sigmaPE 31 a0 * 30) * (sigmaPE p1 a1 * 36) * (sigmaPE p2 a2 * 38)) <
        4 * 25260 * 3927 *
        ((7 ^ e7 * 7) * (11 ^ e11 * 11) * (17 ^ e17 * 17) *
         (23 ^ e23 * 23) * (31 ^ a0 * 31) * (p1 ^ a1 * 37) * (p2 ^ a2 * 39)) :=
      Nat.mul_lt_mul_of_pos_left hprod (by norm_num)
    have hmul2 : (4 * 25260 * 3927 * (7 * 11 * 17 * 23 * 31 * 37 * 39)) *
        (7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2) ≤
        (10771 * (3 * 29 ^ 3) * C) *
        (7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2) :=
      Nat.mul_le_mul_right _ hnum
    calc (4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 *
            sigmaPE 31 a0 * sigmaPE p1 a1 * sigmaPE p2 a2 * 3927) * C
        = 4 * 25260 * 3927 *
          ((sigmaPE 7 e7 * 6) * (sigmaPE 11 e11 * 10) * (sigmaPE 17 e17 * 16) *
           (sigmaPE 23 e23 * 22) * (sigmaPE 31 a0 * 30) * (sigmaPE p1 a1 * 36) * (sigmaPE p2 a2 * 38)) := by
            dsimp only [C]; ring
      _ < 4 * 25260 * 3927 *
          ((7 ^ e7 * 7) * (11 ^ e11 * 11) * (17 ^ e17 * 17) *
           (23 ^ e23 * 23) * (31 ^ a0 * 31) * (p1 ^ a1 * 37) * (p2 ^ a2 * 39)) := hmul1
      _ = (4 * 25260 * 3927 * (7 * 11 * 17 * 23 * 31 * 37 * 39)) *
          (7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2) := by ring
      _ ≤ (10771 * (3 * 29 ^ 3) * C) *
          (7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2) := hmul2
      _ = (10771 * (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2)) * C := by
            dsimp only [C]; ring
  exact Nat.lt_of_mul_lt_mul_right h1

private lemma excess_lt_68_h1 {e7 e11 e17 e23 a0 p1 a1 p2 a2 : ℕ}
    (he7 : 1 ≤ e7) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17) (he23 : 1 ≤ e23)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (h37 : 37 ≤ p1) (h12 : p1 + 2 ≤ p2)
    (ha0 : 1 ≤ a0) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hlt : 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2 < LIMIT)
    (hweird : (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2).Weird) :
    ArithmeticFunction.sigma 1 (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2) -
      2 * (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2) < 68 := by
  set N := 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2
  have hab_lt : ArithmeticFunction.sigma 1 N * 3927 < 10771 * N :=
    sigma_abundancy_bound_h1 hp1 hp2 h37 h12
  have hlt3 : ArithmeticFunction.sigma 1 N < 3 * N := by omega
  -- Step 1: CRS lifting on 3927 across 17^(e17-1), 11^(e11-1), 7^(e7-1)
  have hcov1 : ∀ s, 68 ≤ s → s ≤ 17 ^ (e17 - 1) * 2917 → IsDivSum (3927 * 17 ^ (e17 - 1)) s :=
    lift_crs (by norm_num) (by norm_num) (by norm_num : 231 ∣ 3927) (by norm_num : ¬ 17 ∣ 231)
      (by norm_num : 47 + 17 * 68 ≤ 2917) crs17_sound (fun s h1 h2 => isDivSum_3927_main h1 h2) (e17 - 1)
  have h17_ge1 : 1 ≤ 17 ^ (e17 - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hcov2 : ∀ s, 68 ≤ s → s ≤ 11 ^ (e11 - 1) * (17 ^ (e17 - 1) * 2917) →
      IsDivSum (3927 * 17 ^ (e17 - 1) * 11 ^ (e11 - 1)) s :=
    lift_crs (by positivity) (by norm_num)
      ((by norm_num : 357 ∣ 3927).trans ⟨17 ^ (e17 - 1), rfl⟩)
      (by norm_num : ¬ 11 ∣ 357)
      (by have : 2917 ≤ 17 ^ (e17 - 1) * 2917 := Nat.le_mul_of_pos_left 2917 h17_ge1; omega)
      crs11_sound hcov1 (e11 - 1)
  have h11_ge1 : 1 ≤ 11 ^ (e11 - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hcov3 : ∀ s, 68 ≤ s → s ≤ 7 ^ (e7 - 1) * (11 ^ (e11 - 1) * (17 ^ (e17 - 1) * 2917)) →
      IsDivSum (3927 * 17 ^ (e17 - 1) * 11 ^ (e11 - 1) * 7 ^ (e7 - 1)) s :=
    lift_crs (by positivity) (by norm_num)
      (((by norm_num : 561 ∣ 3927).trans ⟨17 ^ (e17 - 1), rfl⟩).trans ⟨11 ^ (e11 - 1), rfl⟩)
      (by norm_num : ¬ 7 ∣ 561)
      (by have : 2917 ≤ 11 ^ (e11 - 1) * (17 ^ (e17 - 1) * 2917) :=
            le_trans (Nat.le_mul_of_pos_left 2917 h17_ge1) (Nat.le_mul_of_pos_left _ h11_ge1); omega)
      crs7_sound hcov2 (e7 - 1)
  have h7_pow : 7 * 7 ^ (e7 - 1) = 7 ^ e7 := by rw [← pow_succ', Nat.sub_add_cancel he7]
  have h11_pow : 11 * 11 ^ (e11 - 1) = 11 ^ e11 := by rw [← pow_succ', Nat.sub_add_cancel he11]
  have h17_pow : 17 * 17 ^ (e17 - 1) = 17 ^ e17 := by rw [← pow_succ', Nat.sub_add_cancel he17]
  have hA3_eq : 3927 * 17 ^ (e17 - 1) * 11 ^ (e11 - 1) * 7 ^ (e7 - 1) =
      3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 := by
    calc 3927 * 17 ^ (e17 - 1) * 11 ^ (e11 - 1) * 7 ^ (e7 - 1)
        = 3 * (7 * 7 ^ (e7 - 1)) * (11 * 11 ^ (e11 - 1)) * (17 * 17 ^ (e17 - 1)) := by ring
      _ = 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 := by rw [h7_pow, h11_pow, h17_pow]
  rw [hA3_eq] at hcov3
  set A3 := 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17
  set R3 := 7 ^ (e7 - 1) * (11 ^ (e11 - 1) * (17 ^ (e17 - 1) * 2917))
  have hR3_ge : 2917 ≤ R3 := by
    have h7_ge1 : 1 ≤ 7 ^ (e7 - 1) := Nat.one_le_pow _ _ (by norm_num)
    exact le_trans (le_trans (Nat.le_mul_of_pos_left 2917 h17_ge1)
      (Nat.le_mul_of_pos_left _ h11_ge1)) (Nat.le_mul_of_pos_left _ h7_ge1)
  have hA3_R3 : 3927 * R3 = 2917 * A3 := by
    dsimp only [R3, A3]
    calc 3927 * (7 ^ (e7 - 1) * (11 ^ (e11 - 1) * (17 ^ (e17 - 1) * 2917)))
        = 2917 * (3 * (7 * 7 ^ (e7 - 1)) * (11 * 11 ^ (e11 - 1)) * (17 * 17 ^ (e17 - 1))) := by ring
      _ = 2917 * (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17) := by rw [h7_pow, h11_pow, h17_pow]
  -- Step 2: Coprime lifting across 23^e23, 29^3, 31^a0, p1^a1, p2^a2
  have hp3 : (3 : ℕ).Prime := by norm_num
  have hp7 : (7 : ℕ).Prime := by norm_num
  have hp11 : (11 : ℕ).Prime := by norm_num
  have hp17 : (17 : ℕ).Prime := by norm_num
  have hp23 : (23 : ℕ).Prime := by norm_num
  have hp29 : (29 : ℕ).Prime := by norm_num
  have hp31 : (31 : ℕ).Prime := by norm_num
  have hnd_of_cop : ∀ {q X : ℕ}, q.Prime → Nat.Coprime X q → ¬ q ∣ X := by
    intro q X hq hcop hdvd
    have h1 : q ∣ Nat.gcd X q := Nat.dvd_gcd hdvd (dvd_refl q)
    rw [hcop.gcd_eq_one] at h1
    exact hq.not_dvd_one h1
  have hnd23 : ¬ 23 ∣ A3 := hnd_of_cop hp23
    ((((coprime_one_one hp3 hp23 (by norm_num)).mul_left
      (coprime_pow_one hp7 hp23 (by norm_num))).mul_left
      (coprime_pow_one hp11 hp23 (by norm_num))).mul_left (coprime_pow_one hp17 hp23 (by norm_num)))
  have hcov4 : ∀ s, 68 ≤ s → s ≤ 23 ^ e23 * R3 → IsDivSum (A3 * 23 ^ e23) s :=
    lift_coprime_pow_68 (by positivity) (by norm_num) hnd23 (by omega) hcov3 e23
  have hnd29 : ¬ 29 ∣ A3 * 23 ^ e23 := hnd_of_cop hp29
    (((((coprime_one_one hp3 hp29 (by norm_num)).mul_left
      (coprime_pow_one hp7 hp29 (by norm_num))).mul_left
      (coprime_pow_one hp11 hp29 (by norm_num))).mul_left
      (coprime_pow_one hp17 hp29 (by norm_num))).mul_left (coprime_pow_one hp23 hp29 (by norm_num)))
  have h23_ge : 23 ≤ 23 ^ e23 := Nat.le_self_pow (Nat.ne_of_gt he23) 23
  have hR4_ge : 23 * 2917 ≤ 23 ^ e23 * R3 := Nat.mul_le_mul h23_ge hR3_ge
  have hcov5 : ∀ s, 68 ≤ s → s ≤ 29 ^ 3 * (23 ^ e23 * R3) → IsDivSum (A3 * 23 ^ e23 * 29 ^ 3) s :=
    lift_coprime_pow_68 (by positivity) (by norm_num) hnd29 (by omega) hcov4 3
  have hnd31 : ¬ 31 ∣ A3 * 23 ^ e23 * 29 ^ 3 := hnd_of_cop hp31
    ((((((coprime_one_one hp3 hp31 (by norm_num)).mul_left
      (coprime_pow_one hp7 hp31 (by norm_num))).mul_left
      (coprime_pow_one hp11 hp31 (by norm_num))).mul_left
      (coprime_pow_one hp17 hp31 (by norm_num))).mul_left
      (coprime_pow_one hp23 hp31 (by norm_num))).mul_left (coprime_pow_one hp29 hp31 (by norm_num)))
  have hR5_ge : 29 ^ 3 * (23 * 2917) ≤ 29 ^ 3 * (23 ^ e23 * R3) := Nat.mul_le_mul_left _ hR4_ge
  have hcov6 : ∀ s, 68 ≤ s → s ≤ 31 ^ a0 * (29 ^ 3 * (23 ^ e23 * R3)) →
      IsDivSum (A3 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0) s :=
    lift_coprime_pow_68 (by positivity) (by norm_num) hnd31 (by omega) hcov5 a0
  have h31_ge : 31 ≤ 31 ^ a0 := Nat.le_self_pow (Nat.ne_of_gt ha0) 31
  set A6 := A3 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0
  set R6 := 31 ^ a0 * (29 ^ 3 * (23 ^ e23 * R3))
  have hR6_ge : 31 * (29 ^ 3 * (23 * 2917)) ≤ R6 := Nat.mul_le_mul h31_ge hR5_ge
  have hA6_ge : 3927 * 23 * 29 ^ 3 * 31 ≤ A6 := by
    have hA3_ge : 3927 ≤ A3 := by
      have h7 : 7 ≤ 7 ^ e7 := Nat.le_self_pow (Nat.ne_of_gt he7) 7
      have h11 : 11 ≤ 11 ^ e11 := Nat.le_self_pow (Nat.ne_of_gt he11) 11
      have h17 : 17 ≤ 17 ^ e17 := Nat.le_self_pow (Nat.ne_of_gt he17) 17
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h7) h11) h17
      dsimp only [A3]; omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA3_ge h23_ge) (le_refl _)) h31_ge
  have hp1_bd : p1 ≤ 122000 := by
    by_contra hgt
    have hp1_g : 122001 ≤ p1 := by omega
    have hp1_a : 122001 ≤ p1 ^ a1 := le_trans hp1_g (Nat.le_self_pow (Nat.ne_of_gt ha1) p1)
    have hp2_a : 122003 ≤ p2 ^ a2 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt ha2) p2)
    have hmul : (3927 * 23 * 29 ^ 3 * 31) * 122001 * 122003 ≤ N :=
      Nat.mul_le_mul (Nat.mul_le_mul hA6_ge hp1_a) hp2_a
    have hlim : LIMIT ≤ (3927 * 23 * 29 ^ 3 * 31) * 122001 * 122003 := by unfold LIMIT; norm_num
    omega
  have hndp1 : ¬ p1 ∣ A6 := hnd_of_cop hp1
    (((((((coprime_one_one hp3 hp1 (by omega)).mul_left
      (coprime_pow_one hp7 hp1 (by omega))).mul_left
      (coprime_pow_one hp11 hp1 (by omega))).mul_left
      (coprime_pow_one hp17 hp1 (by omega))).mul_left
      (coprime_pow_one hp23 hp1 (by omega))).mul_left
      (coprime_pow_one hp29 hp1 (by omega))).mul_left (coprime_pow_one hp31 hp1 (by omega)))
  have hcov7 : ∀ s, 68 ≤ s → s ≤ p1 ^ a1 * R6 → IsDivSum (A6 * p1 ^ a1) s :=
    lift_coprime_pow_68 (by positivity) hp1.two_le hndp1 (by omega) hcov6 a1
  have hp1_ge37 : 37 ≤ p1 ^ a1 := le_trans h37 (Nat.le_self_pow (Nat.ne_of_gt ha1) p1)
  have hR7_ge : 37 * (31 * (29 ^ 3 * (23 * 2917))) ≤ p1 ^ a1 * R6 := Nat.mul_le_mul hp1_ge37 hR6_ge
  have hp2_bd : p2 ≤ 400000000 := by
    by_contra hgt
    have hp2_a : 400000001 ≤ p2 ^ a2 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt ha2) p2)
    have hmul : (3927 * 23 * 29 ^ 3 * 31) * 37 * 400000001 ≤ N :=
      Nat.mul_le_mul (Nat.mul_le_mul hA6_ge hp1_ge37) hp2_a
    have hlim : LIMIT ≤ (3927 * 23 * 29 ^ 3 * 31) * 37 * 400000001 := by unfold LIMIT; norm_num
    omega
  have hndp2 : ¬ p2 ∣ A6 * p1 ^ a1 := hnd_of_cop hp2
    ((((((((coprime_one_one hp3 hp2 (by omega)).mul_left
      (coprime_pow_one hp7 hp2 (by omega))).mul_left
      (coprime_pow_one hp11 hp2 (by omega))).mul_left
      (coprime_pow_one hp17 hp2 (by omega))).mul_left
      (coprime_pow_one hp23 hp2 (by omega))).mul_left
      (coprime_pow_one hp29 hp2 (by omega))).mul_left
      (coprime_pow_one hp31 hp2 (by omega))).mul_left (coprime_pow_one hp1 hp2 (by omega)))
  have hcov8 : ∀ s, 68 ≤ s → s ≤ p2 ^ a2 * (p1 ^ a1 * R6) → IsDivSum N s :=
    lift_coprime_pow_68 (by positivity) hp2.two_le hndp2 (by omega) hcov7 a2
  set R8 := p2 ^ a2 * (p1 ^ a1 * R6)
  have hR8_eq : 3927 * R8 = 2917 * N := by
    dsimp only [R8, R6, N, A6]
    calc 3927 * (p2 ^ a2 * (p1 ^ a1 * (31 ^ a0 * (29 ^ 3 * (23 ^ e23 * R3)))))
        = p2 ^ a2 * p1 ^ a1 * 31 ^ a0 * 29 ^ 3 * 23 ^ e23 * (3927 * R3) := by ring
      _ = p2 ^ a2 * p1 ^ a1 * 31 ^ a0 * 29 ^ 3 * 23 ^ e23 * (2917 * A3) := by rw [hA3_R3]
      _ = 2917 * (A3 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2) := by ring
  by_contra hge68
  have hE_le_R8 : ArithmeticFunction.sigma 1 N - 2 * N ≤ R8 := by omega
  exact not_weird_of_excess_isDivSum hweird hlt3 (hcov8 _ (by omega) hE_le_R8)

private lemma excess_eq_6_h1 {e7 e11 e17 e23 a0 p1 a1 p2 a2 : ℕ}
    (he7 : 1 ≤ e7) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17) (he23 : 1 ≤ e23)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2)
    (h37 : 37 ≤ p1) (h12 : p1 + 2 ≤ p2)
    (ha0 : 1 ≤ a0) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hlt : 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2 < LIMIT)
    (hweird : (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2).Weird) :
    ArithmeticFunction.sigma 1 (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2) -
      2 * (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2) = 6 := by
  let N := 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2
  have hN_pos : 0 < N := by
    have := hp1.pos; have := hp2.pos; positivity
  have hab_lt : ArithmeticFunction.sigma 1 N * 3927 < 10771 * N :=
    sigma_abundancy_bound_h1 hp1 hp2 h37 h12
  have hlt3 : ArithmeticFunction.sigma 1 N < 3 * N := by omega
  have hE_lt68 : ArithmeticFunction.sigma 1 N - 2 * N < 68 :=
    excess_lt_68_h1 he7 he11 he17 he23 hp1 hp2 h37 h12 ha0 ha1 ha2 hlt hweird
  have hsig_N : ArithmeticFunction.sigma 1 N =
      4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 * sigmaPE 31 a0 * sigmaPE p1 a1 * sigmaPE p2 a2 :=
    sigma_nine_h1 hp1 hp2 h37 (by omega)
  have h12_sig : 12 ∣ ArithmeticFunction.sigma 1 N := by
    rw [hsig_N]
    refine ⟨8420 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 *
        sigmaPE 31 a0 * sigmaPE p1 a1 * sigmaPE p2 a2, ?_⟩
    ring
  have h3_dvd_N : 3 ∣ N :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_right 3 _) _) _) _) _) _) _) _
  have hN_odd : Odd N := by
    have ho3 : Odd (3 : ℕ) := ⟨1, rfl⟩
    have ho7 : Odd (7 : ℕ) := ⟨3, rfl⟩
    have ho11 : Odd (11 : ℕ) := ⟨5, rfl⟩
    have ho17 : Odd (17 : ℕ) := ⟨8, rfl⟩
    have ho23 : Odd (23 : ℕ) := ⟨11, rfl⟩
    have ho29 : Odd (29 : ℕ) := ⟨14, rfl⟩
    have ho31 : Odd (31 : ℕ) := ⟨15, rfl⟩
    exact (((((((ho3.mul ho7.pow).mul ho11.pow).mul ho17.pow).mul ho23.pow).mul ho29.pow).mul
      ho31.pow).mul ho1.pow).mul ho2.pow
  have hE_mod12 : (ArithmeticFunction.sigma 1 N - 2 * N) % 12 = 6 := by
    have hab : 2 * N < ArithmeticFunction.sigma 1 N := by
      have hab' : N < ∑ d ∈ N.properDivisors, d := hweird.1
      have hsum := sigma_eq_sum_properDivisors_add hN_pos
      omega
    rcases h12_sig with ⟨ks, hks⟩
    rcases h3_dvd_N with ⟨kn, hkn⟩
    have hkn_odd : Odd kn := by
      rcases hN_odd with ⟨m, hm⟩
      refine ⟨m / 3, ?_⟩
      omega
    rcases hkn_odd with ⟨j, rfl⟩
    omega
  have h3927_dvd_N : 3927 ∣ N := by
    rcases dvd_pow_self 7 (Nat.ne_of_gt he7) with ⟨k7, hk7⟩
    rcases dvd_pow_self 11 (Nat.ne_of_gt he11) with ⟨k11, hk11⟩
    rcases dvd_pow_self 17 (Nat.ne_of_gt he17) with ⟨k17, hk17⟩
    refine ⟨k7 * k11 * k17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2, ?_⟩
    dsimp only [N]; rw [hk7, hk11, hk17]; ring
  have h30_sum : IsDivSum N 30 := by
    have h7_dvd : 7 ∣ N :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self 7 (Nat.ne_of_gt he7)) 3) _) _) _) _) _) _) _
    have h23_dvd : 23 ∣ N :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 23 (Nat.ne_of_gt he23)) _) _) _) _) _
    refine ⟨{7, 23}, ?_, by decide⟩
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨h7_dvd, hN_pos.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨h23_dvd, hN_pos.ne'⟩
  have hcases :
      ArithmeticFunction.sigma 1 N - 2 * N = 6 ∨
      ArithmeticFunction.sigma 1 N - 2 * N = 18 ∨
      ArithmeticFunction.sigma 1 N - 2 * N = 30 ∨
      ArithmeticFunction.sigma 1 N - 2 * N = 42 ∨
      ArithmeticFunction.sigma 1 N - 2 * N = 54 ∨
      ArithmeticFunction.sigma 1 N - 2 * N = 66 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact h
  · exfalso
    have hs : IsDivSum N (ArithmeticFunction.sigma 1 N - 2 * N) := by
      rw [h]; exact (isDivSum_3927_of_testBit mask3927_covers_18_42_54_66.1).of_dvd h3927_dvd_N hN_pos
    exact not_weird_of_excess_isDivSum hweird hlt3 hs
  · exfalso
    have hs : IsDivSum N (ArithmeticFunction.sigma 1 N - 2 * N) := by rw [h]; exact h30_sum
    exact not_weird_of_excess_isDivSum hweird hlt3 hs
  · exfalso
    have hs : IsDivSum N (ArithmeticFunction.sigma 1 N - 2 * N) := by
      rw [h]; exact (isDivSum_3927_of_testBit mask3927_covers_18_42_54_66.2.1).of_dvd h3927_dvd_N hN_pos
    exact not_weird_of_excess_isDivSum hweird hlt3 hs
  · exfalso
    have hs : IsDivSum N (ArithmeticFunction.sigma 1 N - 2 * N) := by
      rw [h]; exact (isDivSum_3927_of_testBit mask3927_covers_18_42_54_66.2.2.1).of_dvd h3927_dvd_N hN_pos
    exact not_weird_of_excess_isDivSum hweird hlt3 hs
  · exfalso
    have hs : IsDivSum N (ArithmeticFunction.sigma 1 N - 2 * N) := by
      rw [h]; exact (isDivSum_3927_of_testBit mask3927_covers_18_42_54_66.2.2.2).of_dvd h3927_dvd_N hN_pos
    exact not_weird_of_excess_isDivSum hweird hlt3 hs

private lemma extract_okPE_h1 {e7 e11 e17 e23 a0 p1 a1 p2 a2 S : ℕ}
    (hS : S = 4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 * sigmaPE 31 a0 * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hnd7 : ¬ 7 ∣ S) (hnd11 : ¬ 11 ∣ S) (hnd17 : ¬ 17 ∣ S)
    (hnd23 : ¬ 23 ∣ S) (hnd29 : ¬ 29 ∣ S) (hnd31 : ¬ 31 ∣ S) :
    okPE 7 e7 = true ∧ okPE 11 e11 = true ∧ okPE 17 e17 = true ∧
    okPE 23 e23 = true ∧ okPE 31 a0 = true ∧ okPE p1 a1 = true ∧ okPE p2 a2 = true := by
  have hok_all : ∀ {p a : ℕ}, sigmaPE p a ∣ S → okPE p a = true := by
    intro p a hd
    unfold okPE
    simp only [Bool.and_eq_true, bne_iff_ne]
    refine ⟨⟨⟨⟨⟨fun h => hnd7 ((Nat.dvd_of_mod_eq_zero h).trans hd),
                 fun h => hnd11 ((Nat.dvd_of_mod_eq_zero h).trans hd)⟩,
                fun h => hnd17 ((Nat.dvd_of_mod_eq_zero h).trans hd)⟩,
               fun h => hnd23 ((Nat.dvd_of_mod_eq_zero h).trans hd)⟩,
              fun h => hnd29 ((Nat.dvd_of_mod_eq_zero h).trans hd)⟩,
             fun h => hnd31 ((Nat.dvd_of_mod_eq_zero h).trans hd)⟩
  rw [hS] at hok_all
  refine ⟨hok_all ?_, hok_all ?_, hok_all ?_, hok_all ?_, hok_all ?_, hok_all ?_, hok_all ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_left _ _) _) _) _) _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _

private lemma size_bounds_h1 {e7 e11 e17 e23 a0 p1 a1 p2 a2 : ℕ}
    (he11 : 1 ≤ e11) (he17 : 1 ≤ e17) (he23 : 1 ≤ e23)
    (hp2 : p2.Prime) (ho2 : Odd p2) (h37 : 37 ≤ p1) (h12 : p1 + 2 ≤ p2)
    (ha0 : 1 ≤ a0) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hlt : 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2 < LIMIT) :
    3 * 29 ^ 3 * 7 ^ e7 * (11 * 17 * 23 * 31 * 37 * 41) < LIMIT ∧
    3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * (17 * 23 * 31 * 37 * 41) < LIMIT ∧
    3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * (23 * 31 * 37 * 41) < LIMIT ∧
    3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * (31 * 37 * 41) < LIMIT ∧
    3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0 * (37 * 41) < LIMIT := by
  have h11_ge : 11 ≤ 11 ^ e11 := Nat.le_self_pow (Nat.ne_of_gt he11) 11
  have h17_ge : 17 ≤ 17 ^ e17 := Nat.le_self_pow (Nat.ne_of_gt he17) 17
  have h23_ge : 23 ≤ 23 ^ e23 := Nat.le_self_pow (Nat.ne_of_gt he23) 23
  have h31_ge : 31 ≤ 31 ^ a0 := Nat.le_self_pow (Nat.ne_of_gt ha0) 31
  have hp1_ge : 37 ≤ p1 ^ a1 := le_trans h37 (Nat.le_self_pow (Nat.ne_of_gt ha1) p1)
  have hp2_ge : 41 ≤ p2 ^ a2 := by
    have hp2_ge41 : 41 ≤ p2 := by
      have hne39 : p2 ≠ 39 := fun h => by rw [h] at hp2; norm_num at hp2
      rcases ho2 with ⟨k, hk⟩
      omega
    exact le_trans hp2_ge41 (Nat.le_self_pow (Nat.ne_of_gt ha2) p2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 * 7 ^ e7)) h11_ge) h17_ge)
      h23_ge) (le_refl (29 ^ 3))) h31_ge) hp1_ge) hp2_ge
    have heq : 3 * 29 ^ 3 * 7 ^ e7 * (11 * 17 * 23 * 31 * 37 * 41) =
        3 * 7 ^ e7 * 11 * 17 * 23 * 29 ^ 3 * 31 * 37 * 41 := by ring
    exact lt_of_le_of_lt (by rw [heq]; exact h1) hlt
  · have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl (3 * 7 ^ e7 * 11 ^ e11)) h17_ge) h23_ge)
      (le_refl (29 ^ 3))) h31_ge) hp1_ge) hp2_ge
    have heq : 3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * (17 * 23 * 31 * 37 * 41) =
        3 * 7 ^ e7 * 11 ^ e11 * 17 * 23 * 29 ^ 3 * 31 * 37 * 41 := by ring
    exact lt_of_le_of_lt (by rw [heq]; exact h1) hlt
  · have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17)) h23_ge)
      (le_refl (29 ^ 3))) h31_ge) hp1_ge) hp2_ge
    have heq : 3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * (23 * 31 * 37 * 41) =
        3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 * 29 ^ 3 * 31 * 37 * 41 := by ring
    exact lt_of_le_of_lt (by rw [heq]; exact h1) hlt
  · have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3)) h31_ge) hp1_ge) hp2_ge
    have heq : 3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * (31 * 37 * 41) =
        3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 * 37 * 41 := by ring
    exact lt_of_le_of_lt (by rw [heq]; exact h1) hlt
  · have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left
      (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0) hp1_ge) hp2_ge
    have heq : 3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0 * (37 * 41) =
        3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * 37 * 41 := by ring
    exact lt_of_le_of_lt (by rw [heq]; exact h1) hlt

private lemma close_residual_h1 {e7 e11 e17 e23 a0 p1 a1 p2 a2 : ℕ}
    (he7 : 1 ≤ e7) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17) (he23 : 1 ≤ e23)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2)
    (h37 : 37 ≤ p1) (h12 : p1 + 2 ≤ p2)
    (ha0 : 1 ≤ a0) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2)
    (hlt : 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2 < LIMIT)
    (hweird : (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2).Weird)
    (hdef : ∀ d ∈ (3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2).properDivisors, d.Deficient) :
    False := by
  let n0 := 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0
  let M := n0 * p1 ^ a1
  let N := M * p2 ^ a2
  have hn0_pos : 0 < n0 := by positivity
  have hM_pos : 0 < M := Nat.mul_pos hn0_pos (pow_pos hp1.pos a1)
  have hN_pos : 0 < N := Nat.mul_pos hM_pos (pow_pos hp2.pos a2)
  have hab : 2 * N < ArithmeticFunction.sigma 1 N := by
    have hab' : N < ∑ d ∈ N.properDivisors, d := hweird.1
    have hsum := sigma_eq_sum_properDivisors_add hN_pos
    omega
  have hsig_n0 : ArithmeticFunction.sigma 1 n0 =
      4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 * sigmaPE 31 a0 :=
    sigma_seven_h1
  have hsig_M : ArithmeticFunction.sigma 1 M =
      4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 * sigmaPE 31 a0 * sigmaPE p1 a1 :=
    sigma_eight_h1 hp1 h37
  have hsig_N : ArithmeticFunction.sigma 1 N =
      4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 * sigmaPE 31 a0 * sigmaPE p1 a1 * sigmaPE p2 a2 :=
    sigma_nine_h1 hp1 hp2 h37 (by omega)
  have hE6 : ArithmeticFunction.sigma 1 N - 2 * N = 6 :=
    excess_eq_6_h1 he7 he11 he17 he23 hp1 hp2 ho1 ho2 h37 h12 ha0 ha1 ha2 hlt hweird
  have h7_dvd_N : 7 ∣ N :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 7 (Nat.ne_of_gt he7)) 3) _) _) _) _) _) _) _
  have h11_dvd_N : 11 ∣ N :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 11 (Nat.ne_of_gt he11)) _) _) _) _) _) _) _
  have h17_dvd_N : 17 ∣ N :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 17 (Nat.ne_of_gt he17)) _) _) _) _) _) _
  have h23_dvd_N : 23 ∣ N :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 23 (Nat.ne_of_gt he23)) _) _) _) _) _
  have h29_dvd_N : 29 ∣ N :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 29 (by decide : (3 : ℕ) ≠ 0)) _) _) _) _
  have h31_dvd_N : 31 ∣ N :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 31 (Nat.ne_of_gt ha0)) _) _) _
  have hnd7 : ¬ 7 ∣ ArithmeticFunction.sigma 1 N :=
    not_dvd_sigma_of_not_dvd_delta h7_dvd_N hab (by rw [hE6]; decide)
  have hnd11 : ¬ 11 ∣ ArithmeticFunction.sigma 1 N :=
    not_dvd_sigma_of_not_dvd_delta h11_dvd_N hab (by rw [hE6]; decide)
  have hnd17 : ¬ 17 ∣ ArithmeticFunction.sigma 1 N :=
    not_dvd_sigma_of_not_dvd_delta h17_dvd_N hab (by rw [hE6]; decide)
  have hnd23 : ¬ 23 ∣ ArithmeticFunction.sigma 1 N :=
    not_dvd_sigma_of_not_dvd_delta h23_dvd_N hab (by rw [hE6]; decide)
  have hnd29 : ¬ 29 ∣ ArithmeticFunction.sigma 1 N :=
    not_dvd_sigma_of_not_dvd_delta h29_dvd_N hab (by rw [hE6]; decide)
  have hnd31 : ¬ 31 ∣ ArithmeticFunction.sigma 1 N :=
    not_dvd_sigma_of_not_dvd_delta h31_dvd_N hab (by rw [hE6]; decide)
  obtain ⟨hok7, hok11, hok17, hok23, hok31, hokp1, hokp2⟩ :=
    extract_okPE_h1 hsig_N hnd7 hnd11 hnd17 hnd23 hnd29 hnd31
  have hn0_def : 4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 * sigmaPE 31 a0 < 2 * n0 := by
    have hn0_prop : n0 ∈ N.properDivisors := by
      have hN_mul : N = n0 * (p1 ^ a1 * p2 ^ a2) := mul_assoc n0 (p1 ^ a1) (p2 ^ a2)
      refine Nat.mem_properDivisors.mpr ⟨⟨p1 ^ a1 * p2 ^ a2, hN_mul⟩, ?_⟩
      have h1 : 37 ≤ p1 ^ a1 := le_trans h37 (Nat.le_self_pow (Nat.ne_of_gt ha1) p1)
      have h2 : 39 ≤ p2 ^ a2 := le_trans (le_trans (Nat.add_le_add_right h37 2) h12)
        (Nat.le_self_pow (Nat.ne_of_gt ha2) p2)
      have hgt1 : 1 < p1 ^ a1 * p2 ^ a2 := lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul h1 h2)
      rw [hN_mul]
      exact lt_mul_of_one_lt_right hn0_pos hgt1
    have hd := (deficient_iff_sigma_lt hn0_pos).mp (hdef n0 hn0_prop)
    rwa [hsig_n0] at hd
  have hM_def : 4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 * sigmaPE 31 a0 * sigmaPE p1 a1 < 2 * M := by
    have hM_prop : M ∈ N.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p2 ^ a2, rfl⟩, ?_⟩
      have hgt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by norm_num : 1 < 39)
        (le_trans (le_trans (Nat.add_le_add_right h37 2) h12) (Nat.le_self_pow (Nat.ne_of_gt ha2) p2))
      exact lt_mul_of_one_lt_right hM_pos hgt1
    have hd := (deficient_iff_sigma_lt hM_pos).mp (hdef M hM_prop)
    rwa [hsig_M] at hd
  obtain ⟨hlt7, hlt11, hlt17, hlt23, hlt31⟩ :=
    size_bounds_h1 he11 he17 he23 hp2 ho2 h37 h12 ha0 ha1 ha2 hlt
  have hdisp := checkE7_dispatch he7 he11 he17 he23 ha0 hok7 hok11 hok17 hok23 hok31
    hlt7 hlt11 hlt17 hlt23 hlt31
  let n0' := 3 * 29 ^ 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 31 ^ a0
  let s0' := 4 * 25260 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * sigmaPE 31 a0
  have hn0_eq : n0' = n0 := by dsimp only [n0', n0]; ring
  have hs0_eq : s0' = 4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 17 e17 * sigmaPE 23 e23 * 25260 * sigmaPE 31 a0 := by
    dsimp only [s0']; ring
  have hlt' : n0' * p1 ^ a1 * p2 ^ a2 < LIMIT := by rw [hn0_eq]; exact hlt
  have hdef0' : s0' < 2 * n0' := by rw [hn0_eq, hs0_eq]; exact hn0_def
  have hdef1' : s0' * sigmaPE p1 a1 < 2 * (n0' * p1 ^ a1) := by rw [hn0_eq, hs0_eq]; exact hM_def
  have hex' : s0' * sigmaPE p1 a1 * sigmaPE p2 a2 = 2 * (n0' * p1 ^ a1 * p2 ^ a2) + 6 := by
    have hS : s0' * sigmaPE p1 a1 * sigmaPE p2 a2 = ArithmeticFunction.sigma 1 N := by
      rw [hs0_eq, hsig_N]
    have hN' : n0' * p1 ^ a1 * p2 ^ a2 = N := by rw [hn0_eq]
    rw [hS, hN']
    exact (Nat.sub_eq_iff_eq_add hab.le).mp hE6 |>.trans (add_comm _ _)
  exact checkPrefix_sound h37 ho1 h12 ha1 ha2 hokp1 hokp2 hlt' hdef0' hdef1' hex'
    hdisp.1 hdisp.2.1 hdisp.2.2

end Erdos470Cut31P29E3H1

/- ### Part 5: Main theorem -/

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro ⟨h1, h2⟩ xs ys ⟨hxs, hys, hlen⟩ hpp n hlt hweird hdef
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, List.forall₂_nil_right_iff,
      reduceCtorEq, and_false, and_true] at hxs
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons, Nat.zero_add,
      Nat.reduceEqDiff, reduceCtorEq] at hlen
  clear hlen
  simp only [List.foldr_cons, List.foldr_nil] at hys
  rcases hys with ⟨hy0_ge, _, hy0_p, hy0_o, hy0_a, hy1_ge, _, hy1_p, hy1_o, hy1_a,
    hy2_ge, _, hy2_p, hy2_o, hy2_a, _⟩
  rcases hxs with ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩
  by_cases hp0_ge39 : 39 ≤ y0.1
  · refine h2 [x0, x1, x2, x3, x4, x5] [y0, y1, y2] ⟨?_, ?_, rfl⟩ hpp hlt hweird hdef
    · simp only [List.forall₂_cons, List.forall₂_nil_left_iff, reduceCtorEq, and_true]
      exact ⟨hx0, hx1, hx2, hx3, hx4, ⟨hx5.1, hx5.2.1, le_trans (by norm_num : 1 ≤ 3) hx5.2.2.1,
        fun h => False.elim h⟩⟩
    · simp only [List.foldr_cons, List.foldr_nil]
      exact ⟨hp0_ge39, by omega, hy0_p, hy0_o, hy0_a, hy1_ge, by omega, hy1_p, hy1_o, hy1_a,
        hy2_ge, by omega, hy2_p, hy2_o, hy2_a, trivial⟩
  · have hp0_cases : y0.1 = 31 ∨ y0.1 = 37 := by
      have hne33 : y0.1 ≠ 33 := fun h => by rw [h] at hy0_p; norm_num at hy0_p
      have hne35 : y0.1 ≠ 35 := fun h => by rw [h] at hy0_p; norm_num at hy0_p
      rcases hy0_o with ⟨k, hk⟩
      omega
    rcases hp0_cases with hp0_31 | hp0_37
    · rcases x0 with ⟨p_3, e3⟩
      rcases x1 with ⟨p_7, e7⟩
      rcases x2 with ⟨p_11, e11⟩
      rcases x3 with ⟨p_17, e17⟩
      rcases x4 with ⟨p_23, e23⟩
      rcases x5 with ⟨p_29, e29⟩
      rcases y0 with ⟨p0, a0⟩
      rcases y1 with ⟨p1, a1⟩
      rcases y2 with ⟨p2, a2⟩
      dsimp only at hx0 hx1 hx2 hx3 hx4 hx5 hy0_ge hy0_p hy0_o hy0_a hy1_ge hy1_p hy1_o hy1_a hy2_ge hy2_p hy2_o hy2_a hp0_31
      have hp_3 : p_3 = 3 := hx0.2.1.symm
      have he_3 : e3 = 1 := (hx0.2.2.2 trivial).symm
      have hp_7 : p_7 = 7 := hx1.2.1.symm
      have hp_11 : p_11 = 11 := hx2.2.1.symm
      have hp_17 : p_17 = 17 := hx3.2.1.symm
      have hp_23 : p_23 = 23 := hx4.2.1.symm
      have hp_29 : p_29 = 29 := hx5.2.1.symm
      have he_29 : e29 = 3 := (hx5.2.2.2 trivial).symm
      subst hp_3 he_3 hp_7 hp_11 hp_17 hp_23 hp_29 he_29 hp0_31
      have h37 : 37 ≤ p1 := by
        have hne33 : p1 ≠ 33 := fun h => by rw [h] at hy1_p; norm_num at hy1_p
        have hne35 : p1 ≠ 35 := fun h => by rw [h] at hy1_p; norm_num at hy1_p
        rcases hy1_o with ⟨k, hk⟩
        omega
      have hn_eq : n = 3 * 7 ^ e7 * 11 ^ e11 * 17 ^ e17 * 23 ^ e23 * 29 ^ 3 * 31 ^ a0 * p1 ^ a1 * p2 ^ a2 := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, pow_one, mul_one]
        ring
      rw [hn_eq] at hlt hweird hdef
      exact Erdos470Cut31P29E3H1.close_residual_h1
        hx1.2.2.1 hx2.2.2.1 hx3.2.2.1 hx4.2.2.1
        hy1_p hy2_p hy1_o hy2_o h37 hy2_ge hy0_a hy1_a hy2_a hlt hweird hdef
    · refine h1 [x0, x1, x2, x3, x4, x5, y0] [y1, y2] ⟨?_, ?_, rfl⟩ hpp hlt hweird hdef
      · simp only [List.forall₂_cons, List.forall₂_nil_left_iff, reduceCtorEq, and_true]
        exact ⟨hx0, hx1, hx2, hx3, hx4,
          ⟨hx5.1, hx5.2.1, le_trans (by norm_num : 1 ≤ 3) hx5.2.2.1, fun h => False.elim h⟩,
          ⟨hy0_p, hp0_37.symm, hy0_a, fun h => False.elim h⟩⟩
      · simp only [List.foldr_cons, List.foldr_nil]
        exact ⟨by omega, by omega, hy1_p, hy1_o, hy1_a, hy2_ge, by omega, hy2_p, hy2_o, hy2_a, trivial⟩
