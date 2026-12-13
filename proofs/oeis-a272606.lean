import OMAStatements.S_oeis_a272606

open OMA.S_oeis_a272606

namespace OMA.P_oeis_a272606

/-!
# Proof of `oeis-a272606` (Refutation of Alaoglu and Erdős's second conjecture)

We exhibit Guy Robin's smallest counterexample `H = A002182(815) ≈ 3.622794 × 10^65`:
`H = 2^10 * 3^6 * 5^4 * 7^2 * 11^2 * 13^2 * 17^2 * 19^2 * ∏_{23 ≤ p ≤ 137, p prime} p`.

1. To prove `IsHighlyComposite H`, we use a pure rational Ramanujan-Nicolas benefit certificate
   with exponent ratio `ε = 7 / 50`, weight `w p e = (e + 1)^50 / p^(7 * e)`, and discrete cost
   base `α = 20 / 21` with budget `29`. Every prime `p ≥ 173` is forced to exponent `0`, every
   prime in `{11, 13}` to exponent `2`, and every prime in `[23, 113]` to exponent `1`. The
   remaining `15` active primes are exhausted by a verified branch-and-bound DFS of `1444` leaves.
2. To prove `¬ IsHighlyComposite (H / p)` for every prime `p ∣ H`, we use an equal-exponent swap
   `H / q < H / p` (with `q = 19` or `q = 137`) for 28 of the 33 prime factors, and explicit
   local prime-factor modifications for the remaining 5 primes `p ∈ {2, 3, 5, 19, 137}`.
-/

/-! ## Part 1: Factorization and divisor-count lemmas -/

private lemma card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma prod_prime_pow_factorization {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : n.primeFactors ⊆ S) :
    (∏ p ∈ S, p ^ n.factorization p) = n := by
  have hsub : (∏ p ∈ n.primeFactors, p ^ n.factorization p) =
      ∏ p ∈ S, p ^ n.factorization p := by
    refine Finset.prod_subset hS fun p _ hp => ?_
    have h0 : n.factorization p = 0 := by
      by_contra hne
      have hmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hmem
      exact hp hmem
    simp [h0]
  rw [← hsub]
  exact Nat.prod_factorization_pow_eq_self hn.ne'

private lemma card_divisors_eq_prod {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : n.primeFactors ⊆ S) (hSp : ∀ p ∈ S, p.Prime) :
    n.divisors.card = ∏ p ∈ S, (n.factorization p + 1) := by
  conv_lhs => rw [← prod_prime_pow_factorization hn S hS]
  rw [← ArithmeticFunction.sigma_zero_apply]
  have hpair : (S : Set ℕ).Pairwise
      (Function.onFun Nat.Coprime (fun p => p ^ n.factorization p)) := by
    intro p hp q hq hpq
    exact ((hSp p hp).coprime_iff_not_dvd.mpr fun hdvd =>
      hpq ((Nat.prime_dvd_prime_iff_eq (hSp p hp) (hSp q hq)).mp hdvd)).pow _ _
  rw [ArithmeticFunction.isMultiplicative_sigma.map_prod _ S hpair]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [ArithmeticFunction.sigma_zero_apply, card_divisors_prime_pow (hSp p hp)]

private lemma prod_prime_pow_pos {S : Finset ℕ} (hSp : ∀ p ∈ S, p.Prime) (f : ℕ → ℕ) :
    0 < ∏ p ∈ S, p ^ f p :=
  Finset.prod_pos fun p hp => pow_pos (hSp p hp).pos _

private lemma factorization_prod_prime_pow {S : Finset ℕ} (hSp : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ S, p ^ f p).factorization q = if q ∈ S then f q else 0 := by
  have hne : ∀ p ∈ S, p ^ f p ≠ 0 := fun p hp => (pow_pos (hSp p hp).pos _).ne'
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm : ∀ p ∈ S, (p ^ f p).factorization q = if p = q then f p else 0 := by
    intro p hp
    rw [(hSp p hp).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm]
  by_cases hq : q ∈ S
  · simp [hq]
  · rw [if_neg hq]
    exact Finset.sum_eq_zero fun p hp => if_neg (fun (h : p = q) => hq (h ▸ hp))

private lemma primeFactors_prod_prime_pow_subset {S : Finset ℕ} (hSp : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℕ) :
    (∏ p ∈ S, p ^ f p).primeFactors ⊆ S := by
  intro q hq
  rw [← Nat.support_factorization, Finsupp.mem_support_iff,
      factorization_prod_prime_pow hSp f q] at hq
  by_contra hnot
  simp [hnot] at hq

private lemma card_divisors_prod_prime_pow {S : Finset ℕ} (hSp : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℕ) :
    (∏ p ∈ S, p ^ f p).divisors.card = ∏ p ∈ S, (f p + 1) := by
  rw [card_divisors_eq_prod (prod_prime_pow_pos hSp f) S
      (primeFactors_prod_prime_pow_subset hSp f) hSp]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [factorization_prod_prime_pow hSp f p, if_pos hp]

/-! ## Part 2: Prime lists, target exponents, and Robin's witness `H` -/

/-- Specification for each of the 15 active primes:
`(p, eOpt p, eMin, eMax, [(e, p^e, cost), ...])`, ordered for a small DFS tree. -/
private def activeSpecs : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [ (167, 0, 0, 1, [(0, 1, 0), (1, 167, 23)])
  , (163, 0, 0, 1, [(0, 1, 0), (1, 163, 20)])
  , (157, 0, 0, 1, [(0, 1, 0), (1, 157, 15)])
  , (127, 1, 0, 1, [(1, 127, 0), (0, 1, 15)])
  , (7,   3, 2, 3, [(3, 343, 0), (2, 49, 15)])
  , (131, 1, 0, 1, [(1, 131, 0), (0, 1, 10)])
  , (17,  2, 1, 2, [(2, 289, 0), (1, 17, 9)])
  , (151, 0, 0, 1, [(0, 1, 0), (1, 151, 9)])
  , (149, 0, 0, 1, [(0, 1, 0), (1, 149, 7)])
  , (19,  1, 1, 2, [(1, 19, 0), (2, 361, 6)])
  , (137, 1, 0, 1, [(1, 137, 0), (0, 1, 4)])
  , (139, 1, 0, 1, [(1, 139, 0), (0, 1, 2)])
  , (5,   3, 3, 4, [(3, 125, 0), (4, 625, 2)])
  , (2,   9, 8, 11, [(9, 512, 0), (10, 1024, 1), (8, 256, 8), (11, 2048, 12)])
  , (3,   6, 5, 7, [(5, 243, 0), (6, 729, 0), (7, 2187, 20)])
  ]

private def activePrimes : List ℕ := activeSpecs.map (·.1)
private def fixedPrimes2 : List ℕ := [11, 13]
private def fixedPrimes1 : List ℕ :=
  [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
private def fixedPrimes : List ℕ := fixedPrimes2 ++ fixedPrimes1
private def allPrimes : List ℕ := activePrimes ++ fixedPrimes

private def activePrimesSet : Finset ℕ := activePrimes.toFinset
private def fixedPrimesSet : Finset ℕ := fixedPrimes.toFinset
private def allPrimesSet : Finset ℕ := allPrimes.toFinset

private lemma allPrimes_nodup : allPrimes.Nodup := by decide
private lemma activePrimes_nodup : activePrimes.Nodup := by decide
set_option maxRecDepth 4096 in
private lemma allPrimes_prime : ∀ p ∈ allPrimes, p.Prime := by decide
private lemma allPrimesSet_prime : ∀ p ∈ allPrimesSet, p.Prime := by
  intro p hp
  exact allPrimes_prime p (List.mem_toFinset.mp hp)

set_option maxRecDepth 8192 in
private lemma prime_lt_173_mem_allPrimes : ∀ p < 173, p.Prime → p ∈ allPrimes := by decide

private lemma active_disjoint_fixed : Disjoint activePrimesSet fixedPrimesSet := by decide

private lemma allPrimesSet_eq_union :
    allPrimesSet = activePrimesSet ∪ fixedPrimesSet := by
  ext p
  simp [allPrimesSet, activePrimesSet, fixedPrimesSet, allPrimes]

/-- Optimal exponent at `ε = 7 / 50` for every prime `p`. -/
private def eOpt (p : ℕ) : ℕ :=
  match p with
  | 2 => 9
  | 3 => 6
  | 5 => 3
  | 7 => 3
  | 11 => 2
  | 13 => 2
  | 17 => 2
  | p => if 19 ≤ p ∧ p ≤ 139 ∧ p ∈ allPrimes then 1 else 0

/-- Prime exponents of Robin's counterexample `H = A002182(815)`. -/
private def eH (p : ℕ) : ℕ :=
  match p with
  | 2 => 10
  | 3 => 6
  | 5 => 4
  | 7 => 2
  | 11 => 2
  | 13 => 2
  | 17 => 2
  | 19 => 2
  | p => if 23 ≤ p ∧ p ≤ 137 ∧ p ∈ allPrimes then 1 else 0

/-- Robin's counterexample `H = A002182(815)`. -/
private def H : ℕ := ∏ p ∈ allPrimesSet, p ^ eH p

private def H_act : ℕ := 5436309959904781440000
private def DH_act : ℕ := 83160

private lemma H_pos : 0 < H := prod_prime_pow_pos allPrimesSet_prime eH

private lemma H_factorization (q : ℕ) : H.factorization q = eH q := by
  unfold H
  rw [factorization_prod_prime_pow allPrimesSet_prime eH q]
  by_cases hq : q ∈ allPrimesSet
  · simp [hq]
  · rw [if_neg hq]
    have hnot : q ∉ allPrimes := fun h => hq (List.mem_toFinset.mpr h)
    have h0 : eH q = 0 := by
      unfold eH
      split <;> simp_all [allPrimes, activePrimes, activeSpecs, fixedPrimes, fixedPrimes2, fixedPrimes1]
    exact h0.symm

private lemma one_lt_H : 1 < H := by
  have h2 : (2 : ℕ) ∈ allPrimesSet := by decide
  have hdvd : 2 ^ eH 2 ∣ H := Finset.dvd_prod_of_mem (fun p => p ^ eH p) h2
  have hle : 2 ^ eH 2 ≤ H := Nat.le_of_dvd H_pos hdvd
  have h2e : 1 < 2 ^ eH 2 := by decide
  omega

private lemma H_act_eq : (∏ p ∈ activePrimesSet, p ^ eH p) = H_act := by
  rw [activePrimesSet, List.prod_toFinset _ activePrimes_nodup]
  decide

private lemma DH_act_eq : (∏ p ∈ activePrimesSet, (eH p + 1)) = DH_act := by
  rw [activePrimesSet, List.prod_toFinset _ activePrimes_nodup]
  decide

private lemma H_eq_mul_fixed : H = H_act * ∏ p ∈ fixedPrimesSet, p ^ eH p := by
  unfold H
  rw [allPrimesSet_eq_union, Finset.prod_union active_disjoint_fixed, H_act_eq]

private lemma card_divisors_H_eq_mul_fixed :
    H.divisors.card = DH_act * ∏ p ∈ fixedPrimesSet, (eH p + 1) := by
  unfold H
  rw [card_divisors_prod_prime_pow allPrimesSet_prime eH,
      allPrimesSet_eq_union, Finset.prod_union active_disjoint_fixed, DH_act_eq]

/-! ## Part 3: Rational weight function `w`, unimodality, and threshold `T` -/

/-- Local weight `w p e = (e + 1)^50 / p^(7 * e)` corresponding to `ε = 7 / 50`. -/
private def w (p e : ℕ) : ℚ := ((e + 1 : ℚ) ^ 50) / ((p : ℚ) ^ (7 * e))

/-- Normalized local ratio `r p e = w p e / w p (eOpt p)`. -/
private def r (p e : ℕ) : ℚ := w p e / w p (eOpt p)

private def Tnum : ℕ := 11 ^ 50 * 3 ^ 100 * 7 ^ 7 * 139 ^ 7
private def Tden : ℕ := 16 ^ 89 * 2 * 5 ^ 7 * 19 ^ 7
private def T : ℚ := (Tnum : ℚ) / (Tden : ℚ)

private lemma w_zero (p : ℕ) : w p 0 = 1 := by
  simp [w]

private lemma w_pos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < w p e := by
  unfold w
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  positivity

private lemma r_pos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < r p e :=
  div_pos (w_pos hp e) (w_pos hp (eOpt p))

private lemma r_self {p : ℕ} (hp : 0 < p) : r p (eOpt p) = 1 :=
  div_self (w_pos hp (eOpt p)).ne'

private lemma w_le_iff {p : ℕ} (hp : 0 < p) (e₁ e₂ : ℕ) :
    w p e₁ ≤ w p e₂ ↔ (e₁ + 1) ^ 50 * p ^ (7 * e₂) ≤ (e₂ + 1) ^ 50 * p ^ (7 * e₁) := by
  unfold w
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have h1 : (0 : ℚ) < (p : ℚ) ^ (7 * e₁) := pow_pos hpq _
  have h2 : (0 : ℚ) < (p : ℚ) ^ (7 * e₂) := pow_pos hpq _
  rw [div_le_div_iff₀ h1 h2]
  norm_cast

private lemma r_le_T_iff {p : ℕ} (hp : 0 < p) (e : ℕ) :
    r p e ≤ T ↔ (e + 1) ^ 50 * p ^ (7 * eOpt p) * Tden ≤
      (eOpt p + 1) ^ 50 * p ^ (7 * e) * Tnum := by
  unfold r w T
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hpe : (0 : ℚ) < (p : ℚ) ^ (7 * e) := pow_pos hpq _
  have hpe0 : (0 : ℚ) < (p : ℚ) ^ (7 * eOpt p) := pow_pos hpq _
  have he0 : (0 : ℚ) < ((eOpt p : ℚ) + 1) ^ 50 := by positivity
  have hTden_nat : 0 < Tden := by unfold Tden; positivity
  have hTden : (0 : ℚ) < (Tden : ℚ) := by exact_mod_cast hTden_nat
  have hdiv : ((e + 1 : ℚ) ^ 50 / (p : ℚ) ^ (7 * e)) /
      (((eOpt p : ℚ) + 1) ^ 50 / (p : ℚ) ^ (7 * eOpt p)) =
      ((e + 1 : ℚ) ^ 50 * (p : ℚ) ^ (7 * eOpt p)) /
      (((eOpt p : ℚ) + 1) ^ 50 * (p : ℚ) ^ (7 * e)) := by
    field_simp [hpe.ne', hpe0.ne', he0.ne']
  rw [hdiv, div_le_div_iff₀ (mul_pos he0 hpe) hTden]
  have hrhs : (Tnum : ℚ) * (((eOpt p : ℚ) + 1) ^ 50 * (p : ℚ) ^ (7 * e)) =
      ((eOpt p : ℚ) + 1) ^ 50 * (p : ℚ) ^ (7 * e) * (Tnum : ℚ) := by ring
  rw [hrhs]
  norm_cast

private lemma r_le_alpha_pow_iff {p : ℕ} (hp : 0 < p) (e c : ℕ) :
    r p e ≤ (20 / 21 : ℚ) ^ c ↔
      (e + 1) ^ 50 * p ^ (7 * eOpt p) * 21 ^ c ≤
      (eOpt p + 1) ^ 50 * p ^ (7 * e) * 20 ^ c := by
  unfold r w
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hpe : (0 : ℚ) < (p : ℚ) ^ (7 * e) := pow_pos hpq _
  have hpe0 : (0 : ℚ) < (p : ℚ) ^ (7 * eOpt p) := pow_pos hpq _
  have he0 : (0 : ℚ) < ((eOpt p : ℚ) + 1) ^ 50 := by positivity
  have h21 : (0 : ℚ) < (21 : ℚ) ^ c := by positivity
  have hdiv : ((e + 1 : ℚ) ^ 50 / (p : ℚ) ^ (7 * e)) /
      (((eOpt p : ℚ) + 1) ^ 50 / (p : ℚ) ^ (7 * eOpt p)) =
      ((e + 1 : ℚ) ^ 50 * (p : ℚ) ^ (7 * eOpt p)) /
      (((eOpt p : ℚ) + 1) ^ 50 * (p : ℚ) ^ (7 * e)) := by
    field_simp [hpe.ne', hpe0.ne', he0.ne']
  rw [hdiv, div_pow, div_le_div_iff₀ (mul_pos he0 hpe) h21]
  have hrhs : (20 : ℚ) ^ c * (((eOpt p : ℚ) + 1) ^ 50 * (p : ℚ) ^ (7 * e)) =
      ((eOpt p : ℚ) + 1) ^ 50 * (p : ℚ) ^ (7 * e) * (20 : ℚ) ^ c := by ring
  rw [hrhs]
  norm_cast

/-- Step ratio `w p (e + 1) / w p e` is antitone in `e`. -/
private lemma w_step_anti {p : ℕ} (hp : 0 < p) {k e : ℕ} (hke : k ≤ e) :
    w p (e + 1) / w p e ≤ w p (k + 1) / w p k := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hstep : ∀ m : ℕ, w p (m + 1) / w p m = (((m : ℚ) + 2) / ((m : ℚ) + 1)) ^ 50 / (p : ℚ) ^ 7 := by
    intro m
    unfold w
    have h1 : ((m + 1 : ℕ) : ℚ) + 1 = (m : ℚ) + 2 := by push_cast; ring
    have hmul : 7 * (m + 1) = 7 * m + 7 := by ring
    rw [h1, hmul, pow_add, div_pow]
    have hpm : (p : ℚ) ^ (7 * m) ≠ 0 := (pow_pos hpq _).ne'
    have hp7 : (p : ℚ) ^ 7 ≠ 0 := (pow_pos hpq _).ne'
    have hm1 : ((m : ℚ) + 1) ^ 50 ≠ 0 := by positivity
    rw [div_div_div_eq, div_div]
    have hnum : ((m : ℚ) + 2) ^ 50 * (p : ℚ) ^ (7 * m) =
        ((m : ℚ) + 2) ^ 50 * (p : ℚ) ^ (7 * m) := rfl
    have hden : (p : ℚ) ^ (7 * m) * (p : ℚ) ^ 7 * ((m : ℚ) + 1) ^ 50 =
        (((m : ℚ) + 1) ^ 50 * (p : ℚ) ^ 7) * (p : ℚ) ^ (7 * m) := by ring
    rw [hden, mul_div_mul_right _ _ hpm]
  rw [hstep e, hstep k]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hpq.le 7)
  refine pow_le_pow_left₀ (by positivity) ?_ 50
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hkeq : (k : ℚ) ≤ (e : ℚ) := by exact_mod_cast hke
  nlinarith

private lemma w_anti_right {p : ℕ} (hp : 0 < p) {a : ℕ} (hstep : w p (a + 1) ≤ w p a) :
    ∀ {e : ℕ}, a ≤ e → w p e ≤ w p a := by
  intro e hae
  induction e, hae using Nat.le_induction with
  | base => exact le_rfl
  | succ m ham ih =>
    have h1 : w p (m + 1) / w p m ≤ 1 := by
      have hle := w_step_anti hp ham
      have ha1 : w p (a + 1) / w p a ≤ 1 := (div_le_one (w_pos hp a)).mpr hstep
      exact hle.trans ha1
    have h2 : w p (m + 1) ≤ w p m := (div_le_one (w_pos hp m)).mp h1
    exact h2.trans ih

private lemma w_mono_left {p : ℕ} (hp : 0 < p) {a : ℕ} (hstep : w p a ≤ w p (a + 1)) :
    ∀ {e : ℕ}, e ≤ a + 1 → w p e ≤ w p (a + 1) := by
  have hinc : ∀ m ≤ a, w p m ≤ w p (m + 1) := by
    intro m hma
    have hge := w_step_anti hp hma
    have ha1 : 1 ≤ w p (a + 1) / w p a := (one_le_div (w_pos hp a)).mpr hstep
    exact (one_le_div (w_pos hp m)).mp (ha1.trans hge)
  have hdiff : ∀ d e : ℕ, e + d = a + 1 → w p e ≤ w p (a + 1) := by
    intro d
    induction d with
    | zero =>
      intro e h; simp at h; rw [h]
    | succ d ih =>
      intro e h
      have hle : e ≤ a := by omega
      exact (hinc e hle).trans (ih (e + 1) (by omega))
  intro e hea
  exact hdiff (a + 1 - e) e (by omega)

/-- Product formula for `(d(n)^50) / n^7` in terms of `w`. -/
private lemma weight_prod_eq {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : n.primeFactors ⊆ S) (hSp : ∀ p ∈ S, p.Prime) :
    ((n.divisors.card : ℚ) ^ 50) / ((n : ℚ) ^ 7) = ∏ p ∈ S, w p (n.factorization p) := by
  rw [card_divisors_eq_prod hn S hS hSp]
  conv_lhs =>
    arg 2
    rw [← prod_prime_pow_factorization hn S hS]
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold w
  rw [← pow_mul, mul_comm (n.factorization p) 7]

/-- Product of `r p (eH p)` over `allPrimesSet` equals `T`. -/
private lemma prod_r_eH_eq_T : (∏ p ∈ allPrimesSet, r p (eH p)) = T := by
  have hsub : ({2, 5, 7, 19, 139} : Finset ℕ) ⊆ allPrimesSet := by decide
  have hprod : (∏ p ∈ ({2, 5, 7, 19, 139} : Finset ℕ), r p (eH p)) =
      ∏ p ∈ allPrimesSet, r p (eH p) := by
    refine Finset.prod_subset hsub fun p hp hnot => ?_
    have hp_mem : p ∈ allPrimes := List.mem_toFinset.mp hp
    have heq : eH p = eOpt p := by
      have hall : ∀ q ∈ allPrimes, q ≠ 2 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 139 → eH q = eOpt q := by
        decide
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hall p hp_mem hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1 hnot.2.2.2.2
    rw [heq, r_self (allPrimesSet_prime p hp).pos]
  rw [← hprod]
  have h5 : (∏ p ∈ ({2, 5, 7, 19, 139} : Finset ℕ), r p (eH p)) =
      r 2 10 * (r 5 4 * (r 7 2 * (r 19 2 * r 139 0))) := by
    simp [Finset.prod_insert, Finset.prod_singleton, eH]
  rw [h5]
  have he2 : eOpt 2 = 9 := by decide
  have he5 : eOpt 5 = 3 := by decide
  have he7 : eOpt 7 = 3 := by decide
  have he19 : eOpt 19 = 1 := by decide
  have he139 : eOpt 139 = 1 := by decide
  unfold r w T Tnum Tden
  rw [he2, he5, he7, he19, he139]
  push_cast
  field_simp
  norm_num

/-! ## Part 4: Verification of all local bounds and optimality of `eOpt` -/

private def specValid (entry : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  let (p, e0, emin, emax, opts) := entry
  decide (e0 = eOpt p) &&
  decide (emin ≤ e0) &&
  decide (e0 ≤ emax) &&
  decide (e0 = 0 ∨ e0 ^ 50 * p ^ 7 ≤ (e0 + 1) ^ 50) &&
  decide ((e0 + 2) ^ 50 ≤ (e0 + 1) ^ 50 * p ^ 7) &&
  decide (emin = 0 ∨ emin ^ 50 * p ^ (7 * e0) * Tden ≤ (e0 + 1) ^ 50 * p ^ (7 * (emin - 1)) * Tnum) &&
  decide ((emax + 2) ^ 50 * p ^ (7 * e0) * Tden ≤ (e0 + 1) ^ 50 * p ^ (7 * (emax + 1)) * Tnum) &&
  (List.range' emin (emax - emin + 1)).all (fun e => opts.any (fun (e', _, _) => decide (e' = e))) &&
  opts.all (fun (e, pe, c) =>
    decide (pe = p ^ e) &&
    decide ((e + 1) ^ 50 * p ^ (7 * e0) * 21 ^ c ≤ (e0 + 1) ^ 50 * p ^ (7 * e) * 20 ^ c))

private lemma activeSpecs_valid : activeSpecs.all specValid = true := by decide

private lemma pow_alpha_29_le_T : ((20 / 21 : ℚ) ^ 29) ≤ T := by
  unfold T
  have hTden : (0 : ℚ) < (Tden : ℚ) := by exact_mod_cast (by unfold Tden; positivity : 0 < Tden)
  rw [div_pow, div_le_div_iff₀ (by positivity) hTden]
  have hnat : 20 ^ 29 * Tden ≤ Tnum * 21 ^ 29 := by decide
  exact_mod_cast hnat

private lemma bound_149 : 2 ^ 50 ≤ 149 ^ 7 := by decide
private lemma bound_173_T : 2 ^ 50 * Tden ≤ 173 ^ 7 * Tnum := by decide
private lemma bound_139 : 139 ^ 7 ≤ 2 ^ 50 := by decide
private lemma bound_19 : 3 ^ 50 ≤ 2 ^ 50 * 19 ^ 7 := by decide
private lemma bound_113_T : 113 ^ 7 * Tden ≤ 2 ^ 50 * Tnum := by decide
private lemma bound_23_T : 3 ^ 50 * Tden ≤ 2 ^ 50 * 23 ^ 7 * Tnum := by decide
private lemma bound_13_opt_L : 2 ^ 50 * 13 ^ 7 ≤ 3 ^ 50 := by decide
private lemma bound_11_opt_R : 4 ^ 50 ≤ 3 ^ 50 * 11 ^ 7 := by decide
private lemma bound_13_T : 2 ^ 50 * 13 ^ 7 * Tden ≤ 3 ^ 50 * Tnum := by decide
private lemma bound_11_T : 4 ^ 50 * Tden ≤ 3 ^ 50 * 11 ^ 7 * Tnum := by decide

/-- For any prime `p ≥ 149`, `eOpt p = 0`. -/
private lemma eOpt_eq_zero_of_ge_149 {p : ℕ} (hp : 149 ≤ p) : eOpt p = 0 := by
  unfold eOpt
  split <;> first | omega | (simp; omega)

/-- For any prime `p ≥ 149`, `w p 1 ≤ w p 0 = 1`. -/
private lemma w_one_le_zero_of_ge_149 {p : ℕ} (hp : 149 ≤ p) : w p 1 ≤ w p 0 := by
  rw [w_le_iff (by omega)]
  have hpow : 149 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp 7
  have h2 := bound_149
  simpa using h2.trans hpow

/-- For any prime `p`, `r p e ≤ 1` for all `e`. -/
private lemma r_le_one {p : ℕ} (hp : p.Prime) (e : ℕ) : r p e ≤ 1 := by
  rw [r, div_le_one (w_pos hp.pos _)]
  by_cases h149 : 149 ≤ p
  · rw [eOpt_eq_zero_of_ge_149 h149]
    exact w_anti_right hp.pos (w_one_le_zero_of_ge_149 h149) (Nat.zero_le e)
  · have hmem : p ∈ allPrimes := prime_lt_173_mem_allPrimes p (by omega) hp
    -- Case split: active, fixed2, or fixed1
    have hstepL : eOpt p = 0 ∨ w p (eOpt p - 1) ≤ w p (eOpt p) := by
      by_cases hact : p ∈ activePrimes
      · obtain ⟨entry, hentry, hp_eq⟩ := List.mem_map.mp hact
        have hv := List.all_eq_true.mp activeSpecs_valid entry hentry
        rcases entry with ⟨p', e0, emin, emax, opts⟩
        simp only at hp_eq
        subst hp_eq
        simp only [specValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨he0, _⟩, _⟩, hL⟩, _⟩, _⟩, _⟩, _⟩, _⟩
        rw [← he0]
        by_cases h0 : e0 = 0
        · exact Or.inl h0
        · right
          have hle : e0 ^ 50 * p' ^ 7 ≤ (e0 + 1) ^ 50 := hL.resolve_left h0
          rw [w_le_iff hp.pos]
          have hmul : 7 * e0 = 7 * (e0 - 1) + 7 := by omega
          rw [hmul, pow_add, Nat.sub_add_cancel (by omega : 1 ≤ e0)]
          calc
            e0 ^ 50 * (p' ^ (7 * (e0 - 1)) * p' ^ 7)
                = (e0 ^ 50 * p' ^ 7) * p' ^ (7 * (e0 - 1)) := by ring
            _ ≤ (e0 + 1) ^ 50 * p' ^ (7 * (e0 - 1)) := Nat.mul_le_mul_right _ hle
      · have hfix : p ∈ fixedPrimes := by
          have := List.mem_append.mp hmem
          exact this.resolve_left hact
        rcases List.mem_append.mp hfix with h2 | h1
        · have hp2 : p = 11 ∨ p = 13 := by simpa [fixedPrimes2] using h2
          right
          rcases hp2 with rfl | rfl
          · rw [show eOpt 11 = 2 by decide, w_le_iff (by omega)]; decide
          · rw [show eOpt 13 = 2 by decide, w_le_iff (by omega)]; decide
        · have hrange : 23 ≤ p ∧ p ≤ 113 := by
            have hall : ∀ q ∈ fixedPrimes1, 23 ≤ q ∧ q ≤ 113 := by decide
            exact hall p h1
          have he1 : eOpt p = 1 := by
            unfold eOpt
            split <;> first | omega | (simp [hmem]; omega)
          right
          rw [he1, w_le_iff hp.pos]
          have hpow : p ^ 7 ≤ 139 ^ 7 := Nat.pow_le_pow_left (by omega) 7
          simpa using hpow.trans bound_139
    have hstepR : w p (eOpt p + 1) ≤ w p (eOpt p) := by
      by_cases hact : p ∈ activePrimes
      · obtain ⟨entry, hentry, hp_eq⟩ := List.mem_map.mp hact
        have hv := List.all_eq_true.mp activeSpecs_valid entry hentry
        rcases entry with ⟨p', e0, emin, emax, opts⟩
        simp only at hp_eq
        subst hp_eq
        simp only [specValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨he0, _⟩, _⟩, _⟩, hR⟩, _⟩, _⟩, _⟩, _⟩
        rw [← he0, w_le_iff hp.pos]
        have hmul : 7 * (e0 + 1) = 7 * e0 + 7 := by ring
        rw [hmul, pow_add]
        calc
          (e0 + 1 + 1) ^ 50 * p' ^ (7 * e0)
              = (e0 + 2) ^ 50 * p' ^ (7 * e0) := by ring
          _ ≤ ((e0 + 1) ^ 50 * p' ^ 7) * p' ^ (7 * e0) := Nat.mul_le_mul_right _ hR
          _ = (e0 + 1) ^ 50 * (p' ^ (7 * e0) * p' ^ 7) := by ring
      · have hfix : p ∈ fixedPrimes := (List.mem_append.mp hmem).resolve_left hact
        rcases List.mem_append.mp hfix with h2 | h1
        · have hp2 : p = 11 ∨ p = 13 := by simpa [fixedPrimes2] using h2
          rcases hp2 with rfl | rfl
          · rw [show eOpt 11 = 2 by decide, w_le_iff (by omega)]; decide
          · rw [show eOpt 13 = 2 by decide, w_le_iff (by omega)]; decide
        · have hrange : 23 ≤ p ∧ p ≤ 113 := by
            have hall : ∀ q ∈ fixedPrimes1, 23 ≤ q ∧ q ≤ 113 := by decide
            exact hall p h1
          have he1 : eOpt p = 1 := by
            unfold eOpt
            split <;> first | omega | (simp [hmem]; omega)
          rw [he1, w_le_iff hp.pos]
          have hpow : 19 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left (by omega) 7
          have h19 : 3 ^ 50 ≤ 2 ^ 50 * p ^ 7 :=
            bound_19.trans (Nat.mul_le_mul_left _ hpow)
          calc
            (1 + 1 + 1) ^ 50 * p ^ (7 * 1) = 3 ^ 50 * p ^ 7 := by ring
            _ ≤ (2 ^ 50 * p ^ 7) * p ^ 7 := Nat.mul_le_mul_right _ h19
            _ = (1 + 1) ^ 50 * p ^ (7 * (1 + 1)) := by ring
    by_cases hle : e ≤ eOpt p
    · by_cases h0 : eOpt p = 0
      · have : e = 0 := by omega
        rw [this, h0]
      · have hpos : 1 ≤ eOpt p := by omega
        have hL : w p (eOpt p - 1) ≤ w p (eOpt p) := hstepL.resolve_left h0
        have hstep' : w p (eOpt p - 1) ≤ w p (eOpt p - 1 + 1) := by
          rwa [Nat.sub_add_cancel hpos]
        have hres := w_mono_left hp.pos hstep' (e := e) (by omega)
        rwa [Nat.sub_add_cancel hpos] at hres
    · exact w_anti_right hp.pos hstepR (by omega)

/-- A product of ratios in `(0, 1]` is bounded above by any single factor. -/
private lemma prod_le_single {S : Finset ℕ} {f : ℕ → ℚ}
    (hf0 : ∀ p ∈ S, 0 ≤ f p) (hf1 : ∀ p ∈ S, f p ≤ 1) {q : ℕ} (hq : q ∈ S) :
    (∏ p ∈ S, f p) ≤ f q := by
  rw [← Finset.mul_prod_erase S f hq]
  have hrest : (∏ p ∈ S.erase q, f p) ≤ 1 :=
    Finset.prod_le_one (fun p hp => hf0 p (Finset.mem_of_mem_erase hp))
      (fun p hp => hf1 p (Finset.mem_of_mem_erase hp))
  calc
    f q * ∏ p ∈ S.erase q, f p ≤ f q * 1 := mul_le_mul_of_nonneg_left hrest (hf0 q hq)
    _ = f q := mul_one _

/-- If `p ≥ 173` is prime and `e ≥ 1`, then `r p e ≤ T`. -/
private lemma r_le_T_of_ge_173 {p : ℕ} (hp : p.Prime) (h173 : 173 ≤ p) {e : ℕ} (he : 1 ≤ e) :
    r p e ≤ T := by
  have h149 : 149 ≤ p := by omega
  have he0 : eOpt p = 0 := eOpt_eq_zero_of_ge_149 h149
  have hstep1 : w p 2 ≤ w p 1 := by
    have h01 := w_one_le_zero_of_ge_149 h149
    have h1 := w_step_anti hp.pos (k := 0) (e := 1) (by omega)
    have h01' : w p 1 / w p 0 ≤ 1 := (div_le_one (w_pos hp.pos 0)).mpr h01
    exact (div_le_one (w_pos hp.pos 1)).mp (h1.trans h01')
  have hle1 : w p e ≤ w p 1 := w_anti_right hp.pos hstep1 he
  have hr1 : r p e ≤ r p 1 := div_le_div_of_nonneg_right hle1 (w_pos hp.pos _).le
  refine hr1.trans ?_
  rw [r_le_T_iff hp.pos, he0]
  have hpow : 173 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left h173 7
  have h2 := bound_173_T
  calc
    (1 + 1) ^ 50 * p ^ (7 * 0) * Tden = 2 ^ 50 * Tden := by ring
    _ ≤ 173 ^ 7 * Tnum := h2
    _ ≤ p ^ 7 * Tnum := Nat.mul_le_mul_right _ hpow
    _ = (0 + 1) ^ 50 * p ^ (7 * 1) * Tnum := by ring

/-- For `p ∈ fixedPrimes1` (`23 ≤ p ≤ 113`), any `e ≠ 1` gives `r p e ≤ T`. -/
private lemma r_le_T_fixed1 {p : ℕ} (hp : p ∈ fixedPrimes1) {e : ℕ} (hne : e ≠ 1) :
    r p e ≤ T := by
  have hall : ∀ q ∈ fixedPrimes1, 23 ≤ q ∧ q ≤ 113 ∧ q.Prime ∧ q ∈ allPrimes := by decide
  obtain ⟨h23, h113, hprime, hmem⟩ := hall p hp
  have heOpt : eOpt p = 1 := by
    unfold eOpt
    split <;> first | omega | (simp [hmem]; omega)
  by_cases h0 : e = 0
  · rw [h0, r_le_T_iff hprime.pos, heOpt]
    have hpow : p ^ 7 ≤ 113 ^ 7 := Nat.pow_le_pow_left h113 7
    calc
      (0 + 1) ^ 50 * p ^ (7 * 1) * Tden = p ^ 7 * Tden := by ring
      _ ≤ 113 ^ 7 * Tden := Nat.mul_le_mul_right _ hpow
      _ ≤ 2 ^ 50 * Tnum := bound_113_T
      _ = (1 + 1) ^ 50 * p ^ (7 * 0) * Tnum := by ring
  · have h2 : 2 ≤ e := by omega
    have hstep1 : w p 2 ≤ w p 1 := by
      rw [w_le_iff hprime.pos]
      have hpow : 19 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left (by omega) 7
      have h19 : 3 ^ 50 ≤ 2 ^ 50 * p ^ 7 := bound_19.trans (Nat.mul_le_mul_left _ hpow)
      calc
        (2 + 1) ^ 50 * p ^ (7 * 1) = 3 ^ 50 * p ^ 7 := by ring
        _ ≤ (2 ^ 50 * p ^ 7) * p ^ 7 := Nat.mul_le_mul_right _ h19
        _ = (1 + 1) ^ 50 * p ^ (7 * 2) := by ring
    have hstep2 : w p 3 ≤ w p 2 := by
      have hanti := w_step_anti hprime.pos (k := 1) (e := 2) (by omega)
      have hle1 : w p 2 / w p 1 ≤ 1 := (div_le_one (w_pos hprime.pos 1)).mpr hstep1
      exact (div_le_one (w_pos hprime.pos 2)).mp (hanti.trans hle1)
    have hle2 : w p e ≤ w p 2 := w_anti_right hprime.pos hstep2 h2
    have hr2 : r p e ≤ r p 2 := div_le_div_of_nonneg_right hle2 (w_pos hprime.pos _).le
    refine hr2.trans ?_
    rw [r_le_T_iff hprime.pos, heOpt]
    have hpow : 23 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left h23 7
    have h23' : 3 ^ 50 * Tden ≤ 2 ^ 50 * p ^ 7 * Tnum :=
      bound_23_T.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow))
    calc
      (2 + 1) ^ 50 * p ^ (7 * 1) * Tden = (3 ^ 50 * Tden) * p ^ 7 := by ring
      _ ≤ (2 ^ 50 * p ^ 7 * Tnum) * p ^ 7 := Nat.mul_le_mul_right _ h23'
      _ = (1 + 1) ^ 50 * p ^ (7 * 2) * Tnum := by ring

/-- For `p ∈ fixedPrimes2 = [11, 13]`, any `e ≠ 2` gives `r p e ≤ T`. -/
private lemma r_le_T_fixed2 {p : ℕ} (hp : p ∈ fixedPrimes2) {e : ℕ} (hne : e ≠ 2) :
    r p e ≤ T := by
  have hp2 : p = 11 ∨ p = 13 := by simpa [fixedPrimes2] using hp
  have hprime : p.Prime := by rcases hp2 with rfl | rfl <;> decide
  have heOpt : eOpt p = 2 := by rcases hp2 with rfl | rfl <;> decide
  by_cases hle1 : e ≤ 1
  · have hstepL : w p 1 ≤ w p 2 := by
      rcases hp2 with rfl | rfl <;> (rw [w_le_iff (by omega)]; decide)
    have hstep0 : w p 0 ≤ w p 1 := by
      have hanti := w_step_anti hprime.pos (k := 0) (e := 1) (by omega)
      have hge1 : 1 ≤ w p 2 / w p 1 := (one_le_div (w_pos hprime.pos 1)).mpr hstepL
      exact (one_le_div (w_pos hprime.pos 0)).mp (hge1.trans hanti)
    have hle : w p e ≤ w p 1 := w_mono_left hprime.pos hstep0 hle1
    have hr1 : r p e ≤ r p 1 := div_le_div_of_nonneg_right hle (w_pos hprime.pos _).le
    refine hr1.trans ?_
    rw [r_le_T_iff hprime.pos, heOpt]
    rcases hp2 with rfl | rfl <;> decide
  · have hge3 : 3 ≤ e := by omega
    have hstepR : w p 3 ≤ w p 2 := by
      rcases hp2 with rfl | rfl <;> (rw [w_le_iff (by omega)]; decide)
    have hstep3 : w p 4 ≤ w p 3 := by
      have hanti := w_step_anti hprime.pos (k := 2) (e := 3) (by omega)
      have hle1 : w p 3 / w p 2 ≤ 1 := (div_le_one (w_pos hprime.pos 2)).mpr hstepR
      exact (div_le_one (w_pos hprime.pos 3)).mp (hanti.trans hle1)
    have hle : w p e ≤ w p 3 := w_anti_right hprime.pos hstep3 hge3
    have hr3 : r p e ≤ r p 3 := div_le_div_of_nonneg_right hle (w_pos hprime.pos _).le
    refine hr3.trans ?_
    rw [r_le_T_iff hprime.pos, heOpt]
    rcases hp2 with rfl | rfl <;> decide

/-- For any active prime spec `(p, e0, emin, emax, opts)` in `activeSpecs`, if `r p e > T`,
then `(e, p^e, c)` appears in `opts` for some `c` with `r p e ≤ (20 / 21) ^ c`. -/
private lemma active_spec_mem {entry : ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)}
    (hentry : entry ∈ activeSpecs) {e : ℕ} (hgt : T < r entry.1 e) :
    ∃ c : ℕ, (e, entry.1 ^ e, c) ∈ entry.2.2.2.2 ∧ r entry.1 e ≤ (20 / 21 : ℚ) ^ c := by
  have hprime : entry.1.Prime := allPrimes_prime entry.1
    (List.mem_append_left _ (List.mem_map.mpr ⟨entry, hentry, rfl⟩))
  have hv := List.all_eq_true.mp activeSpecs_valid entry hentry
  rcases entry with ⟨p, e0, emin, emax, opts⟩
  simp only at hprime hgt ⊢
  simp only [specValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨he0, hmin_le⟩, hle_max⟩, hL⟩, hR⟩, hmin_excl⟩, hmax_excl⟩, hrange⟩, hopts⟩
  have hge_min : emin ≤ e := by
    by_contra hlt
    have hle_pred : e ≤ emin - 1 := by omega
    have hmin_pos : 1 ≤ emin := by omega
    have he0_pos : 1 ≤ e0 := by omega
    have hstepL : w p (e0 - 1) ≤ w p e0 := by
      rcases hL with h0 | hle
      · omega
      · rw [w_le_iff hprime.pos]
        have hmul : 7 * e0 = 7 * (e0 - 1) + 7 := by omega
        rw [hmul, pow_add, Nat.sub_add_cancel he0_pos]
        calc
          e0 ^ 50 * (p ^ (7 * (e0 - 1)) * p ^ 7)
              = (e0 ^ 50 * p ^ 7) * p ^ (7 * (e0 - 1)) := by ring
          _ ≤ (e0 + 1) ^ 50 * p ^ (7 * (e0 - 1)) := Nat.mul_le_mul_right _ hle
    have hw_le : w p e ≤ w p (emin - 1) := by
      by_cases heq : e = emin - 1
      · rw [heq]
      · have hmin2 : 2 ≤ emin := by omega
        have hstep_pred : w p (emin - 2) ≤ w p (emin - 2 + 1) := by
          have hanti := w_step_anti hprime.pos (k := emin - 2) (e := e0 - 1) (by omega)
          have h1 : 1 ≤ w p (e0 - 1 + 1) / w p (e0 - 1) := by
            rw [Nat.sub_add_cancel he0_pos]
            exact (one_le_div (w_pos hprime.pos _)).mpr hstepL
          exact (one_le_div (w_pos hprime.pos _)).mp (h1.trans hanti)
        have hres := w_mono_left hprime.pos hstep_pred (e := e) (by omega)
        rwa [show emin - 2 + 1 = emin - 1 by omega] at hres
    have hr_le : r p e ≤ r p (emin - 1) := div_le_div_of_nonneg_right hw_le (w_pos hprime.pos _).le
    have hT_le : r p (emin - 1) ≤ T := by
      rw [r_le_T_iff hprime.pos, ← he0]
      rcases hmin_excl with h0 | hle
      · omega
      · rwa [Nat.sub_add_cancel hmin_pos]
    exact not_lt_of_ge (hr_le.trans hT_le) hgt
  have hle_max' : e ≤ emax := by
    by_contra hlt
    have hge_succ : emax + 1 ≤ e := by omega
    have hstepR : w p (e0 + 1) ≤ w p e0 := by
      rw [w_le_iff hprime.pos]
      have hmul : 7 * (e0 + 1) = 7 * e0 + 7 := by ring
      rw [hmul, pow_add]
      calc
        (e0 + 1 + 1) ^ 50 * p ^ (7 * e0) = (e0 + 2) ^ 50 * p ^ (7 * e0) := by ring
        _ ≤ ((e0 + 1) ^ 50 * p ^ 7) * p ^ (7 * e0) := Nat.mul_le_mul_right _ hR
        _ = (e0 + 1) ^ 50 * (p ^ (7 * e0) * p ^ 7) := by ring
    have hstep_succ : w p (emax + 1 + 1) ≤ w p (emax + 1) := by
      have hanti := w_step_anti hprime.pos (k := e0) (e := emax + 1) (by omega)
      have h1 : w p (e0 + 1) / w p e0 ≤ 1 := (div_le_one (w_pos hprime.pos _)).mpr hstepR
      exact (div_le_one (w_pos hprime.pos _)).mp (hanti.trans h1)
    have hw_le : w p e ≤ w p (emax + 1) := w_anti_right hprime.pos hstep_succ hge_succ
    have hr_le : r p e ≤ r p (emax + 1) := div_le_div_of_nonneg_right hw_le (w_pos hprime.pos _).le
    have hT_le : r p (emax + 1) ≤ T := by
      rw [r_le_T_iff hprime.pos, ← he0]
      simpa [Nat.add_assoc] using hmax_excl
    exact not_lt_of_ge (hr_le.trans hT_le) hgt
  have hmem_range : e ∈ List.range' emin (emax - emin + 1) := by
    rw [List.mem_range']
    exact ⟨e - emin, by omega, by omega⟩
  have hany := List.all_eq_true.mp hrange e hmem_range
  obtain ⟨⟨e', pe, c⟩, hmem_opt, he'_eq⟩ := List.any_eq_true.mp hany
  simp only [decide_eq_true_eq] at he'_eq
  subst he'_eq
  have hopt_ok := List.all_eq_true.mp hopts (e', pe, c) hmem_opt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hopt_ok
  rcases hopt_ok with ⟨hpe, hcost⟩
  refine ⟨c, hpe ▸ hmem_opt, ?_⟩
  rw [r_le_alpha_pow_iff hprime.pos, ← he0]
  exact hcost

/-! ## Part 5: Verified branch-and-bound DFS over the 15 active primes -/

private def checkDFS :
    List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) → ℕ → ℕ → ℕ → Bool
  | [], _, curN, curD => decide (H_act ≤ curN) || decide (curD < DH_act)
  | (_, _, _, _, opts) :: rest, budget, curN, curD =>
    opts.all fun (e, pe, c) =>
      if c < budget then checkDFS rest (budget - c) (curN * pe) (curD * (e + 1)) else true

private lemma checkDFS_ok : checkDFS activeSpecs 29 1 1 = true := by decide

private lemma checkDFS_sound
    (specs : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)))
    (f cfn : ℕ → ℕ) (budget curN curD : ℕ)
    (hcheck : checkDFS specs budget curN curD = true)
    (hmem : ∀ entry ∈ specs, (f entry.1, entry.1 ^ f entry.1, cfn entry.1) ∈ entry.2.2.2.2)
    (hbudget : (specs.map fun entry => cfn entry.1).sum < budget) :
    H_act ≤ curN * (specs.map fun entry => entry.1 ^ f entry.1).prod ∨
    curD * (specs.map fun entry => f entry.1 + 1).prod < DH_act := by
  induction specs generalizing budget curN curD with
  | nil =>
    simp only [checkDFS, Bool.or_eq_true, decide_eq_true_eq] at hcheck
    simpa using hcheck
  | cons entry rest ih =>
    rcases entry with ⟨p, e0, emin, emax, opts⟩
    simp only [checkDFS] at hcheck
    have hmem_head : (f p, p ^ f p, cfn p) ∈ opts := hmem _ List.mem_cons_self
    have hstep := List.all_eq_true.mp hcheck (f p, p ^ f p, cfn p) hmem_head
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hbudget ⊢
    have hcp : cfn p < budget := by omega
    rw [if_pos hcp] at hstep
    have hrest_mem : ∀ e ∈ rest, (f e.1, e.1 ^ f e.1, cfn e.1) ∈ e.2.2.2.2 :=
      fun e he => hmem e (List.mem_cons_of_mem _ he)
    have hrest_budget : (rest.map fun e => cfn e.1).sum < budget - cfn p := by omega
    have hres := ih (budget - cfn p) (curN * p ^ f p) (curD * (f p + 1)) hstep hrest_mem hrest_budget
    simpa [mul_assoc] using hres

/-! ## Part 6: Proof that `H` is highly composite -/

private theorem H_isHighlyComposite : IsHighlyComposite H := by
  refine ⟨H_pos, fun m hm_pos hm_lt => ?_⟩
  by_contra hnot
  have hd_le : H.divisors.card ≤ m.divisors.card := Nat.le_of_not_lt hnot
  -- Form S = allPrimesSet ∪ m.primeFactors as a free variable so whnf never unfolds it
  obtain ⟨S, hS_def⟩ : ∃ S : Finset ℕ, S = allPrimesSet ∪ m.primeFactors := ⟨_, rfl⟩
  have hSp : ∀ p ∈ S, p.Prime := by
    intro p hp
    rw [hS_def] at hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact allPrimesSet_prime p h1
    · exact Nat.prime_of_mem_primeFactors h2
  have hH_sub : H.primeFactors ⊆ S := by
    rw [hS_def]
    exact (primeFactors_prod_prime_pow_subset allPrimesSet_prime eH).trans Finset.subset_union_left
  have hm_sub : m.primeFactors ⊆ S := by
    rw [hS_def]
    exact Finset.subset_union_right
  -- Strictly larger weight for m than for H
  have hwm_gt : ((H.divisors.card : ℚ) ^ 50) / ((H : ℚ) ^ 7) <
      ((m.divisors.card : ℚ) ^ 50) / ((m : ℚ) ^ 7) := by
    have hm_pos_q : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
    have hH_pos_q : (0 : ℚ) < (H : ℚ) := by exact_mod_cast H_pos
    have hm_lt_q : (m : ℚ) < (H : ℚ) := by exact_mod_cast hm_lt
    have hd_le_q : (H.divisors.card : ℚ) ≤ (m.divisors.card : ℚ) := by exact_mod_cast hd_le
    have hd_pos_q : (0 : ℚ) < (H.divisors.card : ℚ) := by
      have : 0 < H.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr H_pos.ne'⟩
      exact_mod_cast this
    have hnum : (H.divisors.card : ℚ) ^ 50 ≤ (m.divisors.card : ℚ) ^ 50 :=
      pow_le_pow_left₀ hd_pos_q.le hd_le_q 50
    have hden : (m : ℚ) ^ 7 < (H : ℚ) ^ 7 := pow_lt_pow_left₀ hm_lt_q hm_pos_q.le (by norm_num)
    calc
      (H.divisors.card : ℚ) ^ 50 / (H : ℚ) ^ 7
          < (H.divisors.card : ℚ) ^ 50 / (m : ℚ) ^ 7 :=
            div_lt_div_of_pos_left (pow_pos hd_pos_q 50) (pow_pos hm_pos_q 7) hden
      _ ≤ (m.divisors.card : ℚ) ^ 50 / (m : ℚ) ^ 7 :=
            div_le_div_of_nonneg_right hnum (pow_pos hm_pos_q 7).le
  rw [weight_prod_eq H_pos S hH_sub hSp, weight_prod_eq hm_pos S hm_sub hSp] at hwm_gt
  -- Divide both sides by ∏ p ∈ S, w p (eOpt p) > 0
  have hopt_pos : 0 < ∏ p ∈ S, w p (eOpt p) :=
    Finset.prod_pos fun p hp => w_pos (hSp p hp).pos _
  have hr_gt : (∏ p ∈ S, r p (H.factorization p)) < ∏ p ∈ S, r p (m.factorization p) := by
    have hdiv : ∀ f : ℕ → ℕ, (∏ p ∈ S, w p (f p)) / (∏ p ∈ S, w p (eOpt p)) =
        ∏ p ∈ S, r p (f p) := fun f => by
      rw [← Finset.prod_div_distrib]; rfl
    rw [← hdiv H.factorization, ← hdiv m.factorization]
    exact div_lt_div_of_pos_right hwm_gt hopt_pos
  -- Show LHS = T
  have hLHS : (∏ p ∈ S, r p (H.factorization p)) = T := by
    have hall_sub_S : allPrimesSet ⊆ S := by rw [hS_def]; exact Finset.subset_union_left
    have h1 : (∏ p ∈ allPrimesSet, r p (H.factorization p)) = ∏ p ∈ S, r p (H.factorization p) := by
      refine Finset.prod_subset hall_sub_S fun p hp hnot => ?_
      rw [H_factorization]
      have hnot' : p ∉ allPrimes := fun h => hnot (List.mem_toFinset.mpr h)
      have heH0 : eH p = 0 := by
        unfold eH
        split <;> simp_all [allPrimes, activePrimes, activeSpecs, fixedPrimes, fixedPrimes2, fixedPrimes1]
      have heOpt0 : eOpt p = 0 := by
        unfold eOpt
        split <;> simp_all [allPrimes, activePrimes, activeSpecs, fixedPrimes, fixedPrimes2, fixedPrimes1]
      rw [heH0, ← heOpt0, r_self (hSp p hp).pos]
    rw [← h1]
    have h2 : (∏ p ∈ allPrimesSet, r p (H.factorization p)) =
        ∏ p ∈ allPrimesSet, r p (eH p) :=
      Finset.prod_congr rfl fun p _ => by rw [H_factorization]
    rw [h2, prod_r_eH_eq_T]
  rw [hLHS] at hr_gt
  -- Every individual factor in S satisfies T < r p (m.factorization p)
  have hsingle : ∀ p ∈ S, T < r p (m.factorization p) := fun p hp =>
    lt_of_lt_of_le hr_gt (prod_le_single (fun q hq => (r_pos (hSp q hq).pos _).le)
      (fun q hq => r_le_one (hSp q hq) _) hp)
  -- Step 1: No prime p ≥ 173 divides m, so m.primeFactors ⊆ allPrimesSet
  have hm_sub_all : m.primeFactors ⊆ allPrimesSet := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_cases h173 : 173 ≤ p
    · have hpos_exp : 1 ≤ m.factorization p := by
        have hne : m.factorization p ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]
          exact hp
        omega
      have hle := r_le_T_of_ge_173 hprime h173 hpos_exp
      exact absurd (hsingle p (by rw [hS_def]; exact Finset.mem_union_right _ hp)) (not_lt_of_ge hle)
    · exact List.mem_toFinset.mpr (prime_lt_173_mem_allPrimes p (by omega) hprime)
  have hS_eq : S = allPrimesSet := by rw [hS_def]; exact Finset.union_eq_left.mpr hm_sub_all
  rw [hS_eq] at hr_gt hsingle
  -- Step 2: Every prime in fixedPrimesSet has m.factorization p = eH p = eOpt p
  have hfixed_eq : ∀ p ∈ fixedPrimesSet, m.factorization p = eH p := by
    intro p hp
    have hp_mem : p ∈ fixedPrimes := List.mem_toFinset.mp hp
    have hp_all : p ∈ allPrimesSet := by
      rw [allPrimesSet_eq_union]; exact Finset.mem_union_right _ hp
    have hgt := hsingle p hp_all
    rcases List.mem_append.mp hp_mem with h2 | h1
    · have heq2 : m.factorization p = 2 := by
        by_contra hne
        exact not_lt_of_ge (r_le_T_fixed2 h2 hne) hgt
      have heH2 : eH p = 2 := by
        have : p = 11 ∨ p = 13 := by simpa [fixedPrimes2] using h2
        rcases this with rfl | rfl <;> decide
      omega
    · have heq1 : m.factorization p = 1 := by
        by_contra hne
        exact not_lt_of_ge (r_le_T_fixed1 h1 hne) hgt
      have heH1 : eH p = 1 := by
        have hall : ∀ q ∈ fixedPrimes1, eH q = 1 := by decide
        exact hall p h1
      omega
  have hfixed_opt : ∀ p ∈ fixedPrimesSet, eH p = eOpt p := by
    intro p hp
    have hall : ∀ q ∈ fixedPrimes, eH q = eOpt q := by decide
    exact hall p (List.mem_toFinset.mp hp)
  -- Reduce product over allPrimesSet to product over activePrimesSet
  have hprod_act_gt : T < ∏ p ∈ activePrimesSet, r p (m.factorization p) := by
    have hsplit : (∏ p ∈ allPrimesSet, r p (m.factorization p)) =
        (∏ p ∈ activePrimesSet, r p (m.factorization p)) *
        (∏ p ∈ fixedPrimesSet, r p (m.factorization p)) := by
      rw [allPrimesSet_eq_union, Finset.prod_union active_disjoint_fixed]
    have hfix_one : (∏ p ∈ fixedPrimesSet, r p (m.factorization p)) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      rw [hfixed_eq p hp, hfixed_opt p hp]
      have hp_all : p ∈ allPrimesSet := by
        rw [allPrimesSet_eq_union]; exact Finset.mem_union_right _ hp
      exact r_self (allPrimesSet_prime p hp_all).pos
    rw [hsplit, hfix_one, mul_one] at hr_gt
    exact hr_gt
  -- Step 3: For each active prime, extract its discrete cost cfn p
  have hex_cost : ∀ p ∈ activePrimesSet, ∃ c : ℕ,
      (∀ entry ∈ activeSpecs, entry.1 = p → (m.factorization p, p ^ m.factorization p, c) ∈ entry.2.2.2.2) ∧
      r p (m.factorization p) ≤ (20 / 21 : ℚ) ^ c := by
    intro p hp
    have hp_list : p ∈ activePrimes := List.mem_toFinset.mp hp
    obtain ⟨entry, hentry, hp_eq⟩ := List.mem_map.mp hp_list
    have hp_all : p ∈ allPrimesSet := by
      rw [allPrimesSet_eq_union]; exact Finset.mem_union_left _ hp
    have hgt_e : T < r entry.1 (m.factorization p) := by rw [hp_eq]; exact hsingle p hp_all
    obtain ⟨c, hmem_opt, hle_c⟩ := active_spec_mem hentry hgt_e
    refine ⟨c, ?_, by rwa [hp_eq] at hle_c⟩
    intro entry' hentry' hp_eq'
    have hentry_eq : entry' = entry := by
      have hnodup : (activeSpecs.map (·.1)).Nodup := activePrimes_nodup
      -- Unique first coordinate in activeSpecs
      have huniq : ∀ l : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)),
          (l.map (·.1)).Nodup → ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := by
        intro l
        induction l with
        | nil => intro _ a ha; simp at ha
        | cons x xs ih =>
          intro hnd a ha b hb hab
          rw [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exfalso; exact hnd.1 (List.mem_map.mpr ⟨b, hb', hab.symm⟩)
          · exfalso; exact hnd.1 (List.mem_map.mpr ⟨a, ha', hab⟩)
          · exact ih hnd.2 a ha' b hb' hab
      exact huniq activeSpecs hnodup entry' hentry' entry hentry (hp_eq'.trans hp_eq.symm)
    subst hentry_eq
    simpa [hp_eq] using hmem_opt
  choose cfn hcfn_mem hcfn_le using fun p (hp : p ∈ activePrimesSet) => hex_cost p hp
  let cfn0 : ℕ → ℕ := fun p => if hp : p ∈ activePrimesSet then cfn p hp else 0
  -- Product of r p ≤ (20/21)^(sum of costs)
  have hprod_le_alpha : (∏ p ∈ activePrimesSet, r p (m.factorization p)) ≤
      (20 / 21 : ℚ) ^ (∑ p ∈ activePrimesSet, cfn0 p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hp_all : p ∈ allPrimesSet := by
        rw [allPrimesSet_eq_union]; exact Finset.mem_union_left _ hp
      exact (r_pos (allPrimesSet_prime p hp_all).pos _).le
    · simp only [cfn0, dif_pos hp]
      exact hcfn_le p hp
  have hpow_gt : (20 / 21 : ℚ) ^ 29 < (20 / 21 : ℚ) ^ (∑ p ∈ activePrimesSet, cfn0 p) :=
    lt_of_le_of_lt pow_alpha_29_le_T (lt_of_lt_of_le hprod_act_gt hprod_le_alpha)
  have hsum_lt : (∑ p ∈ activePrimesSet, cfn0 p) < 29 := by
    by_contra hge
    have hle : 29 ≤ ∑ p ∈ activePrimesSet, cfn0 p := Nat.le_of_not_lt hge
    have hpow_le : (20 / 21 : ℚ) ^ (∑ p ∈ activePrimesSet, cfn0 p) ≤ (20 / 21 : ℚ) ^ 29 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    exact not_lt_of_ge hpow_le hpow_gt
  -- Connect Finset sum/prod on activePrimesSet to List map sum/prod on activeSpecs
  have hlist_sum : (activeSpecs.map fun entry => cfn0 entry.1).sum =
      ∑ p ∈ activePrimesSet, cfn0 p := by
    rw [activePrimesSet, List.sum_toFinset _ activePrimes_nodup, activePrimes, List.map_map]
    rfl
  have hlist_prodN : (activeSpecs.map fun entry => entry.1 ^ m.factorization entry.1).prod =
      ∏ p ∈ activePrimesSet, p ^ m.factorization p := by
    rw [activePrimesSet, List.prod_toFinset _ activePrimes_nodup, activePrimes, List.map_map]
    rfl
  have hlist_prodD : (activeSpecs.map fun entry => m.factorization entry.1 + 1).prod =
      ∏ p ∈ activePrimesSet, (m.factorization p + 1) := by
    rw [activePrimesSet, List.prod_toFinset _ activePrimes_nodup, activePrimes, List.map_map]
    rfl
  -- Apply DFS soundness!
  have hmem_all : ∀ entry ∈ activeSpecs,
      (m.factorization entry.1, entry.1 ^ m.factorization entry.1, cfn0 entry.1) ∈ entry.2.2.2.2 := by
    intro entry hentry
    have hp : entry.1 ∈ activePrimesSet :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨entry, hentry, rfl⟩)
    simp only [cfn0, dif_pos hp]
    exact hcfn_mem entry.1 hp entry hentry rfl
  have hdfs := checkDFS_sound activeSpecs m.factorization cfn0 29 1 1 checkDFS_ok
    hmem_all (by rw [hlist_sum]; exact hsum_lt)
  rw [one_mul, one_mul, hlist_prodN, hlist_prodD] at hdfs
  -- Step 4: Multiply by the identical fixed part to contradict m < H or d(H) ≤ d(m)
  rcases hdfs with hN_ge | hD_lt
  · have hm_eq : m = (∏ p ∈ activePrimesSet, p ^ m.factorization p) *
        ∏ p ∈ fixedPrimesSet, p ^ eH p := by
      have hfix : (∏ p ∈ fixedPrimesSet, p ^ m.factorization p) =
          ∏ p ∈ fixedPrimesSet, p ^ eH p :=
        Finset.prod_congr rfl fun p hp => by rw [hfixed_eq p hp]
      rw [← hfix, ← Finset.prod_union active_disjoint_fixed, ← allPrimesSet_eq_union,
          prod_prime_pow_factorization hm_pos allPrimesSet hm_sub_all]
    have hM_ge : H ≤ m := by
      rw [H_eq_mul_fixed, hm_eq]
      exact Nat.mul_le_mul_right _ hN_ge
    exact not_lt_of_ge hM_ge hm_lt
  · have hdm_eq : m.divisors.card = (∏ p ∈ activePrimesSet, (m.factorization p + 1)) *
        ∏ p ∈ fixedPrimesSet, (eH p + 1) := by
      have hfix : (∏ p ∈ fixedPrimesSet, (m.factorization p + 1)) =
          ∏ p ∈ fixedPrimesSet, (eH p + 1) :=
        Finset.prod_congr rfl fun p hp => by rw [hfixed_eq p hp]
      rw [← hfix, ← Finset.prod_union active_disjoint_fixed, ← allPrimesSet_eq_union,
          ← card_divisors_eq_prod hm_pos allPrimesSet hm_sub_all allPrimesSet_prime]
    have hDfix_pos : 0 < ∏ p ∈ fixedPrimesSet, (eH p + 1) :=
      Finset.prod_pos fun _ _ => Nat.succ_pos _
    have hd_lt : m.divisors.card < H.divisors.card := by
      rw [hdm_eq, card_divisors_H_eq_mul_fixed]
      exact Nat.mul_lt_mul_of_pos_right hD_lt hDfix_pos
    exact not_lt_of_ge hd_le hd_lt

/-! ## Part 7: Proof that `H / p` is not highly composite for every prime `p ∣ H` -/

private lemma H_div_prime_eq {p : ℕ} (hp : p ∈ allPrimesSet) (hpos : 1 ≤ eH p) :
    H / p = ∏ q ∈ allPrimesSet, q ^ (Function.update eH p (eH p - 1) q) := by
  have hmul : (∏ q ∈ allPrimesSet, q ^ (Function.update eH p (eH p - 1) q)) * p = H := by
    unfold H
    rw [← Finset.mul_prod_erase allPrimesSet _ hp, ← Finset.mul_prod_erase allPrimesSet _ hp]
    have hrest : (∏ q ∈ allPrimesSet.erase p, q ^ Function.update eH p (eH p - 1) q) =
        ∏ q ∈ allPrimesSet.erase p, q ^ eH q :=
      Finset.prod_congr rfl fun q hq => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [hrest, Function.update_self]
    have hpow : p ^ (eH p - 1) * p = p ^ eH p := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    calc
      p ^ (eH p - 1) * (∏ q ∈ allPrimesSet.erase p, q ^ eH q) * p
          = (p ^ (eH p - 1) * p) * ∏ q ∈ allPrimesSet.erase p, q ^ eH q := by ring
      _ = p ^ eH p * ∏ q ∈ allPrimesSet.erase p, q ^ eH q := by rw [hpow]
  rw [← hmul, Nat.mul_div_cancel _ (allPrimesSet_prime p hp).pos]

/-- Equal-exponent swap: if `p < q` are both in `allPrimesSet` with `1 ≤ eH p = eH q`,
then `H / q < H / p` and `(H / q).divisors.card = (H / p).divisors.card`, so `H / p` is
not highly composite. -/
private lemma not_hc_of_lt_same_exp {p q : ℕ}
    (hp : p ∈ allPrimesSet) (hq : q ∈ allPrimesSet)
    (hlt : p < q) (heq : eH p = eH q) (hpos : 1 ≤ eH p) :
    ¬ IsHighlyComposite (H / p) := by
  intro hhc
  have hpos_q : 1 ≤ eH q := heq ▸ hpos
  have hp_eq := H_div_prime_eq hp hpos
  have hq_eq := H_div_prime_eq hq hpos_q
  have hHq_pos : 0 < H / q := by
    rw [hq_eq]; exact prod_prime_pow_pos allPrimesSet_prime _
  have hHq_lt : H / q < H / p := by
    have hdp : p ∣ H := by
      rw [← Nat.mul_div_cancel' (show p ∣ H from by
        have h1 : p ^ eH p ∣ H := Finset.dvd_prod_of_mem (fun x => x ^ eH x) hp
        exact dvd_trans (dvd_pow_self p (by omega)) h1)]
      exact dvd_mul_right p _
    have hdq : q ∣ H := by
      have h1 : q ^ eH q ∣ H := Finset.dvd_prod_of_mem (fun x => x ^ eH x) hq
      exact dvd_trans (dvd_pow_self q (by omega)) h1
    have hmul : q * (H / q) = p * (H / p) := by
      rw [Nat.mul_div_cancel' hdq, Nat.mul_div_cancel' hdp]
    nlinarith
  have hd_eq : (H / q).divisors.card = (H / p).divisors.card := by
    rw [hp_eq, hq_eq, card_divisors_prod_prime_pow allPrimesSet_prime,
        card_divisors_prod_prime_pow allPrimesSet_prime]
    have hne : p ≠ q := hlt.ne
    -- Factor out both p and q from the product
    have hq_mem : q ∈ allPrimesSet.erase p := Finset.mem_erase.mpr ⟨hne.symm, hq⟩
    have hsplit : ∀ f : ℕ → ℕ, (∏ x ∈ allPrimesSet, (f x + 1)) =
        (f p + 1) * ((f q + 1) * ∏ x ∈ (allPrimesSet.erase p).erase q, (f x + 1)) := fun f => by
      rw [← Finset.mul_prod_erase allPrimesSet _ hp,
          ← Finset.mul_prod_erase (allPrimesSet.erase p) _ hq_mem]
    rw [hsplit, hsplit]
    have hrest : (∏ x ∈ (allPrimesSet.erase p).erase q, (Function.update eH q (eH q - 1) x + 1)) =
        ∏ x ∈ (allPrimesSet.erase p).erase q, (Function.update eH p (eH p - 1) x + 1) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxq : x ≠ q := Finset.ne_of_mem_erase hx
      have hxp : x ≠ p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      rw [Function.update_of_ne hxq, Function.update_of_ne hxp]
    rw [hrest, Function.update_self, Function.update_self,
        Function.update_of_ne hne, Function.update_of_ne hne.symm, heq]
    ring
  have hstrict := hhc.2 (H / q) hHq_pos hHq_lt
  omega

/-- Local modification witness on a subset `A ⊆ allPrimesSet`: if `f` agrees with
`g = Function.update eH p (eH p - 1)` outside `A`, with strictly smaller product on `A` and
greater-or-equal divisor count on `A`, then `¬ IsHighlyComposite (H / p)`. -/
private lemma not_hc_of_local_witness {p : ℕ} (hp : p ∈ allPrimesSet) (hpos : 1 ≤ eH p)
    (A : Finset ℕ) (hA : A ⊆ allPrimesSet) (f : ℕ → ℕ)
    (hagree : ∀ q ∈ allPrimesSet, q ∉ A → f q = Function.update eH p (eH p - 1) q)
    (hN : (∏ q ∈ A, q ^ f q) < ∏ q ∈ A, q ^ (Function.update eH p (eH p - 1) q))
    (hD : (∏ q ∈ A, (Function.update eH p (eH p - 1) q + 1)) ≤ ∏ q ∈ A, (f q + 1)) :
    ¬ IsHighlyComposite (H / p) := by
  intro hhc
  let g := Function.update eH p (eH p - 1)
  let m := ∏ q ∈ allPrimesSet, q ^ f q
  have hm_pos : 0 < m := prod_prime_pow_pos allPrimesSet_prime f
  have hpart : allPrimesSet = A ∪ (allPrimesSet \ A) := (Finset.union_sdiff_of_subset hA).symm
  have hdisj : Disjoint A (allPrimesSet \ A) := Finset.disjoint_sdiff
  have hm_lt : m < H / p := by
    rw [H_div_prime_eq hp hpos]
    show (∏ q ∈ allPrimesSet, q ^ f q) < ∏ q ∈ allPrimesSet, q ^ g q
    rw [hpart, Finset.prod_union hdisj, Finset.prod_union hdisj]
    have hrest : (∏ q ∈ allPrimesSet \ A, q ^ f q) = ∏ q ∈ allPrimesSet \ A, q ^ g q :=
      Finset.prod_congr rfl fun q hq => by
        rw [hagree q (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq).2]
    have hrest_pos : 0 < ∏ q ∈ allPrimesSet \ A, q ^ g q :=
      Finset.prod_pos fun q hq => pow_pos (allPrimesSet_prime q (Finset.mem_sdiff.mp hq).1).pos _
    rw [hrest]
    exact Nat.mul_lt_mul_of_pos_right hN hrest_pos
  have hd_le : (H / p).divisors.card ≤ m.divisors.card := by
    rw [H_div_prime_eq hp hpos, card_divisors_prod_prime_pow allPrimesSet_prime]
    show (∏ q ∈ allPrimesSet, (g q + 1)) ≤ (∏ q ∈ allPrimesSet, q ^ f q).divisors.card
    rw [card_divisors_prod_prime_pow allPrimesSet_prime, hpart,
        Finset.prod_union hdisj, Finset.prod_union hdisj]
    have hrest : (∏ q ∈ allPrimesSet \ A, (g q + 1)) = ∏ q ∈ allPrimesSet \ A, (f q + 1) :=
      Finset.prod_congr rfl fun q hq => by
        rw [hagree q (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq).2]
    rw [hrest]
    exact Nat.mul_le_mul_right _ hD
  have hstrict := hhc.2 m hm_pos hm_lt
  omega

private lemma not_hc_H_div_2 : ¬ IsHighlyComposite (H / 2) := by
  let f : ℕ → ℕ := fun q => match q with
    | 2 => 10 | 3 => 5 | 5 => 3 | 7 => 3 | _ => eH q
  refine not_hc_of_local_witness (by decide) (by decide) {2, 3, 5, 7} (by decide) f ?_ ?_ ?_
  · intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rcases hq with ⟨h2, h3, h5, h7⟩
    rw [Function.update_of_ne h2]
    unfold f
    split <;> simp_all
  · decide
  · decide

private lemma not_hc_H_div_3 : ¬ IsHighlyComposite (H / 3) := by
  let f : ℕ → ℕ := fun q => match q with
    | 2 => 9 | 3 => 6 | 5 => 3 | 7 => 3 | 17 => 1 | 19 => 1 | 139 => 1 | _ => eH q
  refine not_hc_of_local_witness (by decide) (by decide)
    {2, 3, 5, 7, 17, 19, 139} (by decide) f ?_ ?_ ?_
  · intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rcases hq with ⟨h2, h3, h5, h7, h17, h19, h139⟩
    rw [Function.update_of_ne h3]
    unfold f
    split <;> simp_all
  · decide
  · decide

private lemma not_hc_H_div_5 : ¬ IsHighlyComposite (H / 5) := by
  let f : ℕ → ℕ := fun q => match q with
    | 2 => 9 | 5 => 4 | 7 => 3 | 19 => 1 | _ => eH q
  refine not_hc_of_local_witness (by decide) (by decide) {2, 5, 7, 19} (by decide) f ?_ ?_ ?_
  · intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rcases hq with ⟨h2, h5, h7, h19⟩
    rw [Function.update_of_ne h5]
    unfold f
    split <;> simp_all
  · decide
  · decide

private lemma not_hc_H_div_19 : ¬ IsHighlyComposite (H / 19) := by
  let f : ℕ → ℕ := fun q => match q with
    | 7 => 3 | 19 => 2 | 137 => 0 | _ => eH q
  refine not_hc_of_local_witness (by decide) (by decide) {7, 19, 137} (by decide) f ?_ ?_ ?_
  · intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rcases hq with ⟨h7, h19, h137⟩
    rw [Function.update_of_ne h19]
    unfold f
    split <;> simp_all
  · decide
  · decide

private lemma not_hc_H_div_137 : ¬ IsHighlyComposite (H / 137) := by
  let f : ℕ → ℕ := fun q => match q with
    | 3 => 5 | 7 => 3 | 17 => 1 | 19 => 1 | 137 => 1 | _ => eH q
  refine not_hc_of_local_witness (by decide) (by decide) {3, 7, 17, 19, 137} (by decide) f ?_ ?_ ?_
  · intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rcases hq with ⟨h3, h7, h17, h19, h137⟩
    rw [Function.update_of_ne h137]
    unfold f
    split <;> simp_all
  · decide
  · decide

private theorem H_div_prime_not_hc (p : ℕ) (hp : p.Prime) (hdvd : p ∣ H) :
    ¬ IsHighlyComposite (H / p) := by
  have hp_mem : p ∈ H.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, H_pos.ne'⟩
  have hp_all : p ∈ allPrimesSet := primeFactors_prod_prime_pow_subset allPrimesSet_prime eH hp_mem
  have hp_pos : 1 ≤ eH p := by
    have hne : H.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hp_mem
    rw [H_factorization] at hne
    omega
  by_cases h2 : p = 2
  · subst h2; exact not_hc_H_div_2
  by_cases h3 : p = 3
  · subst h3; exact not_hc_H_div_3
  by_cases h5 : p = 5
  · subst h5; exact not_hc_H_div_5
  by_cases h19 : p = 19
  · subst h19; exact not_hc_H_div_19
  by_cases h137 : p = 137
  · subst h137; exact not_hc_H_div_137
  -- Remaining primes either have eH p = 2 (and p < 19) or eH p = 1 (and p < 137)
  have hrem : (p < 19 ∧ eH p = 2) ∨ (p < 137 ∧ eH p = 1) := by
    have hall : ∀ q ∈ allPrimes, 1 ≤ eH q →
        q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ 19 → q ≠ 137 →
        (q < 19 ∧ eH q = 2) ∨ (q < 137 ∧ eH q = 1) := by decide
    exact hall p (List.mem_toFinset.mp hp_all) hp_pos h2 h3 h5 h19 h137
  rcases hrem with ⟨hlt, he2⟩ | ⟨hlt, he1⟩
  · exact not_hc_of_lt_same_exp hp_all (by decide : (19 : ℕ) ∈ allPrimesSet) hlt
      (by rw [he2]; decide) hp_pos
  · exact not_hc_of_lt_same_exp hp_all (by decide : (137 : ℕ) ∈ allPrimesSet) hlt
      (by rw [he1]; decide) hp_pos

theorem main_proof :
    ∃ H : ℕ, 1 < H ∧ IsHighlyComposite H ∧
      ∀ p : ℕ, p.Prime → p ∣ H → ¬ IsHighlyComposite (H / p) :=
  ⟨H, one_lt_H, H_isHighlyComposite, H_div_prime_not_hc⟩

end OMA.P_oeis_a272606

theorem OMA.solution : type_of% @OMA.S_oeis_a272606.main :=
  OMA.P_oeis_a272606.main_proof
