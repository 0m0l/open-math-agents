import OMAReductions.R_Erdos1160_erdos_1160_R2_H3_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify

/-!
Proof of `Erdos1160.erdos_1160.R2.H3.R1.H3`:
for every `4 ≤ m < 300` and every odd composite `n ∈ (2 ^ (m - 1), 2 ^ m)`,
`upper n m ≤ lower m`.

Structure:
1. `4 ≤ m ≤ 10`: direct verification against the 7-entry table `[2, 5, 4, 15, 67, 16, 504]`.
2. `62 ≤ m < 300`:
   - `orders ≤ 2 ^ (2 * m)` via the multinomial inequality and `∑_{p ∈ P} 1/p ≤ 2`
     (splitting at `p ≤ 67` vs `p ≥ 71`, using `2 ^ 300 < 71 ^ 49`).
   - `Real.log (primeProd n) ≤ (Real.log n) ^ 3 / (6 * (Real.log 3) ^ 2)` via
     `prod_{p ≠ q} p ^ cross(p, q) ≤ ∏_{i=1}^{a_q} ((q^i - 1) / 2)` and the quadratic
     identity `(L_q - L_3) ^ 2 + L_3 * (2 * L_2 - L_3) ≥ 0`.
   - Combined with `2 ^ 1054 < 3 ^ 665` (`158496 / 100000 < log_2 3`) and
     `OMA.R_Erdos1160_erdos_1160_R2_H3_R1.largeExponentComparison`.
3. `11 ≤ m ≤ 61`:
   - Pure powers `n = 3 ^ b` (`7 ≤ b ≤ 38`): `min fixedRank central ≤ 2 ^ exponent m`
     via `3 ^ 41 < 2 ^ 65` (`log_2 3 < 65 / 41`).
   - `m ∈ {11, 12}` and `(m, a, t) = (14, 7, 1)` (`n ∈ {10935, 15309}`): computable
     `extComp n = extensions n` verified by `decide +kernel`.
   - All remaining `13 ≤ m ≤ 61`: sharp `(a, t)` decomposition `n = 3 ^ a * u` using
     `ord_q(3) ≥ 3` for primes `q ≥ 5`, `(a + t)! / a!` for `orders`, `t = 1, 2` exact
     `u`-bounds, and `Lu = 43 / 20` for `t ≥ 3` via `(a_q * L_q - 2 * L_2) * (L_q - 2 * L_2) ≥ 0`.

Credits:
- Reduction `R2.H3.R1` and `largeExponentComparison`: upstream `open-math-agents`.
- Complete proof of `H3`: @Narden91.
-/

open scoped BigOperators

namespace Erdos1160.R2H3R1H3

/-- The Higman lower-bound exponent function from `R2.H3.R1.H3`. -/
def lowerExp (m : ℕ) : ℕ :=
  (Finset.range (m + 1)).sup fun d =>
    let r := m - d
    r * (d * (d + 1) / 2 - r) - d ^ 2

/-- The lower bound from `R2.H3.R1.H3`. -/
def lower (m : ℕ) : ℕ :=
  max m (2 ^ lowerExp m)

/-- The cross-factorization count `cross p q` for `n`. -/
noncomputable def cross (n p q : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n.factorization q), (q ^ (i + 1) - 1).factorization p

/-- The prime-power product factor of `extensions n`. -/
noncomputable def primeProd (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors,
    p ^ (((n.factorization p) ^ 3 - n.factorization p) / 6 +
      n.factorization p * ∑ q ∈ n.primeFactors.erase p, cross n p q)

/-- The multinomial ordering factor of `extensions n`. -/
noncomputable def orders (n : ℕ) : ℕ :=
  (∑ p ∈ n.primeFactors, n.factorization p).factorial /
    ∏ p ∈ n.primeFactors, (n.factorization p).factorial

/-- The `extensions` upper bound from `R2.H3.R1.H3`. -/
noncomputable def extensions (n : ℕ) : ℕ :=
  orders n * primeProd n

/-- The `upper n m` function from `R2.H3.R1.H3`. -/
noncomputable def upper (n m : ℕ) : ℕ :=
  let b := n.factorization 3
  let fixedRank := 2 + ∑ d ∈ Finset.Ico 2 b, 3 ^ (b * d * (b - d) / 2)
  let central := 9310 * 3 ^ (∑ j ∈ Finset.Ico 7 b, j * (j + 1) / 2)
  if m ≤ 10 then ([2, 5, 4, 15, 67, 16, 504] : List ℕ)[m - 4]?.getD 0
  else if n = 3 ^ b ∧ 7 ≤ b then min (extensions n) (min fixedRank central)
  else extensions n

lemma two_pow_le_lower {m E : ℕ} (hE : E ≤ lowerExp m) : 2 ^ E ≤ lower m :=
  (Nat.pow_le_pow_right (by decide) hE).trans (le_max_right _ _)

lemma term_le_lowerExp {m d : ℕ} (hd : d ≤ m) :
    (m - d) * (d * (d + 1) / 2 - (m - d)) - d ^ 2 ≤ lowerExp m :=
  Finset.le_sup (f := fun d => let r := m - d; r * (d * (d + 1) / 2 - r) - d ^ 2)
    (Finset.mem_range.mpr (by omega))

lemma upper_le_extensions {n m : ℕ} (hm : 11 ≤ m) : upper n m ≤ extensions n := by
  unfold upper
  rw [if_neg (by omega)]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-! ### Part 1: Logarithmic constants -/

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
lemma log5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)

lemma log3_lt_two_log2 : Real.log 3 < 2 * Real.log 2 := by
  have h : Real.log 3 < Real.log ((2 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rwa [Real.log_pow, Nat.cast_ofNat] at h

lemma two_log2_lt_log5 : 2 * Real.log 2 < Real.log 5 := by
  have h : Real.log ((2 : ℝ) ^ 2) < Real.log 5 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rwa [Real.log_pow, Nat.cast_ofNat] at h

lemma log3_lo : (158496 : ℝ) / 100000 * Real.log 2 < Real.log 3 := by
  have hnat : (2 : ℕ) ^ 1054 < 3 ^ 665 := by decide +kernel
  have hreal : ((2 : ℝ) ^ 1054) < (3 : ℝ) ^ 665 := by exact_mod_cast hnat
  have hlog : Real.log ((2 : ℝ) ^ 1054) < Real.log ((3 : ℝ) ^ 665) :=
    Real.log_lt_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have h2 := log2_pos
  nlinarith

lemma log3_hi : Real.log 3 < (65 : ℝ) / 41 * Real.log 2 := by
  have hnat : (3 : ℕ) ^ 41 < 2 ^ 65 := by decide
  have hreal : ((3 : ℝ) ^ 41) < (2 : ℝ) ^ 65 := by exact_mod_cast hnat
  have hlog : Real.log ((3 : ℝ) ^ 41) < Real.log ((2 : ℝ) ^ 65) :=
    Real.log_lt_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma log5_lo : (65 : ℝ) / 28 * Real.log 2 < Real.log 5 := by
  have hnat : (2 : ℕ) ^ 65 < 5 ^ 28 := by decide
  have hreal : ((2 : ℝ) ^ 65) < (5 : ℝ) ^ 28 := by exact_mod_cast hnat
  have hlog : Real.log ((2 : ℝ) ^ 65) < Real.log ((5 : ℝ) ^ 28) :=
    Real.log_lt_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
  rw [← Nat.support_factorization]
  exact Nat.factorization_prod_pow_eq_self hn

lemma prod_factorial_dvd_sum_factorial (S : Finset ℕ) (a : ℕ → ℕ) :
    (∏ p ∈ S, (a p).factorial) ∣ (∑ p ∈ S, a p).factorial := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q t hqt iht =>
    rw [Finset.sum_insert hqt, Finset.prod_insert hqt]
    have hbin : (a q).factorial * (∑ r ∈ t, a r).factorial ∣ (a q + ∑ r ∈ t, a r).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (a q) (∑ r ∈ t, a r))
      rw [Nat.add_sub_cancel_left] at h
      exact ⟨(a q + ∑ r ∈ t, a r).choose (a q), by rw [← h]; ring⟩
    exact (Nat.mul_dvd_mul_left (a q).factorial iht).trans hbin

lemma orders_pos (n : ℕ) : 0 < orders n := by
  unfold orders
  exact Nat.div_pos
    (Nat.le_of_dvd (Nat.factorial_pos _) (prod_factorial_dvd_sum_factorial n.primeFactors (fun p => n.factorization p)))
    (Finset.prod_pos fun p _ => Nat.factorial_pos _)

lemma sum_sq_le_sq_sum (S : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ S, 0 ≤ x p) :
    ∑ q ∈ S, (x q) ^ 2 ≤ (∑ q ∈ S, x q) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a b hab ihb =>
    have hxb : ∀ p ∈ b, 0 ≤ x p := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a b)
    have hB : 0 ≤ ∑ p ∈ b, x p := Finset.sum_nonneg hxb
    rw [Finset.sum_insert hab, Finset.sum_insert hab]
    nlinarith [ihb hxb]

lemma list_map_sum_eq_finset_sum {l : List ℕ} (hnd : l.Nodup) (f : ℕ → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  classical
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have hmem : a ∉ t.toFinset := by simpa using hnd.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hmem, ih hnd.2]

lemma list_map_prod_eq_finset_prod {l : List ℕ} (hnd : l.Nodup) (f : ℕ → ℕ) :
    (l.map f).prod = ∏ x ∈ l.toFinset, f x := by
  classical
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have hmem : a ∉ t.toFinset := by simpa using hnd.1
    rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert hmem, ih hnd.2]

/-! ### Part 2: Multinomial bound `orders n ≤ 2 ^ (2 * m)` -/

lemma multinomial_le_sum_pow (P : Finset ℕ) (a : ℕ → ℕ) (f : ℕ → ℚ)
    (hf : ∀ p ∈ P, 0 ≤ f p) :
    (((∑ p ∈ P, a p).factorial / ∏ p ∈ P, (a p).factorial : ℕ) : ℚ) *
      (∏ p ∈ P, (f p) ^ (a p)) ≤ (∑ p ∈ P, f p) ^ (∑ p ∈ P, a p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hfs : ∀ q ∈ s, 0 ≤ f q := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    have hfp : 0 ≤ f p := hf p (Finset.mem_insert_self p s)
    have hih := ih hfs
    set S := ∑ q ∈ s, a q
    set D := ∏ q ∈ s, (a q).factorial
    have hD_pos : 0 < D := Finset.prod_pos fun q _ => Nat.factorial_pos (a q)
    have hD_dvd : D ∣ S.factorial := prod_factorial_dvd_sum_factorial s a
    have hfac_eq :
        (a p + S).factorial / ((a p).factorial * D) =
          (a p + S).choose (a p) * (S.factorial / D) := by
      have h1 : (a p + S).choose (a p) * (a p).factorial * S.factorial = (a p + S).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (a p) S)
        rwa [Nat.add_sub_cancel_left] at this
      have h2 : (a p + S).choose (a p) * (S.factorial / D) * ((a p).factorial * D) =
          (a p + S).factorial := by
        calc (a p + S).choose (a p) * (S.factorial / D) * ((a p).factorial * D)
            = (a p + S).choose (a p) * (a p).factorial * (S.factorial / D * D) := by ring
          _ = (a p + S).choose (a p) * (a p).factorial * S.factorial := by
              rw [Nat.div_mul_cancel hD_dvd]
          _ = (a p + S).factorial := h1
      rw [← h2, Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) hD_pos)]
    rw [Finset.sum_insert hps, Finset.prod_insert hps, Finset.prod_insert hps,
      Finset.sum_insert hps]
    change (((a p + S).factorial / ((a p).factorial * D) : ℕ) : ℚ) *
        ((f p) ^ (a p) * ∏ q ∈ s, (f q) ^ (a q)) ≤ (f p + ∑ q ∈ s, f q) ^ (a p + S)
    rw [hfac_eq, Nat.cast_mul]
    have hterm_le :
        ((a p + S).choose (a p) : ℚ) * (f p) ^ (a p) * (∑ q ∈ s, f q) ^ S ≤
          (f p + ∑ q ∈ s, f q) ^ (a p + S) := by
      rw [add_pow]
      have hmem : a p ∈ Finset.range (a p + S + 1) := Finset.mem_range.mpr (by omega)
      have hnonneg : ∀ k ∈ Finset.range (a p + S + 1),
          0 ≤ (f p) ^ k * (∑ q ∈ s, f q) ^ (a p + S - k) * ((a p + S).choose k : ℚ) := by
        intro k _
        have hsum0 : 0 ≤ ∑ q ∈ s, f q := Finset.sum_nonneg hfs
        positivity
      have hsing := Finset.single_le_sum hnonneg hmem
      rw [Nat.add_sub_cancel_left] at hsing
      linarith
    have hnonneg_c : 0 ≤ ((a p + S).choose (a p) : ℚ) * (f p) ^ (a p) := by positivity
    calc (((a p + S).choose (a p) : ℚ) * ((S.factorial / D : ℕ) : ℚ)) *
          ((f p) ^ (a p) * ∏ q ∈ s, (f q) ^ (a q))
        = ((a p + S).choose (a p) : ℚ) * (f p) ^ (a p) *
            (((S.factorial / D : ℕ) : ℚ) * ∏ q ∈ s, (f q) ^ (a q)) := by ring
      _ ≤ ((a p + S).choose (a p) : ℚ) * (f p) ^ (a p) * (∑ q ∈ s, f q) ^ S :=
          mul_le_mul_of_nonneg_left hih hnonneg_c
      _ ≤ (f p + ∑ q ∈ s, f q) ^ (a p + S) := hterm_le

def smallOddPrimes : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67}

lemma odd_prime_le_67_mem {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hle : p ≤ 67) :
    p ∈ smallOddPrimes := by
  have hall : (List.range 68).all (fun k =>
      !(Nat.Prime k && k != 2) || k ∈ smallOddPrimes) = true := by decide
  have hk := List.all_eq_true.mp hall p (List.mem_range.mpr (by omega))
  have h1 : decide (Nat.Prime p) = true := decide_eq_true hp
  have h2 : (p != 2) = true := bne_iff_ne.mpr hodd
  simp [h1, h2] at hk
  exact hk

lemma odd_prime_gt_67_ge_71 {p : ℕ} (hp : p.Prime) (hgt : 67 < p) : 71 ≤ p := by
  by_contra hlt
  have hle : p ≤ 70 := by omega
  interval_cases p <;> exact absurd hp (by decide)

lemma orders_le_two_pow_two_mul {n m : ℕ} (hm : m < 300) (hodd : Odd n)
    (hn_pos : 0 < n) (hn_lt : n < 2 ^ m) :
    orders n ≤ 2 ^ (2 * m) := by
  classical
  set P := n.primeFactors
  set s := ∑ p ∈ P, n.factorization p
  have hrec : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ≤ 2 := by
    let S1 := P.filter (· ≤ 67)
    let S2 := P.filter (fun p => ¬ p ≤ 67)
    have hsplit : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) =
        (∑ p ∈ S1, (1 : ℚ) / (p : ℚ)) + ∑ p ∈ S2, (1 : ℚ) / (p : ℚ) :=
      (Finset.sum_filter_add_sum_filter_not P (· ≤ 67) _).symm
    have hS1_sub : S1 ⊆ smallOddPrimes := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hple := (Finset.mem_filter.mp hp).2
      have hpr := Nat.prime_of_mem_primeFactors hpP
      have hdvd := Nat.dvd_of_mem_primeFactors hpP
      have hne2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ hdvd)
      exact odd_prime_le_67_mem hpr hne2 hple
    have hS1_le : ∑ p ∈ S1, (1 : ℚ) / (p : ℚ) ≤ ∑ p ∈ smallOddPrimes, (1 : ℚ) / (p : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS1_sub fun _ _ _ => by positivity
    have hS2_ge71 : ∀ p ∈ S2, 71 ≤ p := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hpgt : 67 < p := by have := (Finset.mem_filter.mp hp).2; omega
      exact odd_prime_gt_67_ge_71 (Nat.prime_of_mem_primeFactors hpP) hpgt
    have hS2_card : S2.card ≤ 48 := by
      have hprod_le : ∏ p ∈ S2, p ≤ n := by
        have hdvd : ∏ p ∈ S2, p ∣ n := by
          have hsub : S2 ⊆ P := Finset.filter_subset _ _
          have h1 : ∏ p ∈ S2, p ∣ ∏ p ∈ P, p := Finset.prod_dvd_prod_of_subset S2 P id hsub
          have h2 : ∏ p ∈ P, p ∣ n := Nat.prod_primeFactors_dvd n
          exact h1.trans h2
        exact Nat.le_of_dvd hn_pos hdvd
      have h71_pow : 71 ^ S2.card ≤ ∏ p ∈ S2, p := by
        calc 71 ^ S2.card = ∏ _p ∈ S2, 71 := (Finset.prod_const 71).symm
          _ ≤ ∏ p ∈ S2, p := Finset.prod_le_prod (fun _ _ => by omega) hS2_ge71
      have h71_49 : 2 ^ 300 < 71 ^ 49 := by decide +kernel
      have hlt : 71 ^ S2.card < 71 ^ 49 := calc
        71 ^ S2.card ≤ n := h71_pow.trans hprod_le
        _ < 2 ^ m := hn_lt
        _ ≤ 2 ^ 300 := Nat.pow_le_pow_right (by decide) (by omega)
        _ < 71 ^ 49 := h71_49
      have hc := (Nat.pow_lt_pow_iff_right (by decide : 1 < 71)).mp hlt
      omega
    have hS2_le : ∑ p ∈ S2, (1 : ℚ) / (p : ℚ) ≤ 48 * ((1 : ℚ) / 71) := by
      calc ∑ p ∈ S2, (1 : ℚ) / (p : ℚ)
          ≤ ∑ _p ∈ S2, (1 : ℚ) / 71 := Finset.sum_le_sum fun p hp => by
              have h71 : (71 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS2_ge71 p hp
              exact one_div_le_one_div_of_le (by norm_num) h71
        _ = (S2.card : ℚ) * ((1 : ℚ) / 71) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 48 * ((1 : ℚ) / 71) := by
              have : (S2.card : ℚ) ≤ 48 := by exact_mod_cast hS2_card
              nlinarith
    have hnum : (∑ p ∈ smallOddPrimes, (1 : ℚ) / (p : ℚ)) + 48 * ((1 : ℚ) / 71) ≤ 2 := by
      norm_num [smallOddPrimes]
    linarith
  have hmult := multinomial_le_sum_pow P (fun p => n.factorization p)
    (fun p => (1 : ℚ) / (p : ℚ)) (fun _ _ => by positivity)
  have hprod_n : ∏ p ∈ P, p ^ (n.factorization p) = n :=
    prod_primeFactors_pow_eq_self hn_pos.ne'
  have hprod_q : ∏ p ∈ P, ((1 : ℚ) / (p : ℚ)) ^ (n.factorization p) = 1 / (n : ℚ) := by
    calc ∏ p ∈ P, ((1 : ℚ) / (p : ℚ)) ^ (n.factorization p)
        = ∏ p ∈ P, ((p : ℚ) ^ (n.factorization p))⁻¹ := by
          apply Finset.prod_congr rfl; intro p _; rw [one_div, inv_pow]
      _ = (∏ p ∈ P, (p : ℚ) ^ (n.factorization p))⁻¹ := by
            clear hprod_n hmult hrec
            induction P using Finset.induction_on with
            | empty => simp
            | @insert p t hpt ih =>
              rw [Finset.prod_insert hpt, Finset.prod_insert hpt, ih, mul_inv]
      _ = 1 / (n : ℚ) := by rw [one_div]; congr 1; exact_mod_cast hprod_n
  rw [hprod_q] at hmult
  have hrec_pow : (∑ p ∈ P, (1 : ℚ) / (p : ℚ)) ^ s ≤ (2 : ℚ) ^ s :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hrec s
  have hord_q : (orders n : ℚ) ≤ (n : ℚ) * (2 : ℚ) ^ s := by
    have hn_qpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
    have h1 : (orders n : ℚ) * (1 / (n : ℚ)) ≤ (2 : ℚ) ^ s := hmult.trans hrec_pow
    have h2 := mul_le_mul_of_nonneg_left h1 hn_qpos.le
    have h3 : (n : ℚ) * ((orders n : ℚ) * (1 / (n : ℚ))) = (orders n : ℚ) := by field_simp
    linarith
  have hord_nat : orders n ≤ n * 2 ^ s := by exact_mod_cast hord_q
  have hs_le : s ≤ m := by
    have h2s : 2 ^ s ≤ n := by
      calc 2 ^ s = ∏ p ∈ P, 2 ^ (n.factorization p) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ ≤ ∏ p ∈ P, p ^ (n.factorization p) := Finset.prod_le_prod' fun p hp =>
            Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
        _ = n := hprod_n
    have hlt : 2 ^ s < 2 ^ m := lt_of_le_of_lt h2s hn_lt
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)
  calc orders n ≤ n * 2 ^ s := hord_nat
    _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hn_lt.le (Nat.pow_le_pow_right (by decide) hs_le)
    _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]

/-! ### Part 3: Cross-term and cubic sum inequalities -/

lemma sum_cube_add_three_cross (S : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ S, 0 ≤ x p) :
    (∑ p ∈ S, (x p) ^ 3) + 3 * ∑ q ∈ S, (∑ p ∈ S.erase q, x p) * (x q) ^ 2 ≤
      (∑ p ∈ S, x p) ^ 3 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r t hrt ih =>
    have hxt : ∀ p ∈ t, 0 ≤ x p := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have hxr : 0 ≤ x r := hx r (Finset.mem_insert_self r t)
    have hT : 0 ≤ ∑ p ∈ t, x p := Finset.sum_nonneg hxt
    have hih := ih hxt
    rw [Finset.sum_insert hrt, Finset.sum_insert hrt, Finset.sum_insert hrt]
    have herase_r : (insert r t).erase r = t := Finset.erase_insert hrt
    have hcross_t : ∑ q ∈ t, (∑ p ∈ (insert r t).erase q, x p) * (x q) ^ 2 =
        (∑ q ∈ t, (∑ p ∈ t.erase q, x p) * (x q) ^ 2) + x r * ∑ q ∈ t, (x q) ^ 2 := by
      have hterm : ∀ q ∈ t, (∑ p ∈ (insert r t).erase q, x p) * (x q) ^ 2 =
          (∑ p ∈ t.erase q, x p) * (x q) ^ 2 + x r * (x q) ^ 2 := by
        intro q hq
        have hne : r ≠ q := fun h => hrt (h ▸ hq)
        rw [Finset.erase_insert_of_ne hne, Finset.sum_insert (fun h => hrt (Finset.mem_of_mem_erase h))]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsq_le : ∑ q ∈ t, (x q) ^ 2 ≤ (∑ q ∈ t, x q) ^ 2 := sum_sq_le_sq_sum t x hxt
    rw [herase_r, hcross_t]
    nlinarith [mul_le_mul_of_nonneg_left hsq_le hxr]

/-- For odd `q ≥ 3` and any subset `S` of odd primes:
`∑ p ∈ S, cross n p q * log p ≤ (a_q * (a_q + 1) / 2) * log q - a_q * log 2`. -/
lemma sum_cross_log_le {n q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    ∑ p ∈ S, (cross n p q : ℝ) * Real.log p ≤
      ((n.factorization q : ℝ) * ((n.factorization q : ℝ) + 1) / 2) * Real.log q -
        (n.factorization q : ℝ) * Real.log 2 := by
  set aq := n.factorization q
  have hswap : ∑ p ∈ S, (cross n p q : ℝ) * Real.log p =
      ∑ i ∈ Finset.range aq, ∑ p ∈ S, (((q ^ (i + 1) - 1).factorization p : ℕ) : ℝ) * Real.log p := by
    simp_rw [cross, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hswap]
  have hstep : ∀ i ∈ Finset.range aq,
      ∑ p ∈ S, (((q ^ (i + 1) - 1).factorization p : ℕ) : ℝ) * Real.log p ≤
        ((i + 1 : ℕ) : ℝ) * Real.log q - Real.log 2 := by
    intro i _
    set M := q ^ (i + 1) - 1
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hM_pos : 0 < M := by
      have : 1 < q ^ (i + 1) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) q)
      omega
    have hM_even : 2 ∣ M := by
      have hqo : Odd q := hq.odd_of_ne_two hq_odd
      have hpo : Odd (q ^ (i + 1)) := hqo.pow
      obtain ⟨k, hk⟩ := hpo
      exact ⟨k, by omega⟩
    have hprod_dvd : ∏ p ∈ S, p ^ (M.factorization p) ∣ M / 2 := by
      have hcop : Nat.Coprime (∏ p ∈ S, p ^ (M.factorization p)) 2 := by
        apply Nat.Coprime.prod_left
        intro p hp
        have hpr := (hS p hp).1
        have hne2 := (hS p hp).2
        exact ((Nat.Prime.coprime_iff_not_dvd hpr).mpr
          (fun hd => hne2 (by have := Nat.le_of_dvd (by decide) hd; have := hpr.two_le; omega))).pow_left _
      have hdvdM : ∏ p ∈ S, p ^ (M.factorization p) ∣ M := by
        have h1 : ∏ p ∈ S, p ^ (M.factorization p) ∣ ∏ p ∈ S ∪ M.primeFactors, p ^ (M.factorization p) :=
          Finset.prod_dvd_prod_of_subset S (S ∪ M.primeFactors) _ Finset.subset_union_left
        have h2 : ∏ p ∈ S ∪ M.primeFactors, p ^ (M.factorization p) = M := by
          refine (Finset.prod_subset (s₁ := M.primeFactors) (s₂ := S ∪ M.primeFactors)
            Finset.subset_union_right ?_).symm.trans (prod_primeFactors_pow_eq_self hM_pos.ne')
          intro p _ hpM
          have h0 : M.factorization p = 0 := by
            by_contra hne
            exact hpM (Nat.support_factorization M ▸ Finsupp.mem_support_iff.mpr hne)
          rw [h0, pow_zero]
        exact h1.trans (dvd_of_eq h2)
      have h2M : 2 * (M / 2) = M := Nat.mul_div_cancel' hM_even
      exact hcop.dvd_of_dvd_mul_left (hdvdM.trans (dvd_of_eq h2M.symm))
    have hM2_pos : 0 < M / 2 := Nat.div_pos (Nat.le_of_dvd hM_pos hM_even) (by decide)
    have hprod_le : ∏ p ∈ S, p ^ (M.factorization p) ≤ M / 2 := Nat.le_of_dvd hM2_pos hprod_dvd
    have hreal_le : (∏ p ∈ S, (p : ℝ) ^ (M.factorization p)) * 2 ≤ (q : ℝ) ^ (i + 1) := by
      have hnat : (∏ p ∈ S, p ^ (M.factorization p)) * 2 ≤ q ^ (i + 1) := calc
        (∏ p ∈ S, p ^ (M.factorization p)) * 2 ≤ (M / 2) * 2 := Nat.mul_le_mul_right 2 hprod_le
        _ = M := Nat.div_mul_cancel hM_even
        _ ≤ q ^ (i + 1) := Nat.sub_le _ _
      exact_mod_cast hnat
    have hprod_pos : 0 < ∏ p ∈ S, (p : ℝ) ^ (M.factorization p) :=
      Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (hS p hp).1.pos) _
    have hlog := Real.log_le_log (by positivity) hreal_le
    rw [Real.log_mul hprod_pos.ne' (by norm_num), Real.log_prod (fun p hp =>
      pow_ne_zero _ (by exact_mod_cast (hS p hp).1.ne_zero)), Real.log_pow] at hlog
    simp_rw [Real.log_pow] at hlog
    linarith
  calc ∑ i ∈ Finset.range aq, ∑ p ∈ S, (((q ^ (i + 1) - 1).factorization p : ℕ) : ℝ) * Real.log p
      ≤ ∑ i ∈ Finset.range aq, (((i + 1 : ℕ) : ℝ) * Real.log q - Real.log 2) :=
        Finset.sum_le_sum hstep
    _ = (∑ i ∈ Finset.range aq, ((i + 1 : ℕ) : ℝ)) * Real.log q - (aq : ℝ) * Real.log 2 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ = ((aq : ℝ) * ((aq : ℝ) + 1) / 2) * Real.log q - (aq : ℝ) * Real.log 2 := by
        congr 2
        clear hstep hswap hS hq_odd hq
        induction aq with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring

/-- Core cubic bound on `primeProd` over any subset `U ⊆ n.primeFactors` with uniform log floor `L`.
Requires `∀ p ∈ U, L ≤ log p` and the quadratic cross inequality `∀ p ∈ U, ∀ q ∈ U, ∀ aq ≥ 1,
((aq + 1) * log q - 2 * log 2) * L^2 ≤ aq * log p * (log q)^2`. -/
lemma sum_internal_log_le {n : ℕ} (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2)
    (L : ℝ) (hL_pos : 0 < L)
    (hL_le : ∀ p ∈ U, L ≤ Real.log p)
    (hquad : ∀ p ∈ U, ∀ q ∈ U, ∀ aq : ℕ, 1 ≤ aq →
      (((aq : ℝ) + 1) * Real.log q - 2 * Real.log 2) * L ^ 2 ≤
        (aq : ℝ) * Real.log p * (Real.log q) ^ 2) :
    (∑ p ∈ U, ((((n.factorization p) ^ 3 - n.factorization p) / 6 : ℕ) : ℝ) * Real.log p) +
      (∑ p ∈ U, (n.factorization p : ℝ) * (∑ q ∈ U.erase p, (cross n p q : ℝ)) * Real.log p) ≤
      (∑ p ∈ U, (n.factorization p : ℝ) * Real.log p) ^ 3 / (6 * L ^ 2) -
        (∑ p ∈ U, (n.factorization p : ℝ) * Real.log p) / 6 := by
  classical
  set x : ℕ → ℝ := fun p => (n.factorization p : ℝ) * Real.log p
  have hx_nonneg : ∀ p ∈ U, 0 ≤ x p := fun p hp =>
    mul_nonneg (Nat.cast_nonneg _) (le_trans hL_pos.le (hL_le p hp))
  -- Diagonal bound
  have hdiag : ∑ p ∈ U, ((((n.factorization p) ^ 3 - n.factorization p) / 6 : ℕ) : ℝ) * Real.log p ≤
      (∑ p ∈ U, (x p) ^ 3) / (6 * L ^ 2) - (∑ p ∈ U, x p) / 6 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    set a := n.factorization p
    have hLp : L ≤ Real.log p := hL_le p hp
    have hLp_pos : 0 < Real.log p := lt_of_lt_of_le hL_pos hLp
    have hsub : a ≤ a ^ 3 := by
      cases a with
      | zero => simp
      | succ k =>
        have : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
        omega
    have hdiv : ((((a ^ 3 - a) / 6 : ℕ) : ℝ)) ≤ ((a : ℝ) ^ 3 - (a : ℝ)) / 6 := by
      have hnat : (a ^ 3 - a) / 6 * 6 ≤ a ^ 3 - a := Nat.div_mul_le_self _ 6
      have hreal : (((a ^ 3 - a) / 6 : ℕ) : ℝ) * 6 ≤ ((a ^ 3 - a : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hsub, Nat.cast_pow] at hreal
      linarith
    have hcube : (a : ℝ) ^ 3 * Real.log p / 6 ≤ (x p) ^ 3 / (6 * L ^ 2) := by
      have hsq : L ^ 2 ≤ (Real.log p) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hxp3 : (x p) ^ 3 = (a : ℝ) ^ 3 * (Real.log p) ^ 3 := by dsimp [x]; ring
      rw [hxp3]
      have ha3 : 0 ≤ (a : ℝ) ^ 3 * Real.log p := by positivity
      nlinarith
    have h1 := mul_le_mul_of_nonneg_right hdiv hLp_pos.le
    dsimp [x] at hcube ⊢
    linarith
  -- Cross bound (swap sum so q is outer)
  have hswap :
      ∑ p ∈ U, (n.factorization p : ℝ) * (∑ q ∈ U.erase p, (cross n p q : ℝ)) * Real.log p =
        ∑ q ∈ U, ∑ p ∈ U.erase q, (n.factorization p : ℝ) * ((cross n p q : ℝ) * Real.log p) := by
    have h1 : ∀ p ∈ U,
        (n.factorization p : ℝ) * (∑ q ∈ U.erase p, (cross n p q : ℝ)) * Real.log p =
          ∑ q ∈ U, if q ≠ p then (n.factorization p : ℝ) * ((cross n p q : ℝ) * Real.log p) else 0 := by
      intro p _
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun q _ => by ring)
      ext q; simp [Finset.mem_erase, and_comm]
    have h2 : ∀ q ∈ U,
        ∑ p ∈ U.erase q, (n.factorization p : ℝ) * ((cross n p q : ℝ) * Real.log p) =
          ∑ p ∈ U, if q ≠ p then (n.factorization p : ℝ) * ((cross n p q : ℝ) * Real.log p) else 0 := by
      intro q _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp [Finset.mem_erase, ne_comm, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
  have hcross :
      ∑ q ∈ U, ∑ p ∈ U.erase q, (n.factorization p : ℝ) * ((cross n p q : ℝ) * Real.log p) ≤
        (3 * ∑ q ∈ U, (∑ p ∈ U.erase q, x p) * (x q) ^ 2) / (6 * L ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro q hq
    by_cases hne : (U.erase q).Nonempty
    · obtain ⟨p0, hp0_mem, hp0_max⟩ := Finset.exists_max_image (U.erase q) (fun p => n.factorization p) hne
      have hp0U : p0 ∈ U := Finset.mem_of_mem_erase hp0_mem
      have hle_max :
          ∑ p ∈ U.erase q, (n.factorization p : ℝ) * ((cross n p q : ℝ) * Real.log p) ≤
            (n.factorization p0 : ℝ) * ∑ p ∈ U.erase q, (cross n p q : ℝ) * Real.log p := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hp
        have hLp : 0 ≤ Real.log p := le_trans hL_pos.le (hL_le p (Finset.mem_of_mem_erase hp))
        have hap : (n.factorization p : ℝ) ≤ (n.factorization p0 : ℝ) := by
          exact_mod_cast hp0_max p hp
        exact mul_le_mul_of_nonneg_right hap (by positivity)
      by_cases haq : n.factorization q = 0
      · have hz : ∑ p ∈ U.erase q, (cross n p q : ℝ) * Real.log p = 0 := by
          apply Finset.sum_eq_zero; intro p _
          simp [cross, haq]
        rw [hz, mul_zero] at hle_max
        have hrhs : 0 ≤ 3 * ((∑ p ∈ U.erase q, x p) * (x q) ^ 2) / (6 * L ^ 2) := by
          have hs0 : 0 ≤ ∑ p ∈ U.erase q, x p := Finset.sum_nonneg fun p hp =>
            hx_nonneg p (Finset.mem_of_mem_erase hp)
          positivity
        exact hle_max.trans hrhs
      · have haq_pos : 1 ≤ n.factorization q := Nat.pos_of_ne_zero haq
        have hBq := sum_cross_log_le (n := n) (hU q hq).1 (hU q hq).2 (U.erase q)
          (fun p hp => hU p (Finset.mem_of_mem_erase hp))
        have hq_ineq := hquad p0 hp0U q hq (n.factorization q) haq_pos
        have hxp0_le : x p0 ≤ ∑ p ∈ U.erase q, x p :=
          Finset.single_le_sum (fun p hp => hx_nonneg p (Finset.mem_of_mem_erase hp)) hp0_mem
        have hstep1 :
            (n.factorization p0 : ℝ) *
              (((n.factorization q : ℝ) * ((n.factorization q : ℝ) + 1) / 2) * Real.log q -
                (n.factorization q : ℝ) * Real.log 2) ≤
              3 * (x p0 * (x q) ^ 2) / (6 * L ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hxp0 : x p0 = (n.factorization p0 : ℝ) * Real.log p0 := rfl
          have hxq : x q = (n.factorization q : ℝ) * Real.log q := rfl
          rw [hxp0, hxq]
          have hmul := mul_le_mul_of_nonneg_left hq_ineq
            (show 0 ≤ 3 * (n.factorization p0 : ℝ) * (n.factorization q : ℝ) by positivity)
          linarith
        have hstep2 :
            3 * (x p0 * (x q) ^ 2) / (6 * L ^ 2) ≤
              3 * ((∑ p ∈ U.erase q, x p) * (x q) ^ 2) / (6 * L ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hxq2 : 0 ≤ (x q) ^ 2 := sq_nonneg _
          nlinarith
        exact hle_max.trans ((mul_le_mul_of_nonneg_left hBq (Nat.cast_nonneg _)).trans
          (hstep1.trans hstep2))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hsum3 := sum_cube_add_three_cross U x hx_nonneg
  have hdiv3 :
      (∑ p ∈ U, (x p) ^ 3) / (6 * L ^ 2) +
        (3 * ∑ q ∈ U, (∑ p ∈ U.erase q, x p) * (x q) ^ 2) / (6 * L ^ 2) ≤
      (∑ p ∈ U, x p) ^ 3 / (6 * L ^ 2) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hsum3 (by positivity)
  rw [hswap]
  linarith

lemma quad_log3 {p q aq : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (haq : 1 ≤ aq) :
    (((aq : ℝ) + 1) * Real.log q - 2 * Real.log 2) * (Real.log 3) ^ 2 ≤
      (aq : ℝ) * Real.log p * (Real.log q) ^ 2 := by
  have hLp : Real.log 3 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  have hLq : Real.log 3 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hL3 : 0 < Real.log 3 := log3_pos
  have h34 : Real.log 3 < 2 * Real.log 2 := log3_lt_two_log2
  have haq1 : (1 : ℝ) ≤ (aq : ℝ) := by exact_mod_cast haq
  have h1 : (((aq : ℝ) + 1) * Real.log q - 2 * Real.log 2) * Real.log 3 ≤
      (aq : ℝ) * (Real.log q) ^ 2 := by
    have hdiff : 0 ≤ (Real.log q - Real.log 3) ^ 2 + Real.log 3 * (2 * Real.log 2 - Real.log 3) := by
      nlinarith [sq_nonneg (Real.log q - Real.log 3)]
    nlinarith [mul_nonneg (show 0 ≤ (aq : ℝ) - 1 by linarith)
      (mul_nonneg (le_trans hL3.le hLq) (show 0 ≤ Real.log q - Real.log 3 by linarith))]
  have h2 := mul_le_mul_of_nonneg_right h1 hL3.le
  have h3 : (aq : ℝ) * (Real.log q) ^ 2 * Real.log 3 ≤ (aq : ℝ) * Real.log p * (Real.log q) ^ 2 := by
    have hnn : 0 ≤ (aq : ℝ) * (Real.log q) ^ 2 := by positivity
    nlinarith
  linarith

lemma quad_lu {p q aq : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q) (haq : 1 ≤ aq) :
    (((aq : ℝ) + 1) * Real.log q - 2 * Real.log 2) * ((43 : ℝ) / 20 * Real.log 2) ^ 2 ≤
      (aq : ℝ) * Real.log p * (Real.log q) ^ 2 := by
  have hLp : Real.log 5 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  have hLq : Real.log 5 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hL2 : 0 < Real.log 2 := log2_pos
  have h45 : 2 * Real.log 2 < Real.log 5 := two_log2_lt_log5
  have h5lo : (65 : ℝ) / 28 * Real.log 2 < Real.log 5 := log5_lo
  have haq1 : (1 : ℝ) ≤ (aq : ℝ) := by exact_mod_cast haq
  have hcoeff : ((43 : ℝ) / 20) ^ 2 * Real.log 2 ≤ 2 * Real.log p := by nlinarith
  have hfac : 0 ≤ ((aq : ℝ) * Real.log q - 2 * Real.log 2) * (Real.log q - 2 * Real.log 2) :=
    mul_nonneg (by nlinarith) (by linarith)
  have h1 : 2 * Real.log 2 * (((aq : ℝ) + 1) * Real.log q - 2 * Real.log 2) ≤
      (aq : ℝ) * (Real.log q) ^ 2 := by nlinarith
  have hnonneg : 0 ≤ ((aq : ℝ) + 1) * Real.log q - 2 * Real.log 2 := by nlinarith
  have hLp_pos : 0 ≤ Real.log p := by linarith
  have hm1 := mul_le_mul_of_nonneg_right h1 hLp_pos
  have hm2 := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hL2.le hnonneg)
  linarith

lemma log_primeProd_le_cube {n : ℕ} (hodd : Odd n) (hn_pos : 0 < n) :
    Real.log (primeProd n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 / (6 * (Real.log 3) ^ 2) := by
  have hU : ∀ p ∈ n.primeFactors, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)⟩
  have hge3 : ∀ p ∈ n.primeFactors, 3 ≤ p := fun p hp => by
    have := (hU p hp).1.two_le; have := (hU p hp).2; omega
  have hlog_eq : Real.log (primeProd n : ℝ) =
      (∑ p ∈ n.primeFactors, ((((n.factorization p) ^ 3 - n.factorization p) / 6 : ℕ) : ℝ) * Real.log p) +
      (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (∑ q ∈ n.primeFactors.erase p, (cross n p q : ℝ)) * Real.log p) := by
    unfold primeProd
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      exact_mod_cast pow_ne_zero _ (hU p hp).1.ne_zero)]
    simp_rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, add_mul]
    rw [Finset.sum_add_distrib]
  have hsum_x : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p = Real.log (n : ℝ) := by
    have hprod : ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) = (n : ℝ) := by
      exact_mod_cast prod_primeFactors_pow_eq_self hn_pos.ne'
    rw [← hprod, Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (hU p hp).1.ne_zero))]
    simp_rw [Real.log_pow]
  have hmain := sum_internal_log_le (n := n) n.primeFactors hU (Real.log 3) log3_pos
    (fun p hp => Real.log_le_log (by norm_num) (by exact_mod_cast hge3 p hp))
    (fun p hp q hq aq haq => quad_log3 (hge3 p hp) (hge3 q hq) haq)
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos)
  rw [hsum_x] at hmain
  rw [hlog_eq]
  linarith

/-! ### Part 4: Range `62 ≤ m < 300` -/

lemma case_large_m {n m : ℕ} (hm62 : 62 ≤ m) (hm300 : m < 300)
    (hodd : Odd n) (hn_pos : 0 < n) (hn_lt : n < 2 ^ m) :
    upper n m ≤ lower m := by
  obtain ⟨d, r, hdr, hrd, hlec⟩ :=
    OMA.R_Erdos1160_erdos_1160_R2_H3_R1.largeExponentComparison m hm62 hm300
  have hd_le : d ≤ m := by omega
  have hr_eq : m - d = r := by omega
  have hE_le : r * (d * (d + 1) / 2) - (d ^ 2 + r ^ 2) ≤ lowerExp m := by
    have h1 := term_le_lowerExp hd_le
    rw [hr_eq] at h1
    have h2 : r * (d * (d + 1) / 2) - (d ^ 2 + r ^ 2) ≤ r * (d * (d + 1) / 2 - r) - d ^ 2 := by
      rw [Nat.mul_sub_left_distrib, ← sq r]
      omega
    exact h2.trans h1
  set E := r * (d * (d + 1) / 2) - (d ^ 2 + r ^ 2)
  have hord := orders_le_two_pow_two_mul hm300 hodd hn_pos hn_lt
  have hlogp := log_primeProd_le_cube hodd hn_pos
  have hlogn : Real.log (n : ℝ) < (m : ℝ) * Real.log 2 := by
    have h1 : (n : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hn_lt
    have h2 := Real.log_lt_log (by exact_mod_cast hn_pos) h1
    rwa [Real.log_pow] at h2
  have hL3 := log3_lo
  have hL2 := log2_pos
  have hlog_ext : Real.log (extensions n : ℝ) ≤ (E : ℝ) * Real.log 2 := by
    have hord_pos : 0 < orders n := orders_pos n
    have hpp_pos : 0 < primeProd n :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hlog_ord : Real.log (orders n : ℝ) ≤ (2 * m : ℝ) * Real.log 2 := by
      have h1 : (orders n : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast hord
      have h2 := Real.log_le_log (by exact_mod_cast hord_pos) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      exact h2
    have hcube_bound :
        (Real.log (n : ℝ)) ^ 3 / (6 * (Real.log 3) ^ 2) ≤
          ((10 ^ 10 : ℝ) * (m : ℝ) ^ 3) / (6 * (158496 : ℝ) ^ 2) * Real.log 2 := by
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos)
      have hn3 : (Real.log (n : ℝ)) ^ 3 ≤ ((m : ℝ) * Real.log 2) ^ 3 :=
        pow_le_pow_left₀ hlogn_nn hlogn.le 3
      have hden : ((158496 : ℝ) / 100000 * Real.log 2) ^ 2 ≤ (Real.log 3) ^ 2 := by nlinarith
      calc (Real.log (n : ℝ)) ^ 3 / (6 * (Real.log 3) ^ 2)
          ≤ ((m : ℝ) * Real.log 2) ^ 3 / (6 * ((158496 : ℝ) / 100000 * Real.log 2) ^ 2) :=
            div_le_div₀ (by positivity) hn3 (by positivity) (by nlinarith)
        _ = ((10 ^ 10 : ℝ) * (m : ℝ) ^ 3) / (6 * (158496 : ℝ) ^ 2) * Real.log 2 := by
            field_simp [hL2.ne']
            ring
    have hlec_real :
        (10 ^ 10 : ℝ) * (m : ℝ) ^ 3 + (6 * (158496 : ℝ) ^ 2) * (2 * (m : ℝ)) ≤
          (6 * (158496 : ℝ) ^ 2) * (E : ℝ) := by exact_mod_cast hlec
    have hsum_le :
        (2 * m : ℝ) * Real.log 2 +
          ((10 ^ 10 : ℝ) * (m : ℝ) ^ 3) / (6 * (158496 : ℝ) ^ 2) * Real.log 2 ≤
          (E : ℝ) * Real.log 2 := by
      have hdiv : ((10 ^ 10 : ℝ) * (m : ℝ) ^ 3) / (6 * (158496 : ℝ) ^ 2) + 2 * (m : ℝ) ≤ (E : ℝ) := by
        rw [div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
        linarith
      nlinarith
    have hmul_log : Real.log (extensions n : ℝ) =
        Real.log (orders n : ℝ) + Real.log (primeProd n : ℝ) := by
      unfold extensions
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hord_pos.ne') (by exact_mod_cast hpp_pos.ne')]
    linarith
  have hext_le : extensions n ≤ 2 ^ E := by
    have hpos : (0 : ℝ) < (extensions n : ℝ) := by
      unfold extensions
      have h2 : 0 < primeProd n :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
      exact_mod_cast Nat.mul_pos (orders_pos n) h2
    have hlog2E : Real.log ((2 : ℝ) ^ E) = (E : ℝ) * Real.log 2 := by rw [Real.log_pow]
    have hreal : (extensions n : ℝ) ≤ (2 : ℝ) ^ E :=
      (Real.log_le_log_iff hpos (by positivity)).mp (hlog2E ▸ hlog_ext)
    exact_mod_cast hreal
  exact (upper_le_extensions (by omega)).trans (hext_le.trans (two_pow_le_lower hE_le))

/-! ### Part 5: Range `4 ≤ m ≤ 10` -/

lemma case_small_m {n m : ℕ} (hm4 : 4 ≤ m) (hm10 : m ≤ 10) :
    upper n m ≤ lower m := by
  unfold upper
  rw [if_pos hm10]
  interval_cases m
  · exact le_trans (by decide : 2 ≤ 4) (le_max_left 4 _)
  · exact le_trans (by decide : 5 ≤ 5) (le_max_left 5 _)
  · exact le_trans (by decide : 4 ≤ 6) (le_max_left 6 _)
  · exact le_trans (by decide : 15 ≤ 2 ^ 5) (two_pow_le_lower (by decide : 5 ≤ lowerExp 7))
  · exact le_trans (by decide : 67 ≤ 2 ^ 11) (two_pow_le_lower (by decide : 11 ≤ lowerExp 8))
  · exact le_trans (by decide : 16 ≤ 2 ^ 19) (two_pow_le_lower (by decide : 19 ≤ lowerExp 9))
  · exact le_trans (by decide : 504 ≤ 2 ^ 32) (two_pow_le_lower (by decide : 32 ≤ lowerExp 10))

/-! ### Part 6: Fast structural `extFast` for `m ∈ {11, 12}` and `(m, a, t) = (14, 7, 1)` -/

def padicValFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, p, n => if n % p == 0 then 1 + padicValFuel fuel p (n / p) else 0

lemma padicValFuel_eq {p : ℕ} (hp : p.Prime) :
    ∀ (fuel m : ℕ), m ≠ 0 → m.factorization p < fuel →
      padicValFuel fuel p m = m.factorization p
  | 0, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, m, hm, hlt => by
    unfold padicValFuel
    by_cases hd : p ∣ m
    · have hmod : (m % p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
      rw [if_pos hmod]
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hd
      have hqne : m / p ≠ 0 := fun h0 => hm (by rw [← hmul, h0, mul_zero])
      have hfac : m.factorization p = 1 + (m / p).factorization p := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul hp.ne_zero hqne, Finsupp.add_apply, hp.factorization_self]
      rw [hfac, padicValFuel_eq hp fuel (m / p) hqne (by omega)]
    · have hmod : (m % p == 0) = false := beq_false_of_ne (fun h => hd (Nat.dvd_of_mod_eq_zero h))
      rw [if_neg (by simp [hmod])]
      exact (Nat.factorization_eq_zero_of_not_dvd hd).symm

def smallP17 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

lemma mem_smallP17_prime {p : ℕ} (hp : p ∈ smallP17) : p.Prime ∧ p ≤ 61 ∧ p ≠ 2 := by
  have hall : smallP17.all (fun k => Nat.Prime k && k ≤ 61 && k != 2) = true := by decide
  have h := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma odd_prime_le_61_mem_smallP17 {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hle : p ≤ 61) :
    p ∈ smallP17 := by
  have hall : (List.range 62).all (fun k =>
      !(Nat.Prime k && k != 2) || k ∈ smallP17) = true := by decide
  have hk := List.all_eq_true.mp hall p (List.mem_range.mpr (by omega))
  have h1 : decide (Nat.Prime p) = true := decide_eq_true hp
  have h2 : (p != 2) = true := bne_iff_ne.mpr hodd
  simp [h1, h2] at hk
  exact hk

lemma odd_prime_gt_61_ge_67 {p : ℕ} (hp : p.Prime) (hgt : 61 < p) : 67 ≤ p := by
  by_contra hlt
  have hle : p ≤ 66 := by omega
  interval_cases p <;> exact absurd hp (by decide)

def extFast (n : ℕ) : ℕ :=
  let ps0 := smallP17.filter (fun p => n % p == 0)
  let prod0 := (ps0.map (fun p => p ^ padicValFuel 10 p n)).prod
  let qrem := n / prod0
  let ps := if qrem == 1 then ps0 else qrem :: ps0
  let a := fun p => if qrem != 1 && p == qrem then 1 else padicValFuel 10 p n
  let s := (ps.map a).sum
  let ord := s.factorial / (ps.map (fun p => (a p).factorial)).prod
  let crossC := fun p q =>
    ((List.range (a q)).map (fun i => padicValFuel 10 p (q ^ (i + 1) - 1))).sum
  let prod := (ps.map (fun p =>
    p ^ (((a p) ^ 3 - a p) / 6 +
      a p * ((ps.filter (· != p)).map (fun q => crossC p q)).sum))).prod
  ord * prod

lemma extFast_eq_extensions {n : ℕ} (hodd : Odd n) (hn_pos : 0 < n) (hn_lt : n < 19683)
    (hrem : n / ((smallP17.filter (fun p => n % p == 0)).map (fun p => p ^ padicValFuel 10 p n)).prod < 4489) :
    extFast n = extensions n := by
  classical
  set ps0 := smallP17.filter (fun p => n % p == 0)
  have hnd17 : smallP17.Nodup := by decide
  have hnd0 : ps0.Nodup := hnd17.filter _
  have hfac_lt10 : ∀ p, p.Prime → p ≠ 2 → n.factorization p < 10 := by
    intro p hp hne2
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpow : 3 ^ (n.factorization p) < 3 ^ 9 := calc
      3 ^ (n.factorization p) ≤ p ^ (n.factorization p) := Nat.pow_le_pow_left hp3 _
      _ ≤ n := Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n p)
      _ < 19683 := hn_lt
      _ = 3 ^ 9 := by decide
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hpow
    omega
  have hps0_eq : ∀ p ∈ ps0, padicValFuel 10 p n = n.factorization p := fun p hp => by
    have hpr := mem_smallP17_prime (List.mem_filter.mp hp).1
    exact padicValFuel_eq hpr.1 10 n hn_pos.ne' (hfac_lt10 p hpr.1 hpr.2.2)
  have hps0_fin : ps0.toFinset = n.primeFactors.filter (· ≤ 61) := by
    ext p
    simp only [ps0, List.mem_toFinset, List.mem_filter, beq_iff_eq, Finset.mem_filter,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp17, hmod⟩
      have hpr := mem_smallP17_prime hp17
      exact ⟨⟨hpr.1, Nat.dvd_of_mod_eq_zero hmod, hn_pos.ne'⟩, hpr.2.1⟩
    · rintro ⟨⟨hpr, hdvd, _⟩, hle⟩
      have hne2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ hdvd)
      exact ⟨odd_prime_le_61_mem_smallP17 hpr hne2 hle, Nat.mod_eq_zero_of_dvd hdvd⟩
  set prod0 := (ps0.map (fun p => p ^ padicValFuel 10 p n)).prod
  have hprod0_eq : prod0 = ∏ p ∈ n.primeFactors.filter (· ≤ 61), p ^ (n.factorization p) := by
    dsimp [prod0]
    rw [list_map_prod_eq_finset_prod hnd0, hps0_fin]
    exact Finset.prod_congr rfl fun p hp => by
      have hp0 : p ∈ ps0 := List.mem_toFinset.mp (hps0_fin.symm ▸ hp)
      rw [hps0_eq p hp0]
  have hprod0_dvd : prod0 ∣ n := by
    rw [hprod0_eq]
    exact (Finset.prod_dvd_prod_of_subset (n.primeFactors.filter (· ≤ 61)) n.primeFactors
      (fun p => p ^ (n.factorization p)) (Finset.filter_subset (· ≤ 61) n.primeFactors)).trans
      (dvd_of_eq (prod_primeFactors_pow_eq_self hn_pos.ne'))
  set qrem := n / prod0
  have hqrem_mul : prod0 * qrem = n := Nat.mul_div_cancel' hprod0_dvd
  have hqrem_pos : 0 < qrem := by
    rcases Nat.eq_zero_or_pos qrem with h0 | hpos
    · rw [h0, mul_zero] at hqrem_mul; omega
    · exact hpos
  have hqrem_eq : qrem = ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 61), p ^ (n.factorization p) := by
    have hsplit : (∏ p ∈ n.primeFactors.filter (· ≤ 61), p ^ (n.factorization p)) *
        (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 61), p ^ (n.factorization p)) = n := by
      rw [Finset.prod_filter_mul_prod_filter_not, prod_primeFactors_pow_eq_self hn_pos.ne']
    rw [← hprod0_eq] at hsplit
    have hp0_pos : 0 < prod0 := by
      rw [hprod0_eq]
      exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    exact Nat.eq_of_mul_eq_mul_left hp0_pos (hqrem_mul.trans hsplit.symm)
  -- Every prime factor of qrem is ≥ 67; since qrem < 4489 = 67^2, either qrem = 1 or qrem is prime ≥ 67
  have hqrem_large : ∀ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 61), 67 ≤ p := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    have hgt : 61 < p := by have := (Finset.mem_filter.mp hp).2; omega
    exact odd_prime_gt_61_ge_67 (Nat.prime_of_mem_primeFactors hpP) hgt
  set ps := if qrem == 1 then ps0 else qrem :: ps0
  set a := fun p => if qrem != 1 && p == qrem then 1 else padicValFuel 10 p n
  have hps_nd : ps.Nodup := by
    dsimp [ps]; split_ifs with h1
    · exact hnd0
    · rw [List.nodup_cons]
      refine ⟨?_, hnd0⟩
      intro hmem
      have hle61 := (mem_smallP17_prime (List.mem_filter.mp hmem).1).2.1
      have hne1 : qrem ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
      have hne_em : (n.primeFactors.filter (fun p => ¬ p ≤ 61)).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hqrem_eq
        simp at hqrem_eq; exact hne1 hqrem_eq
      obtain ⟨r, hr⟩ := hne_em
      have hr67 : 67 ≤ r := hqrem_large r hr
      have hr_dvd : r ∣ qrem := by
        rw [hqrem_eq]
        have hr_pos : 1 ≤ n.factorization r :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hr).1)
        exact (dvd_pow_self r (by omega)).trans (Finset.dvd_prod_of_mem _ hr)
      have := Nat.le_of_dvd hqrem_pos hr_dvd
      omega
  have hps_fin : ps.toFinset = n.primeFactors := by
    by_cases h1 : qrem = 1
    · have hbe : (qrem == 1) = true := beq_iff_eq.mpr h1
      dsimp [ps]; rw [if_pos hbe, hps0_fin]
      ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hp
      by_contra hgt
      have hr : p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 61) := Finset.mem_filter.mpr ⟨hp, hgt⟩
      have hr67 := hqrem_large p hr
      have hr_pos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hdvd : p ∣ qrem := by
        rw [hqrem_eq]; exact (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hr)
      have := Nat.le_of_dvd hqrem_pos hdvd
      omega
    · have hbe : (qrem == 1) = false := beq_false_of_ne h1
      have hne_em : (n.primeFactors.filter (fun p => ¬ p ≤ 61)).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hqrem_eq
        simp at hqrem_eq; exact h1 hqrem_eq
      obtain ⟨r, hr⟩ := hne_em
      have hr67 := hqrem_large r hr
      have hr_pos : 1 ≤ n.factorization r :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hr).1)
      have hr_eq1 : n.factorization r = 1 := by
        by_contra hne
        have hr2 : 2 ≤ n.factorization r := by omega
        have h4489 : 4489 ≤ qrem := by
          have hdvd : r ^ 2 ∣ qrem := by
            rw [hqrem_eq]
            exact (Nat.pow_dvd_pow r hr2).trans (Finset.dvd_prod_of_mem _ hr)
          calc 4489 = 67 ^ 2 := by decide
            _ ≤ r ^ 2 := Nat.pow_le_pow_left hr67 2
            _ ≤ qrem := Nat.le_of_dvd hqrem_pos hdvd
        omega
      have hsing : n.primeFactors.filter (fun p => ¬ p ≤ 61) = {r} := by
        ext p; simp only [Finset.mem_singleton]
        constructor
        · intro hp; by_contra hne
          have hp67 := hqrem_large p hp
          have hp_pos : 1 ≤ n.factorization p :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hp).1)
          have hsub : ({r, p} : Finset ℕ) ⊆ n.primeFactors.filter (fun p => ¬ p ≤ 61) := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hr
            · rw [Finset.mem_singleton.mp hx]; exact hp
          have hdvd : r * p ∣ qrem := by
            rw [hqrem_eq]
            have h1' : r * p ∣ ∏ x ∈ ({r, p} : Finset ℕ), x ^ (n.factorization x) := by
              rw [Finset.prod_pair (Ne.symm hne)]
              exact Nat.mul_dvd_mul (dvd_pow_self r (by omega)) (dvd_pow_self p (by omega))
            exact h1'.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
          have h4489 : 4489 ≤ r * p := by nlinarith
          have := Nat.le_of_dvd hqrem_pos hdvd
          omega
        · rintro rfl; exact hr
      have hq_eq_r : qrem = r := by
        rw [hqrem_eq, hsing, Finset.prod_singleton, hr_eq1, pow_one]
      dsimp [ps]; rw [if_neg (by simp [hbe]), List.toFinset_cons, hps0_fin, hq_eq_r]
      ext p; simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hp, _⟩)
        · exact (Finset.mem_filter.mp hr).1
        · exact hp
      · intro hp
        by_cases hle : p ≤ 61
        · exact Or.inr ⟨hp, hle⟩
        · have : p ∈ ({r} : Finset ℕ) := hsing ▸ Finset.mem_filter.mpr ⟨hp, hle⟩
          exact Or.inl (Finset.mem_singleton.mp this)
  have ha_eq : ∀ p ∈ n.primeFactors, a p = n.factorization p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
    dsimp [a]
    by_cases hc : (qrem != 1 && p == qrem) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
      rcases hc with ⟨hne1, rfl⟩
      have hgt61 : ¬ qrem ≤ 61 := by
        intro hle
        have hmem : qrem ∈ n.primeFactors.filter (· ≤ 61) := Finset.mem_filter.mpr ⟨hp, hle⟩
        have hq_not_dvd : ¬ qrem ∣ qrem → False := fun h => h dvd_rfl
        have hnot_mem : qrem ∉ n.primeFactors.filter (fun p => ¬ p ≤ 61) := by simp [hle]
        have hcop : Nat.Coprime qrem prod0 := by
          rw [hprod0_eq]
          apply Nat.Coprime.prod_right
          intro r hr
          have := (Finset.mem_filter.mp hr).2
          -- qrem > 61 because qrem = prod of primes > 61
          exfalso
          have hne_em : (n.primeFactors.filter (fun p => ¬ p ≤ 61)).Nonempty := by
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hqrem_eq
            simp at hqrem_eq; exact hne1 hqrem_eq
          obtain ⟨s, hs⟩ := hne_em
          have hs67 := hqrem_large s hs
          have hs_pos : 1 ≤ n.factorization s :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hs).1)
          have hdvd : s ∣ qrem := by
            rw [hqrem_eq]; exact (dvd_pow_self s (by omega)).trans (Finset.dvd_prod_of_mem _ hs)
          have := Nat.le_of_dvd hqrem_pos hdvd
          omega
        exact False.elim (by
          have hdvd : qrem ∣ prod0 := by
            rw [hprod0_eq]
            have h1 : 1 ≤ n.factorization qrem := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
            exact (dvd_pow_self qrem (by omega)).trans (Finset.dvd_prod_of_mem _ hmem)
          have : qrem ∣ Nat.gcd qrem prod0 := Nat.dvd_gcd dvd_rfl hdvd
          rw [hcop.gcd_eq_one, Nat.dvd_one] at this; exact hne1 this)
      have hq_pos : 1 ≤ n.factorization qrem := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      by_contra hne
      have h2 : 2 ≤ n.factorization qrem := by omega
      have h67 : 67 ≤ qrem := odd_prime_gt_61_ge_67 hpr (by omega)
      have hdvd : qrem ^ 2 ∣ qrem := by
        have hmem : qrem ∈ n.primeFactors.filter (fun p => ¬ p ≤ 61) := Finset.mem_filter.mpr ⟨hp, hgt61⟩
        have h1 : qrem ^ 2 ∣ ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 61), p ^ (n.factorization p) :=
          (Nat.pow_dvd_pow qrem h2).trans (Finset.dvd_prod_of_mem (fun p => p ^ (n.factorization p)) hmem)
        rwa [← hqrem_eq] at h1
      have : 4489 ≤ qrem := calc
        4489 = 67 ^ 2 := by decide
        _ ≤ qrem ^ 2 := Nat.pow_le_pow_left h67 2
        _ ≤ qrem := Nat.le_of_dvd hqrem_pos hdvd
      omega
    · rw [if_neg hc]
      exact padicValFuel_eq hpr 10 n hn_pos.ne' (hfac_lt10 p hpr hne2)
  have hcross_eq : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors,
      ((List.range (a q)).map (fun i => padicValFuel 10 p (q ^ (i + 1) - 1))).sum = cross n p q := by
    intro p hp q hq
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hqr := Nat.prime_of_mem_primeFactors hq
    have hp_ne2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    rw [ha_eq q hq]
    unfold cross
    rw [list_map_sum_eq_finset_sum List.nodup_range]
    have hfin_r : (List.range (n.factorization q)).toFinset = Finset.range (n.factorization q) := by
      ext x; simp
    rw [hfin_r]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_lt : i + 1 ≤ n.factorization q := by have := Finset.mem_range.mp hi; omega
    have hqpow_le : q ^ (i + 1) ≤ n :=
      (Nat.le_of_dvd hn_pos ((Nat.pow_dvd_pow q hi_lt).trans (Nat.ordProj_dvd n q)))
    have hM_pos : 0 < q ^ (i + 1) - 1 := by
      have : 2 ≤ q ^ (i + 1) := le_trans hqr.two_le (Nat.le_self_pow (by omega) q)
      omega
    have hM_lt10 : (q ^ (i + 1) - 1).factorization p < 10 := by
      have hpow : 3 ^ ((q ^ (i + 1) - 1).factorization p) < 3 ^ 9 := calc
        3 ^ ((q ^ (i + 1) - 1).factorization p) ≤ p ^ ((q ^ (i + 1) - 1).factorization p) :=
          Nat.pow_le_pow_left hp3 _
        _ ≤ q ^ (i + 1) - 1 := Nat.le_of_dvd hM_pos (Nat.ordProj_dvd _ p)
        _ ≤ n := (Nat.sub_le _ _).trans hqpow_le
        _ < 19683 := hn_lt
        _ = 3 ^ 9 := by decide
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hpow
      omega
    exact padicValFuel_eq hpr 10 (q ^ (i + 1) - 1) hM_pos.ne' hM_lt10
  unfold extFast extensions orders primeProd
  dsimp only [ps0, prod0, qrem, ps, a] at *
  congr 1
  · congr 1
    · congr 1
      rw [list_map_sum_eq_finset_sum hps_nd, hps_fin]
      exact Finset.sum_congr rfl fun p hp => ha_eq p hp
    · rw [list_map_prod_eq_finset_prod hps_nd, hps_fin]
      exact Finset.prod_congr rfl fun p hp => by rw [ha_eq p hp]
  · rw [list_map_prod_eq_finset_prod hps_nd, hps_fin]
    apply Finset.prod_congr rfl
    intro p hp
    have hfil_nd : (ps.filter (· != p)).Nodup := hps_nd.filter _
    have hfil_fin : (ps.filter (· != p)).toFinset = n.primeFactors.erase p := by
      ext q
      simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne, Finset.mem_erase, ← hps_fin]
      tauto
    have hinner :
        ((ps.filter (· != p)).map (fun q =>
          ((List.range (a q)).map (fun i => padicValFuel 10 p (q ^ (i + 1) - 1))).sum)).sum =
        ∑ q ∈ n.primeFactors.erase p, cross n p q := by
      rw [list_map_sum_eq_finset_sum hfil_nd, hfil_fin]
      exact Finset.sum_congr rfl fun q hq =>
        hcross_eq p hp q (Finset.mem_of_mem_erase hq)
    rw [ha_eq p hp, hinner]

set_option maxRecDepth 8192 in
lemma case_m_11 {n : ℕ} (hodd : Odd n) (hcomp : ¬ n.Prime)
    (hlo : 2 ^ 10 < n) (hhi : n < 2 ^ 11) : upper n 11 ≤ lower 11 := by
  have hcheck : (List.range 512).all (fun k =>
      extFast (1025 + 2 * k) ≤ 2 ^ 47) = true := by decide +kernel
  have hk_lt : (n - 1025) / 2 < 512 := by omega
  have hx_eq : 1025 + 2 * ((n - 1025) / 2) = n := by
    obtain ⟨t, ht⟩ := hodd; omega
  have h := List.all_eq_true.mp hcheck ((n - 1025) / 2) (List.mem_range.mpr hk_lt)
  simp only [hx_eq, decide_eq_true_eq] at h
  have hrem : n / ((smallP17.filter (fun p => n % p == 0)).map (fun p => p ^ padicValFuel 10 p n)).prod < 4489 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [extFast_eq_extensions hodd (by omega) (by omega) hrem] at h
  exact (upper_le_extensions (by decide)).trans (h.trans (two_pow_le_lower (by decide : 47 ≤ lowerExp 11)))

set_option maxRecDepth 16384 in
lemma case_m_12 {n : ℕ} (hodd : Odd n) (hcomp : ¬ n.Prime)
    (hlo : 2 ^ 11 < n) (hhi : n < 2 ^ 12) : upper n 12 ≤ lower 12 := by
  have hcheck : (List.range 1024).all (fun k =>
      let x := 2049 + 2 * k
      x == 2187 || extFast x ≤ 2 ^ 66) = true := by decide +kernel
  by_cases h37 : n = 2187
  · subst h37
    have hfac : (2187 : ℕ).factorization 3 = 7 := by
      have : (2187 : ℕ) = 3 ^ 7 := by decide
      rw [this, Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same]
    unfold upper
    rw [if_neg (by decide), if_pos ⟨by rw [hfac]; decide, by omega⟩]
    have hc : 9310 * 3 ^ (∑ j ∈ Finset.Ico 7 7, j * (j + 1) / 2) ≤ 2 ^ 66 := by decide
    rw [hfac]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (hc.trans (two_pow_le_lower (by decide : 66 ≤ lowerExp 12))))
  · have hk_lt : (n - 2049) / 2 < 1024 := by omega
    have hx_eq : 2049 + 2 * ((n - 2049) / 2) = n := by
      obtain ⟨t, ht⟩ := hodd; omega
    have h := List.all_eq_true.mp hcheck ((n - 2049) / 2) (List.mem_range.mpr hk_lt)
    simp only [hx_eq, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hle : extFast n ≤ 2 ^ 66 := h.resolve_left h37
    have hrem : n / ((smallP17.filter (fun p => n % p == 0)).map (fun p => p ^ padicValFuel 10 p n)).prod < 4489 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [extFast_eq_extensions hodd (by omega) (by omega) hrem] at hle
    exact (upper_le_extensions (by decide)).trans (hle.trans (two_pow_le_lower (by decide : 66 ≤ lowerExp 12)))

/-! ### Part 7: Pure powers `n = 3 ^ b` for `13 ≤ m ≤ 61` -/

/-- Closed-form lower bound on `lowerExp m` using `d = 2 * m / 3` (no `Finset.sup` in kernel). -/
def leFast (m : ℕ) : ℕ :=
  let d := 2 * m / 3
  let r := m - d
  r * (d * (d + 1) / 2 - r) - d ^ 2

lemma leFast_le_lowerExp (m : ℕ) : leFast m ≤ lowerExp m :=
  term_le_lowerExp (by omega : 2 * m / 3 ≤ m)

lemma case_pure_three {n m : ℕ} (hm13 : 13 ≤ m) (hm61 : m ≤ 61)
    (hlo : 2 ^ (m - 1) < n) (hhi : n < 2 ^ m)
    (h3 : n = 3 ^ (n.factorization 3)) :
    upper n m ≤ lower m := by
  set b := n.factorization 3
  have hb7 : 7 ≤ b := by
    by_contra hlt
    have hle6 : b ≤ 6 := by omega
    have h1 : n ≤ 3 ^ 6 := h3 ▸ Nat.pow_le_pow_right (by decide) hle6
    have h2 : 2 ^ 12 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hb38 : b ≤ 38 := by
    by_contra hgt
    have h39 : 39 ≤ b := by omega
    have h1 : 3 ^ 39 ≤ n := h3 ▸ Nat.pow_le_pow_right (by decide) h39
    have h2 : n < 2 ^ 61 := lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) hm61)
    have h39_61 : 2 ^ 61 < 3 ^ 39 := by decide
    omega
  have hcheck : (List.range 49).all (fun i =>
      let mm := 13 + i
      let le := leFast mm
      (List.range 32).all (fun j =>
        let bb := 7 + j
        !(2 ^ (mm - 1) < 3 ^ bb && 3 ^ bb < 2 ^ mm) ||
        (14 * 41 + 65 * ((List.range bb).filter (7 ≤ ·) |>.map (fun x => x * (x + 1) / 2)).sum ≤ 41 * le) ||
        (6 * 41 + 65 * (bb * (bb / 2) * (bb - bb / 2) / 2) ≤ 41 * le))) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hcheck (m - 13) (List.mem_range.mpr (by omega))
  simp only [show 13 + (m - 13) = m by omega] at h1
  have h2 := List.all_eq_true.mp h1 (b - 7) (List.mem_range.mpr (by omega))
  simp only [show 7 + (b - 7) = b by omega, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq] at h2
  have hcond : 2 ^ (m - 1) < 3 ^ b ∧ 3 ^ b < 2 ^ m := ⟨h3 ▸ hlo, h3 ▸ hhi⟩
  have hdisj :
      14 * 41 + 65 * ((List.range b).filter (7 ≤ ·) |>.map (fun x => x * (x + 1) / 2)).sum ≤ 41 * leFast m ∨
      6 * 41 + 65 * (b * (b / 2) * (b - b / 2) / 2) ≤ 41 * leFast m := by
    rcases h2 with (hnot | hcent) | hfr
    · rcases hnot with h1 | h2
      · exact False.elim (h1 hcond.1)
      · exact False.elim (h2 hcond.2)
    · exact Or.inl hcent
    · exact Or.inr hfr
  unfold upper
  rw [if_neg (by omega), if_pos ⟨h3, hb7⟩]
  have h3_41 : 3 ^ 41 < 2 ^ 65 := by decide
  rcases hdisj with hcent | hfr
  · have hsum_eq : ∑ j ∈ Finset.Ico 7 b, j * (j + 1) / 2 =
        ((List.range b).filter (7 ≤ ·) |>.map (fun x => x * (x + 1) / 2)).sum := by
      rw [list_map_sum_eq_finset_sum (List.nodup_range.filter _)]
      congr 1
      ext x
      simp only [Finset.mem_Ico, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      omega
    set S := ∑ j ∈ Finset.Ico 7 b, j * (j + 1) / 2
    have h9310 : 9310 ≤ 2 ^ 14 := by decide
    have hpow : (9310 * 3 ^ S) ^ 41 ≤ (2 ^ leFast m) ^ 41 := calc
      (9310 * 3 ^ S) ^ 41 ≤ (2 ^ 14 * 3 ^ S) ^ 41 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h9310) 41
      _ = 2 ^ (14 * 41) * (3 ^ 41) ^ S := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm S 41]
      _ ≤ 2 ^ (14 * 41) * (2 ^ 65) ^ S := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3_41.le S)
      _ = 2 ^ (14 * 41 + 65 * S) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (41 * leFast m) := Nat.pow_le_pow_right (by decide) (hsum_eq ▸ hcent)
      _ = (2 ^ leFast m) ^ 41 := by rw [← pow_mul, Nat.mul_comm]
    have hle := (Nat.pow_le_pow_iff_left (by decide : 41 ≠ 0)).mp hpow
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (hle.trans (two_pow_le_lower (leFast_le_lowerExp m))))
  · set M := b * (b / 2) * (b - b / 2) / 2
    have hterm_le : ∀ d ∈ Finset.Ico 2 b, b * d * (b - d) / 2 ≤ M := by
      intro d hd
      have hdb : d < b := (Finset.mem_Ico.mp hd).2
      apply Nat.div_le_div_right
      have hprod : d * (b - d) ≤ (b / 2) * (b - b / 2) := by
        have h1 : 4 * (d * (b - d)) ≤ b * b := by
          zify [le_of_lt hdb]
          nlinarith [sq_nonneg (2 * (d : ℤ) - (b : ℤ))]
        have h2 : (b / 2) * (b - b / 2) = (b * b) / 4 := by
          rcases Nat.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk]
            have : (k + k) / 2 = k := by omega
            rw [this, show k + k - k = k by omega, show (k + k) * (k + k) = 4 * (k * k) by ring,
              Nat.mul_div_cancel_left _ (by decide)]
          · rw [hk]
            have : (2 * k + 1) / 2 = k := by omega
            rw [this, show 2 * k + 1 - k = k + 1 by omega,
              show (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 by ring]
            omega
        omega
      calc b * d * (b - d) = b * (d * (b - d)) := by ring
        _ ≤ b * ((b / 2) * (b - b / 2)) := Nat.mul_le_mul_left b hprod
        _ = b * (b / 2) * (b - b / 2) := by ring
    have hfr_le : 2 + ∑ d ∈ Finset.Ico 2 b, 3 ^ (b * d * (b - d) / 2) ≤ 2 ^ 6 * 3 ^ M := by
      have hsum : ∑ d ∈ Finset.Ico 2 b, 3 ^ (b * d * (b - d) / 2) ≤ (b - 2) * 3 ^ M := calc
        ∑ d ∈ Finset.Ico 2 b, 3 ^ (b * d * (b - d) / 2)
            ≤ ∑ _d ∈ Finset.Ico 2 b, 3 ^ M :=
              Finset.sum_le_sum fun d hd => Nat.pow_le_pow_right (by decide) (hterm_le d hd)
        _ = (b - 2) * 3 ^ M := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      have h2_le : 2 ≤ 2 * 3 ^ M := Nat.le_mul_of_pos_right 2 (pow_pos (by decide) M)
      have hb_le : b ≤ 2 ^ 6 := by omega
      calc 2 + ∑ d ∈ Finset.Ico 2 b, 3 ^ (b * d * (b - d) / 2)
          ≤ 2 * 3 ^ M + (b - 2) * 3 ^ M := Nat.add_le_add h2_le hsum
        _ = b * 3 ^ M := by rw [← add_mul, show 2 + (b - 2) = b by omega]
        _ ≤ 2 ^ 6 * 3 ^ M := Nat.mul_le_mul_right _ hb_le
    have hpow : (2 + ∑ d ∈ Finset.Ico 2 b, 3 ^ (b * d * (b - d) / 2)) ^ 41 ≤ (2 ^ leFast m) ^ 41 := calc
      (2 + ∑ d ∈ Finset.Ico 2 b, 3 ^ (b * d * (b - d) / 2)) ^ 41
          ≤ (2 ^ 6 * 3 ^ M) ^ 41 := Nat.pow_le_pow_left hfr_le 41
      _ = 2 ^ (6 * 41) * (3 ^ 41) ^ M := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm M 41]
      _ ≤ 2 ^ (6 * 41) * (2 ^ 65) ^ M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3_41.le M)
      _ = 2 ^ (6 * 41 + 65 * M) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (41 * leFast m) := Nat.pow_le_pow_right (by decide) hfr
      _ = (2 ^ leFast m) ^ 41 := by rw [← pow_mul, Nat.mul_comm]
    have hle := (Nat.pow_le_pow_iff_left (by decide : 41 ≠ 0)).mp hpow
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (hle.trans (two_pow_le_lower (leFast_le_lowerExp m))))

/-! ### Part 8: Sharp `(a, t)` bound for non-`3^b` in `13 ≤ m ≤ 61` -/

/-- For any prime `q ≥ 5`, `ord_q(3) ≥ 3`, giving `cross n q 3 * log q ≤ (a*(a/3+1)/2)*log 3 - (a/3)*log 2`. -/
lemma cross_prime_three_le {n q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    (cross n q 3 : ℝ) * Real.log q ≤
      if 3 ≤ n.factorization 3 then
        ((n.factorization 3 : ℝ) * ((n.factorization 3 / 3 : ℕ) + 1) / 2) * Real.log 3 -
          ((n.factorization 3 / 3 : ℕ) : ℝ) * Real.log 2
      else 0 := by
  set a := n.factorization 3
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have h3_ne0 : (3 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h0
    have := Nat.le_of_dvd (by decide) hd; omega
  let d := orderOf (3 : ZMod q)
  have hd_pos : 0 < d := by
    have : Finite (ZMod q)ˣ := inferInstance
    have hunit : IsUnit (3 : ZMod q) := by
      have : Fact q.Prime := ⟨hq⟩
      exact isUnit_iff_ne_zero.mpr h3_ne0
    obtain ⟨u, hu⟩ := hunit
    have hfin : IsOfFinOrder (3 : ZMod q) := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨orderOf u, orderOf_pos u, by
        rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]⟩
    exact hfin.orderOf_pos
  have hd_ge3 : 3 ≤ d := by
    by_contra hlt
    have hd12 : d = 1 ∨ d = 2 := by omega
    have hpow_d : (3 : ZMod q) ^ d = 1 := pow_orderOf_eq_one (3 : ZMod q)
    rcases hd12 with hd1 | hd2
    · have h1 : (3 : ZMod q) ^ 1 = 1 := by rwa [hd1] at hpow_d
      have h2 : ((2 : ℕ) : ZMod q) = 0 := by
        have : (3 : ZMod q) - 1 = 0 := sub_eq_zero.mpr (by simpa using h1)
        simpa [show (3 : ZMod q) - 1 = (2 : ZMod q) by ring] using this
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
      have := Nat.le_of_dvd (by decide) hdvd; omega
    · have h1 : (3 : ZMod q) ^ 2 = 1 := by rwa [hd2] at hpow_d
      have h2 : ((8 : ℕ) : ZMod q) = 0 := by
        have : (3 : ZMod q) ^ 2 - 1 = 0 := sub_eq_zero.mpr h1
        have h8 : (3 : ZMod q) ^ 2 - 1 = ((8 : ℕ) : ZMod q) := by norm_num
        rwa [h8] at this
      have hdvd : q ∣ 8 := (ZMod.natCast_eq_zero_iff 8 q).mp h2
      have hdvd2 : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 by exact hdvd)
      have := Nat.le_of_dvd (by decide) hdvd2; omega
  have hdvd_iff : ∀ k : ℕ, q ∣ 3 ^ k - 1 → d ∣ k := by
    intro k hk
    have h1 : ((3 ^ k - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hk
    have hle : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one] at h1
    have hpow : (3 : ZMod q) ^ k = 1 := sub_eq_zero.mp h1
    exact orderOf_dvd_of_pow_eq_one hpow
  have hterm_zero : ∀ i ∈ Finset.range a, ¬ d ∣ (i + 1) → (3 ^ (i + 1) - 1).factorization q = 0 := by
    intro i _ hnd
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    exact hnd (hdvd_iff (i + 1) hdvd)
  have hterm_le : ∀ i ∈ Finset.range a,
      (((3 ^ (i + 1) - 1).factorization q : ℕ) : ℝ) * Real.log q ≤
        ((i + 1 : ℕ) : ℝ) * Real.log 3 - Real.log 2 := by
    intro i _
    set M := 3 ^ (i + 1) - 1
    have hM_pos : 0 < M := by
      have : 1 < 3 ^ (i + 1) := lt_of_lt_of_le (by decide) (Nat.le_self_pow (by omega) 3)
      omega
    have hM_even : 2 ∣ M := by
      obtain ⟨t, ht⟩ := (by decide : Odd 3).pow (n := i + 1)
      exact ⟨t, by omega⟩
    have hcop : Nat.Coprime (q ^ (M.factorization q)) 2 :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr
        (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).pow_left _
    have hdvdM : q ^ (M.factorization q) ∣ M := Nat.ordProj_dvd M q
    have h2M : 2 * (M / 2) = M := Nat.mul_div_cancel' hM_even
    have hdvd2 : q ^ (M.factorization q) ∣ M / 2 :=
      hcop.dvd_of_dvd_mul_left (hdvdM.trans (dvd_of_eq h2M.symm))
    have hM2_pos : 0 < M / 2 := Nat.div_pos (Nat.le_of_dvd hM_pos hM_even) (by decide)
    have hnat : q ^ (M.factorization q) * 2 ≤ 3 ^ (i + 1) := calc
      q ^ (M.factorization q) * 2 ≤ (M / 2) * 2 := Nat.mul_le_mul_right 2 (Nat.le_of_dvd hM2_pos hdvd2)
      _ = M := Nat.div_mul_cancel hM_even
      _ ≤ 3 ^ (i + 1) := Nat.sub_le _ _
    have hreal : (q : ℝ) ^ (M.factorization q) * 2 ≤ (3 : ℝ) ^ (i + 1) := by exact_mod_cast hnat
    have hlog := Real.log_le_log (by positivity) hreal
    rw [Real.log_mul (pow_ne_zero _ (by exact_mod_cast hq.ne_zero)) (by norm_num),
      Real.log_pow, Real.log_pow] at hlog
    linarith
  split_ifs with ha3
  · set F := (Finset.range a).filter (fun i => d ∣ (i + 1))
    have hcross_eq : (cross n q 3 : ℝ) * Real.log q =
        ∑ i ∈ F, (((3 ^ (i + 1) - 1).factorization q : ℕ) : ℝ) * Real.log q := by
      unfold cross
      rw [Nat.cast_sum, Finset.sum_mul]
      exact (Finset.sum_filter_of_ne (s := Finset.range a) (p := fun i => d ∣ (i + 1))
        (f := fun i => (((3 ^ (i + 1) - 1).factorization q : ℕ) : ℝ) * Real.log q)
        (fun i hi hne => by by_contra hnd; exact hne (by simp [hterm_zero i hi hnd]))).symm
    rw [hcross_eq]
    have hF_le : ∑ i ∈ F, (((3 ^ (i + 1) - 1).factorization q : ℕ) : ℝ) * Real.log q ≤
        ∑ i ∈ F, (((i + 1 : ℕ) : ℝ) * Real.log 3 - Real.log 2) :=
      Finset.sum_le_sum fun i hi => hterm_le i (Finset.mem_filter.mp hi).1
    set k := a / d
    have hbij : ∑ i ∈ F, (((i + 1 : ℕ) : ℝ) * Real.log 3 - Real.log 2) =
        ∑ j ∈ Finset.range k, ((((j + 1) * d : ℕ) : ℝ) * Real.log 3 - Real.log 2) := by
      apply Finset.sum_bij (fun i _ => (i + 1) / d - 1)
      · intro i hi
        have hi1 : i < a := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hdvd : d ∣ i + 1 := (Finset.mem_filter.mp hi).2
        have hpos : 1 ≤ (i + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
        have hle : (i + 1) / d ≤ a / d := Nat.div_le_div_right (by omega)
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have hd1 : d ∣ i₁ + 1 := (Finset.mem_filter.mp hi₁).2
        have hd2 : d ∣ i₂ + 1 := (Finset.mem_filter.mp hi₂).2
        have hp1 : 1 ≤ (i₁ + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd1) hd_pos
        have hp2 : 1 ≤ (i₂ + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd2) hd_pos
        have hdiv : (i₁ + 1) / d = (i₂ + 1) / d := by omega
        have hm1 := Nat.div_mul_cancel hd1
        have hm2 := Nat.div_mul_cancel hd2
        have heq1 : i₁ + 1 = i₂ + 1 := by rw [← hm1, ← hm2, hdiv]
        omega
      · intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hle : (j + 1) * d ≤ a := calc
          (j + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
          _ ≤ a := Nat.div_mul_le_self a d
        have hpos : 1 ≤ (j + 1) * d := Nat.mul_pos (by omega) hd_pos
        refine ⟨(j + 1) * d - 1, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by rw [Nat.sub_add_cancel hpos]; exact dvd_mul_left d (j + 1)⟩
        · rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel _ hd_pos]; omega
      · intro i hi
        have hdvd : d ∣ i + 1 := (Finset.mem_filter.mp hi).2
        have hpos : 1 ≤ (i + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
        have hm : ((i + 1) / d - 1 + 1) * d = i + 1 := by
          rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel hdvd]
        rw [hm]
    rw [hbij] at hF_le
    have hsum_j :
        ∑ j ∈ Finset.range k, ((((j + 1) * d : ℕ) : ℝ) * Real.log 3 - Real.log 2) =
          (d : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) / 2) * Real.log 3 - (k : ℝ) * Real.log 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 1
      have h1 : ∀ j ∈ Finset.range k, (((j + 1) * d : ℕ) : ℝ) * Real.log 3 =
          ((j + 1 : ℕ) : ℝ) * ((d : ℝ) * Real.log 3) := fun j _ => by push_cast; ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      have htri : ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
        clear hF_le hbij h1 hcross_eq hterm_le hterm_zero
        induction k with
        | zero => simp
        | succ t iht => rw [Finset.sum_range_succ, iht]; push_cast; ring
      rw [htri]; ring
    rw [hsum_j] at hF_le
    have hkd_le : (d : ℝ) * (k : ℝ) ≤ (a : ℝ) := by
      have : d * k ≤ a := Nat.mul_div_le a d
      exact_mod_cast this
    have hk_le : (k : ℝ) ≤ ((a / 3 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_le_div_left hd_ge3 (by decide : 0 < 3)
    have hL3 := log3_lo
    have hL2 := log2_pos
    have ha3_r : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
    have hslope : 0 ≤ (a : ℝ) / 2 * Real.log 3 - Real.log 2 := by nlinarith
    have hfin : (d : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) / 2) * Real.log 3 - (k : ℝ) * Real.log 2 ≤
        ((a : ℝ) * (((a / 3 : ℕ) : ℝ) + 1) / 2) * Real.log 3 - ((a / 3 : ℕ) : ℝ) * Real.log 2 := by
      have h1 : (d : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) / 2) * Real.log 3 ≤
          (a : ℝ) * (((k : ℝ) + 1) / 2) * Real.log 3 := by
        have hpos : 0 ≤ ((k : ℝ) + 1) / 2 * Real.log 3 := by positivity
        nlinarith
      nlinarith
    exact hF_le.trans hfin
  · have hz : cross n q 3 = 0 := by
      unfold cross
      apply Finset.sum_eq_zero
      intro i hi
      have hlt : i + 1 < d := by have := Finset.mem_range.mp hi; omega
      exact hterm_zero i hi (Nat.not_dvd_of_pos_of_lt (by omega) hlt)
    rw [hz, Nat.cast_zero, zero_mul]

/-- Zero-recursion ceiling log₂ for `k ≤ 128`. -/
def ceilLog2Small (k : ℕ) : ℕ :=
  if k ≤ 1 then 0
  else if k ≤ 2 then 1
  else if k ≤ 4 then 2
  else if k ≤ 8 then 3
  else if k ≤ 16 then 4
  else if k ≤ 32 then 5
  else if k ≤ 64 then 6
  else 7

lemma le_two_pow_ceilLog2Small {k : ℕ} (hk : k ≤ 128) : k ≤ 2 ^ ceilLog2Small k := by
  unfold ceilLog2Small
  split_ifs <;> omega

def ordLogSum (a t : ℕ) : ℕ :=
  ((List.range t).map (fun j => ceilLog2Small (a + j + 1))).sum

lemma falling_fac_le_two_pow {a t : ℕ} (hat : a + t ≤ 128) :
    (a + t).factorial / a.factorial ≤ 2 ^ ordLogSum a t := by
  induction t with
  | zero => simp [ordLogSum, Nat.div_self (Nat.factorial_pos a)]
  | succ t ih =>
    have h1 : (a + (t + 1)).factorial = (a + t + 1) * (a + t).factorial := by
      rw [show a + (t + 1) = (a + t) + 1 by omega, Nat.factorial_succ]
    have hdvd : a.factorial ∣ (a + t).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right a t)
    have hdiv : (a + (t + 1)).factorial / a.factorial =
        (a + t + 1) * ((a + t).factorial / a.factorial) := by
      rw [h1, Nat.mul_div_assoc _ hdvd]
    have hsum : ordLogSum a (t + 1) = ordLogSum a t + ceilLog2Small (a + t + 1) := by
      unfold ordLogSum
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [hdiv, hsum, pow_add, Nat.mul_comm (2 ^ ordLogSum a t)]
    exact Nat.mul_le_mul (le_two_pow_ceilLog2Small (by omega)) (ih (by omega))

/-- Fast `S = 1000` zero-factorial upper bound on `1000 * log_2(extensions n)`. -/
def atBoundScaled (m a t : ℕ) : ℕ :=
  let y := 1000 * m - 1584 * a
  let ordTerm := 1000 * ordLogSum a t
  let diag3 := ((a ^ 3 - a) / 6) * 1586
  let cross3u := a * (((t + 1) * y + 1) / 2 - t * 1000)
  let cu3 := if 3 ≤ a then
      t * (((a * (a / 3 + 1)) * 1586 + 1) / 2 - (a / 3) * 1000)
    else 0
  let uint := if t == 1 then 0
    else if t == 2 then y
    else ((400 * y ^ 3) / (11094 * 1000 ^ 2) + 1) - t * 386
  ordTerm + diag3 + cross3u + cu3 + uint

set_option maxRecDepth 16384 in
lemma atBoundScaled_ok :
    (List.range 49).all (fun i =>
      let m := 13 + i
      let le := leFast m
      let amax := (10000 * m - 23214) / 15849
      (List.range (amax + 1)).all (fun a =>
        let tmax := (10000 * m - 15849 * a) / 23214
        (List.range tmax).all (fun j =>
          let t := j + 1
          if (a == 0 && t == 1) || (m == 14 && a == 7 && t == 1) then true
          else atBoundScaled m a t ≤ 1000 * le))) = true := by
  decide +kernel

lemma case_14_7_1 {n : ℕ} (hodd : Odd n) (hhi : n < 2 ^ 14)
    (ha : n.factorization 3 = 7)
    (ht : ∑ q ∈ (n / 3 ^ 7).primeFactors, (n / 3 ^ 7).factorization q = 1) :
    upper n 14 ≤ lower 14 := by
  have hdvd37 : 3 ^ 7 ∣ n := by
    rw [← ha]; exact Nat.ordProj_dvd n 3
  set u := n / 3 ^ 7
  have hnu : 3 ^ 7 * u = n := Nat.mul_div_cancel' hdvd37
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | hpos
    · rw [h0, mul_zero] at hnu
      rw [← hnu, Nat.factorization_zero] at ha
      simp at ha
    · exact hpos
  have hu_prime : u.Prime := by
    have hprod := prod_primeFactors_pow_eq_self hu_pos.ne'
    have hne : u.primeFactors.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.mp hem] at ht
      simp at ht
    obtain ⟨q, hq⟩ := hne
    have hq_pos : 1 ≤ u.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
    have hq_eq1 : u.factorization q = 1 := by
      have h1 : u.factorization q ≤ ∑ r ∈ u.primeFactors, u.factorization r :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq
      omega
    have hsing : u.primeFactors = {q} := by
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · intro hr
        by_contra hne'
        have hr_pos : 1 ≤ u.factorization r :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
        have hsub : ({q, r} : Finset ℕ) ⊆ u.primeFactors := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : u.factorization q + u.factorization r ≤ ∑ p ∈ u.primeFactors, u.factorization p := by
          calc u.factorization q + u.factorization r
              = ∑ p ∈ ({q, r} : Finset ℕ), u.factorization p := (Finset.sum_pair (Ne.symm hne')).symm
            _ ≤ ∑ p ∈ u.primeFactors, u.factorization p := Finset.sum_le_sum_of_subset hsub
        omega
      · rintro rfl; exact hq
    rw [hsing, Finset.prod_singleton, hq_eq1, pow_one] at hprod
    rw [← hprod]
    exact Nat.prime_of_mem_primeFactors hq
  have hu_ge5 : 5 ≤ u := by
    have h2 : 2 ≤ u := hu_prime.two_le
    have hne2 : u ≠ 2 := fun h => hodd.not_two_dvd_nat (hnu ▸ dvd_mul_of_dvd_right (h ▸ dvd_rfl) _)
    have hne3 : u ≠ 3 := by
      intro h
      have h38 : 3 ^ 8 = n := by rw [← hnu, h]; ring
      have : n.factorization 3 = 8 := by
        rw [← h38, Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same]
      omega
    have hne4 : u ≠ 4 := fun h => by rw [h] at hu_prime; exact absurd hu_prime (by decide)
    omega
  have hu_lt8 : u < 8 := by
    have : 2187 * u < 16384 := by
      have h1 : 3 ^ 7 * u < 2 ^ 14 := hnu.symm ▸ hhi
      norm_num at h1 ⊢
      exact h1
    omega
  have hu57 : u = 5 ∨ u = 7 := by
    interval_cases u
    · exact Or.inl rfl
    · exact absurd hu_prime (by decide)
    · exact Or.inr rfl
  rcases hu57 with hu5 | hu7
  · have hn_eq : n = 10935 := by rw [← hnu, hu5]; decide
    subst hn_eq
    have hle : extFast 10935 ≤ 2 ^ 119 := by decide +kernel
    rw [extFast_eq_extensions (by decide) (by decide) (by decide) (by decide)] at hle
    exact (upper_le_extensions (by decide)).trans (hle.trans (two_pow_le_lower (by decide : 119 ≤ lowerExp 14)))
  · have hn_eq : n = 15309 := by rw [← hnu, hu7]; decide
    subst hn_eq
    have hle : extFast 15309 ≤ 2 ^ 119 := by decide +kernel
    rw [extFast_eq_extensions (by decide) (by decide) (by decide) (by decide)] at hle
    exact (upper_le_extensions (by decide)).trans (hle.trans (two_pow_le_lower (by decide : 119 ≤ lowerExp 14)))

lemma scaled_bound_of_log_ineqs {m a t : ℕ} {logOrd logPP logU : ℝ}
    (hlogu_nn : 0 ≤ logU)
    (hlog_u_le_y : logU ≤ ((1000 * m - 1584 * a : ℕ) : ℝ) / 1000 * Real.log 2)
    (hlog_ord : logOrd ≤ (ordLogSum a t : ℝ) * Real.log 2)
    (hlog_pp : logPP ≤
        ((((a ^ 3 - a) / 6 : ℕ) : ℝ) * Real.log 3) +
        ((a : ℝ) * (((t : ℝ) + 1) / 2 * logU - (t : ℝ) * Real.log 2)) +
        ((t : ℝ) * (if 3 ≤ a then
            ((a : ℝ) * (((a / 3 : ℕ) : ℝ) + 1) / 2) * Real.log 3 - ((a / 3 : ℕ) : ℝ) * Real.log 2
          else 0)) +
        (if t = 1 then 0
         else if t = 2 then logU
         else logU ^ 3 / (6 * ((43 : ℝ) / 20 * Real.log 2) ^ 2) -
           (t : ℝ) * Real.log 5 / 6))
    (htable : atBoundScaled m a t ≤ 1000 * leFast m) :
    logOrd + logPP ≤ (leFast m : ℝ) * Real.log 2 := by
  set yNat := 1000 * m - 1584 * a
  have hL2 := log2_pos
  have hL3hi := log3_hi
  have hL5lo := log5_lo
  have h1586 : Real.log 3 ≤ (1586 : ℝ) / 1000 * Real.log 2 := by linarith
  have h2321 : (2321 : ℝ) / 1000 * Real.log 2 ≤ Real.log 5 := by linarith
  have ht_ord : logOrd ≤
      ((1000 * ordLogSum a t : ℕ) : ℝ) / 1000 * Real.log 2 := by
    push_cast; linarith
  have ht_diag3 : ((((a ^ 3 - a) / 6 : ℕ) : ℝ) * Real.log 3) ≤
      ((((a ^ 3 - a) / 6 * 1586 : ℕ) : ℝ) / 1000) * Real.log 2 := by
    push_cast
    have hnn : (0 : ℝ) ≤ (((a ^ 3 - a) / 6 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have ht_c3u : (a : ℝ) * (((t : ℝ) + 1) / 2 * logU - (t : ℝ) * Real.log 2) ≤
      (((a * (((t + 1) * yNat + 1) / 2 - t * 1000) : ℕ) : ℝ) / 1000) * Real.log 2 := by
    have hsub1 : ((t : ℝ) + 1) / 2 * logU - (t : ℝ) * Real.log 2 ≤
        ((((t + 1) * yNat + 1) / 2 - t * 1000 : ℕ) : ℝ) / 1000 * Real.log 2 := by
      have hdiv : ((t + 1 : ℕ) : ℝ) * (yNat : ℝ) / 2 ≤ ((((t + 1) * yNat + 1) / 2 : ℕ) : ℝ) := by
        have hnat : (t + 1) * yNat ≤ 2 * (((t + 1) * yNat + 1) / 2) := by omega
        have hr : (((t + 1) * yNat : ℕ) : ℝ) ≤ 2 * ((((t + 1) * yNat + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hr ⊢; linarith
      have hle_sub : ((((t + 1) * yNat + 1) / 2 : ℕ) : ℝ) - ((t * 1000 : ℕ) : ℝ) ≤
          (((((t + 1) * yNat + 1) / 2 - t * 1000 : ℕ) : ℝ)) := by
        by_cases hcmp : t * 1000 ≤ ((t + 1) * yNat + 1) / 2
        · rw [Nat.cast_sub hcmp]
        · have h0 : ((t + 1) * yNat + 1) / 2 - t * 1000 = 0 := by omega
          rw [h0, Nat.cast_zero]
          have : ((((t + 1) * yNat + 1) / 2 : ℕ) : ℝ) ≤ ((t * 1000 : ℕ) : ℝ) := by
            exact_mod_cast (show ((t + 1) * yNat + 1) / 2 ≤ t * 1000 by omega)
          linarith
      have hlog_step : ((t : ℝ) + 1) / 2 * logU ≤
          ((((t + 1) * yNat + 1) / 2 : ℕ) : ℝ) / 1000 * Real.log 2 := by
        have h1 := mul_le_mul_of_nonneg_left hlog_u_le_y (show 0 ≤ ((t : ℝ) + 1) / 2 by positivity)
        push_cast at hdiv
        nlinarith only [h1, hdiv, hL2]
      push_cast at hle_sub
      nlinarith only [hlog_step, hle_sub, hL2]
    rw [Nat.cast_mul]
    have h2 := mul_le_mul_of_nonneg_left hsub1 (Nat.cast_nonneg a)
    linarith
  have ht_cu3 :
      (t : ℝ) * (if 3 ≤ a then
        ((a : ℝ) * (((a / 3 : ℕ) : ℝ) + 1) / 2) * Real.log 3 - ((a / 3 : ℕ) : ℝ) * Real.log 2
      else 0) ≤
      (((if 3 ≤ a then t * (((a * (a / 3 + 1)) * 1586 + 1) / 2 - (a / 3) * 1000) else 0 : ℕ) : ℝ) / 1000) * Real.log 2 := by
    split_ifs with ha3
    · have hdiv : ((a * (a / 3 + 1) : ℕ) : ℝ) * 1586 / 2 ≤
          ((((a * (a / 3 + 1)) * 1586 + 1) / 2 : ℕ) : ℝ) := by
        have hnat : (a * (a / 3 + 1)) * 1586 ≤ 2 * (((a * (a / 3 + 1)) * 1586 + 1) / 2) := by omega
        have hr : ((((a * (a / 3 + 1)) * 1586 : ℕ) : ℝ)) ≤
            2 * ((((a * (a / 3 + 1)) * 1586 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hr ⊢; linarith
      have hle_sub :
          ((((a * (a / 3 + 1)) * 1586 + 1) / 2 : ℕ) : ℝ) - (((a / 3) * 1000 : ℕ) : ℝ) ≤
            (((((a * (a / 3 + 1)) * 1586 + 1) / 2 - (a / 3) * 1000 : ℕ) : ℝ)) := by
        by_cases hcmp : (a / 3) * 1000 ≤ ((a * (a / 3 + 1)) * 1586 + 1) / 2
        · rw [Nat.cast_sub hcmp]
        · have h0 : ((a * (a / 3 + 1)) * 1586 + 1) / 2 - (a / 3) * 1000 = 0 := by omega
          rw [h0, Nat.cast_zero]
          have : ((((a * (a / 3 + 1)) * 1586 + 1) / 2 : ℕ) : ℝ) ≤ (((a / 3) * 1000 : ℕ) : ℝ) := by
            exact_mod_cast (show ((a * (a / 3 + 1)) * 1586 + 1) / 2 ≤ (a / 3) * 1000 by omega)
          linarith
      have h1 : ((a : ℝ) * (((a / 3 : ℕ) : ℝ) + 1) / 2) * Real.log 3 - ((a / 3 : ℕ) : ℝ) * Real.log 2 ≤
          (((((a * (a / 3 + 1)) * 1586 + 1) / 2 - (a / 3) * 1000 : ℕ) : ℝ) / 1000) * Real.log 2 := by
        have hnn : 0 ≤ (a : ℝ) * (((a / 3 : ℕ) : ℝ) + 1) / 2 := by positivity
        push_cast at hdiv hle_sub
        nlinarith only [h1586, hdiv, hle_sub, hL2, hnn]
      rw [Nat.cast_mul]
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg t)
      linarith
    · simp
  have ht_uint :
      (if t = 1 then (0 : ℝ)
       else if t = 2 then logU
       else logU ^ 3 / (6 * ((43 : ℝ) / 20 * Real.log 2) ^ 2) -
         (t : ℝ) * Real.log 5 / 6) ≤
      (((if t == 1 then 0 else if t == 2 then yNat
         else ((400 * yNat ^ 3) / (11094 * 1000 ^ 2) + 1) - t * 386 : ℕ) : ℝ) / 1000) * Real.log 2 := by
    by_cases ht1 : t = 1
    · simp [ht1]
    · by_cases ht2 : t = 2
      · simp [ht1, ht2]; exact hlog_u_le_y
      · have hb1 : (t == 1) = false := beq_eq_false_iff_ne.mpr ht1
        have hb2 : (t == 2) = false := beq_eq_false_iff_ne.mpr ht2
        simp only [ht1, ht2, hb1, hb2, ↓reduceIte, Bool.false_eq_true]
        have hcub : logU ^ 3 / (6 * ((43 : ℝ) / 20 * Real.log 2) ^ 2) ≤
            (((400 * yNat ^ 3) / (11094 * 1000 ^ 2) + 1 : ℕ) : ℝ) / 1000 * Real.log 2 := by
          have h1 : logU ^ 3 ≤ ((yNat : ℝ) / 1000 * Real.log 2) ^ 3 :=
            pow_le_pow_left₀ hlogu_nn hlog_u_le_y 3
          have h2 : ((yNat : ℝ) / 1000 * Real.log 2) ^ 3 / (6 * ((43 : ℝ) / 20 * Real.log 2) ^ 2) =
              (400 * (yNat : ℝ) ^ 3) / (11094 * (1000 : ℝ) ^ 2) / 1000 * Real.log 2 := by
            field_simp [hL2.ne']
            ring
          have h3 : (400 * (yNat : ℝ) ^ 3) / (11094 * (1000 : ℝ) ^ 2) ≤
              (((400 * yNat ^ 3) / (11094 * 1000 ^ 2) + 1 : ℕ) : ℝ) := by
            have hnat : 400 * yNat ^ 3 ≤ (11094 * 1000 ^ 2) * ((400 * yNat ^ 3) / (11094 * 1000 ^ 2) + 1) := by
              have hdm := Nat.div_add_mod (400 * yNat ^ 3) (11094 * 1000 ^ 2)
              have hml := Nat.mod_lt (400 * yNat ^ 3) (by decide : 0 < 11094 * 1000 ^ 2)
              omega
            have hr : (400 * (yNat : ℝ) ^ 3) ≤
                (11094 * (1000 : ℝ) ^ 2) * (((400 * yNat ^ 3) / (11094 * 1000 ^ 2) + 1 : ℕ) : ℝ) := by
              exact_mod_cast hnat
            rw [div_le_iff₀ (by positivity)]
            linarith
          have h4 : logU ^ 3 / (6 * ((43 : ℝ) / 20 * Real.log 2) ^ 2) ≤
              (400 * (yNat : ℝ) ^ 3) / (11094 * (1000 : ℝ) ^ 2) / 1000 * Real.log 2 :=
            h2 ▸ div_le_div_of_nonneg_right h1 (by positivity)
          nlinarith only [h3, h4, hL2]
        have hsub_t : ((t * 386 : ℕ) : ℝ) / 1000 * Real.log 2 ≤ (t : ℝ) * Real.log 5 / 6 := by
          have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
          push_cast; nlinarith only [h2321, ht_nn, hL2]
        have hle_sub :
            ((((400 * yNat ^ 3) / (11094 * 1000 ^ 2) + 1 : ℕ) : ℝ)) - ((t * 386 : ℕ) : ℝ) ≤
              ((((400 * yNat ^ 3) / (11094 * 1000 ^ 2) + 1) - t * 386 : ℕ) : ℝ) := by
          by_cases hcmp : t * 386 ≤ (400 * yNat ^ 3) / (11094 * 1000 ^ 2) + 1
          · rw [Nat.cast_sub hcmp]
          · have h0 : ((400 * yNat ^ 3) / (11094 * 1000 ^ 2) + 1) - t * 386 = 0 := by omega
            rw [h0, Nat.cast_zero]
            have : (((400 * yNat ^ 3) / (11094 * 1000 ^ 2) + 1 : ℕ) : ℝ) ≤ ((t * 386 : ℕ) : ℝ) := by
              exact_mod_cast (show (400 * yNat ^ 3) / (11094 * 1000 ^ 2) + 1 ≤ t * 386 by omega)
            linarith
        nlinarith only [hcub, hsub_t, hle_sub, hL2]
  have hsum_scaled :
      ((atBoundScaled m a t : ℝ) / 1000) * Real.log 2 ≤ (leFast m : ℝ) * Real.log 2 := by
    have h1 : (atBoundScaled m a t : ℝ) ≤ 1000 * (leFast m : ℝ) := by exact_mod_cast htable
    nlinarith only [h1, hL2]
  have hdef : (atBoundScaled m a t : ℝ) =
      ((1000 * ordLogSum a t : ℕ) : ℝ) +
      ((((a ^ 3 - a) / 6 * 1586 : ℕ) : ℝ)) +
      (((a * (((t + 1) * yNat + 1) / 2 - t * 1000) : ℕ) : ℝ)) +
      (((if 3 ≤ a then t * (((a * (a / 3 + 1)) * 1586 + 1) / 2 - (a / 3) * 1000) else 0 : ℕ) : ℝ)) +
      (((if t == 1 then 0 else if t == 2 then yNat
         else ((400 * yNat ^ 3) / (11094 * 1000 ^ 2) + 1) - t * 386 : ℕ) : ℝ)) := by
    unfold atBoundScaled
    simp only [yNat, Nat.cast_add]
  rw [hdef] at hsum_scaled
  linarith only [hlog_pp, ht_ord, ht_diag3, ht_c3u, ht_cu3, ht_uint, hsum_scaled]

lemma log_u_internal_le {n u : ℕ} (hu_pos : 0 < u) (hu_ne1 : u ≠ 1)
    (hU_ge5 : ∀ p ∈ u.primeFactors, p.Prime ∧ 5 ≤ p)
    (hfac_u : ∀ p ∈ u.primeFactors, n.factorization p = u.factorization p) :
    (∑ p ∈ u.primeFactors, ((((n.factorization p) ^ 3 - n.factorization p) / 6 : ℕ) : ℝ) * Real.log p) +
      (∑ p ∈ u.primeFactors, (n.factorization p : ℝ) *
        (∑ q ∈ u.primeFactors.erase p, (cross n p q : ℝ)) * Real.log p) ≤
    (let t := ∑ q ∈ u.primeFactors, u.factorization q
     if t = 1 then 0
     else if t = 2 then Real.log (u : ℝ)
     else (Real.log (u : ℝ)) ^ 3 / (6 * ((43 : ℝ) / 20 * Real.log 2) ^ 2) -
       (t : ℝ) * Real.log 5 / 6) := by
  classical
  set U := u.primeFactors
  set t := ∑ q ∈ U, u.factorization q
  have hL2 := log2_pos
  have hL5lo := log5_lo
  have hsum_u : ∑ p ∈ U, (n.factorization p : ℝ) * Real.log p = Real.log (u : ℝ) := by
    have hp : ∏ p ∈ U, (p : ℝ) ^ (u.factorization p) = (u : ℝ) := by
      exact_mod_cast prod_primeFactors_pow_eq_self hu_pos.ne'
    rw [← hp, Real.log_prod (fun p hp' => pow_ne_zero _ (by exact_mod_cast (hU_ge5 p hp').1.ne_zero))]
    apply Finset.sum_congr rfl; intro p hp'; rw [hfac_u p hp', Real.log_pow]
  dsimp only
  split_ifs with ht1 ht2
  · obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < u)
    have hq1 : u.factorization q = 1 := by
      have h1 : 1 ≤ u.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
      have h2 := Finset.single_le_sum (f := fun r => u.factorization r) (fun _ _ => Nat.zero_le _) (show q ∈ U from hq)
      change u.factorization q ≤ t at h2
      omega
    have hsing : U = {q} := by
      ext r; simp only [Finset.mem_singleton]
      constructor
      · intro hr; by_contra hne
        have hr1 : 1 ≤ u.factorization r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
        have hsub : ({q, r} : Finset ℕ) ⊆ U := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : u.factorization q + u.factorization r ≤ t := by
          calc u.factorization q + u.factorization r
              = ∑ p ∈ ({q, r} : Finset ℕ), u.factorization p := (Finset.sum_pair (Ne.symm hne)).symm
            _ ≤ ∑ p ∈ U, u.factorization p := Finset.sum_le_sum_of_subset hsub
        omega
      · rintro rfl; exact hq
    rw [hsing]
    simp [hfac_u q hq, hq1]
  · have hle_u : ∀ p ∈ U, n.factorization p ≤ 2 := fun p hp => by
      rw [hfac_u p hp]
      have h1 := Finset.single_le_sum (f := fun r => u.factorization r) (fun _ _ => Nat.zero_le _) hp
      change u.factorization p ≤ t at h1
      omega
    by_cases hex2 : ∃ p ∈ U, u.factorization p = 2
    · obtain ⟨p, hp, hp2⟩ := hex2
      have hsing : U = {p} := by
        ext r; simp only [Finset.mem_singleton]
        constructor
        · intro hr; by_contra hne
          have hr1 : 1 ≤ u.factorization r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
          have hsub : ({p, r} : Finset ℕ) ⊆ U := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have h2 : u.factorization p + u.factorization r ≤ t := by
            calc u.factorization p + u.factorization r
                = ∑ q ∈ ({p, r} : Finset ℕ), u.factorization q := (Finset.sum_pair (Ne.symm hne)).symm
              _ ≤ ∑ q ∈ U, u.factorization q := Finset.sum_le_sum_of_subset hsub
          omega
        · rintro rfl; exact hp
      rw [hsing] at hsum_u ⊢
      simp only [Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty, mul_zero, zero_mul,
        add_zero, hfac_u p hp, hp2] at hsum_u ⊢
      have hLp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hU_ge5 p hp).1.one_le)
      norm_num at hsum_u ⊢
      linarith
    · have hall1 : ∀ p ∈ U, n.factorization p = 1 := fun p hp => by
        rw [hfac_u p hp]
        have h1 : 1 ≤ u.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have h2 := hle_u p hp
        rw [hfac_u p hp] at h2
        have hne2 : u.factorization p ≠ 2 := fun h => hex2 ⟨p, hp, h⟩
        omega
      have hdiag0 : ∑ p ∈ U, ((((n.factorization p) ^ 3 - n.factorization p) / 6 : ℕ) : ℝ) * Real.log p = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [hall1 p hp]
      rw [hdiag0, zero_add]
      have hswap :
          ∑ p ∈ U, (n.factorization p : ℝ) * (∑ q ∈ U.erase p, (cross n p q : ℝ)) * Real.log p =
            ∑ q ∈ U, ∑ p ∈ U.erase q, (cross n p q : ℝ) * Real.log p := by
        have h1 : ∀ p ∈ U,
            (n.factorization p : ℝ) * (∑ q ∈ U.erase p, (cross n p q : ℝ)) * Real.log p =
              ∑ q ∈ U, if q ≠ p then (cross n p q : ℝ) * Real.log p else 0 := by
          intro p hp
          rw [hall1 p hp, Nat.cast_one, one_mul, Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext q; simp [Finset.mem_erase, and_comm]
        have h2 : ∀ q ∈ U,
            ∑ p ∈ U.erase q, (cross n p q : ℝ) * Real.log p =
              ∑ p ∈ U, if q ≠ p then (cross n p q : ℝ) * Real.log p else 0 := by
          intro q _
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext p; simp [Finset.mem_erase, ne_comm, and_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
      rw [hswap]
      calc ∑ q ∈ U, ∑ p ∈ U.erase q, (cross n p q : ℝ) * Real.log p
          ≤ ∑ q ∈ U, (Real.log q - Real.log 2) := Finset.sum_le_sum fun q hq => by
            have hsc := sum_cross_log_le (n := n) (hU_ge5 q hq).1 (by have := (hU_ge5 q hq).2; omega)
              (U.erase q) (fun p hp => ⟨(hU_ge5 p (Finset.mem_of_mem_erase hp)).1,
                by have := (hU_ge5 p (Finset.mem_of_mem_erase hp)).2; omega⟩)
            rw [hall1 q hq] at hsc
            norm_num at hsc
            linarith
        _ ≤ ∑ q ∈ U, (n.factorization q : ℝ) * Real.log q := Finset.sum_le_sum fun q hq => by
            rw [hall1 q hq, Nat.cast_one, one_mul]; linarith
        _ = Real.log (u : ℝ) := hsum_u
  · have hU' : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := fun p hp =>
      ⟨(hU_ge5 p hp).1, by have := (hU_ge5 p hp).2; omega⟩
    have hL_le : ∀ p ∈ U, (43 : ℝ) / 20 * Real.log 2 ≤ Real.log p := fun p hp => by
      have h5 : Real.log 5 ≤ Real.log p :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (hU_ge5 p hp).2)
      linarith only [hL5lo, hL2, h5]
    have hmain := sum_internal_log_le (n := n) U hU' ((43 : ℝ) / 20 * Real.log 2) (by positivity)
      hL_le (fun p hp q hq aq haq => quad_lu (hU_ge5 p hp).2 (hU_ge5 q hq).2 haq)
    rw [hsum_u] at hmain
    have htsum : (∑ p ∈ U, (n.factorization p : ℝ)) = (t : ℝ) := by
      rw [← Nat.cast_sum]
      exact congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_congr rfl fun p hp => hfac_u p hp)
    have hsub : (t : ℝ) * Real.log 5 / 6 ≤ Real.log (u : ℝ) / 6 := by
      rw [← hsum_u, ← htsum, Finset.sum_mul]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) (by exact_mod_cast (hU_ge5 p hp).2)) (Nat.cast_nonneg _)
    linarith only [hmain, hsub]

lemma case_mid_non_three {n m : ℕ} (hm13 : 13 ≤ m) (hm61 : m ≤ 61)
    (hodd : Odd n) (hcomp : ¬ n.Prime) (hn_pos : 0 < n) (hn_lt : n < 2 ^ m)
    (hnot3 : n ≠ 3 ^ (n.factorization 3)) :
    upper n m ≤ lower m := by
  classical
  set a := n.factorization 3
  have hdvd3a : 3 ^ a ∣ n := Nat.ordProj_dvd n 3
  set u := n / 3 ^ a
  have hnu : 3 ^ a * u = n := Nat.mul_div_cancel' hdvd3a
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | hpos
    · rw [h0, mul_zero] at hnu; omega
    · exact hpos
  have hu_ne1 : u ≠ 1 := fun h => hnot3 (by rw [← hnu, h, mul_one])
  have h3_not_dvd : ¬ 3 ∣ u := by
    intro hd
    have hpow : 3 ^ (a + 1) ∣ n := by
      rw [← hnu, pow_succ]
      exact Nat.mul_dvd_mul_left (3 ^ a) hd
    have hle : a + 1 ≤ n.factorization 3 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn_pos.ne').mp hpow
    omega
  have hu_odd : Odd u := hodd.of_dvd_nat ⟨3 ^ a, by rw [mul_comm, hnu]⟩
  set U := u.primeFactors
  have hU_ge5 : ∀ p ∈ U, p.Prime ∧ 5 ≤ p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := fun h => hu_odd.not_two_dvd_nat (h ▸ hdvd)
    have hne3 : p ≠ 3 := fun h => h3_not_dvd (h ▸ hdvd)
    have hne4 : p ≠ 4 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
    exact ⟨hpr, by have := hpr.two_le; omega⟩
  have hU_disj : 3 ∉ U := fun h => h3_not_dvd (Nat.dvd_of_mem_primeFactors h)
  have hfac_u : ∀ p ∈ U, n.factorization p = u.factorization p := by
    intro p hp
    have hne3 : p ≠ 3 := fun h => hU_disj (h ▸ hp)
    rw [← hnu, Nat.factorization_mul (pow_ne_zero a (by decide)) hu_pos.ne',
      Finsupp.add_apply, Nat.Prime.factorization_pow (by decide),
      Finsupp.single_eq_of_ne hne3, zero_add]
  have hP_eq : n.primeFactors = if a = 0 then U else insert 3 U := by
    ext p
    rw [← hnu, Nat.primeFactors_mul (pow_ne_zero a (by decide)) hu_pos.ne']
    split_ifs with ha0
    · simp [ha0, U]
    · have h3pf : (3 ^ a).primeFactors = {3} := by
        ext r; simp only [Nat.mem_primeFactors, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, hdvd, _⟩
          exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow hdvd)
        · rintro rfl; exact ⟨by decide, dvd_pow_self 3 ha0, pow_ne_zero a (by decide)⟩
      simp [h3pf, U]
  set t := ∑ q ∈ U, u.factorization q
  have ht_pos : 1 ≤ t := by
    have hne : U.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    obtain ⟨q, hq⟩ := hne
    have h1 : 1 ≤ u.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
    exact h1.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq)
  have hnot_01 : ¬ (a = 0 ∧ t = 1) := by
    rintro ⟨ha0, ht1⟩
    have hnu' : u = n := by rw [← hnu, ha0, pow_zero, one_mul]
    have hprod := prod_primeFactors_pow_eq_self hu_pos.ne'
    obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < u)
    have hq_pos : 1 ≤ u.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
    have hq1 : u.factorization q = 1 := by
      have h1 := Finset.single_le_sum (f := fun p => u.factorization p) (fun _ _ => Nat.zero_le _) (show q ∈ U from hq)
      change u.factorization q ≤ t at h1
      omega
    have hsing : U = {q} := by
      ext r; simp only [Finset.mem_singleton]
      constructor
      · intro hr; by_contra hne
        have hr1 : 1 ≤ u.factorization r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
        have hsub : ({q, r} : Finset ℕ) ⊆ U := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : u.factorization q + u.factorization r ≤ t := by
          calc u.factorization q + u.factorization r
              = ∑ p ∈ ({q, r} : Finset ℕ), u.factorization p := (Finset.sum_pair (Ne.symm hne)).symm
            _ ≤ ∑ p ∈ U, u.factorization p := Finset.sum_le_sum_of_subset hsub
        omega
      · rintro rfl; exact hq
    change ∏ p ∈ U, p ^ u.factorization p = u at hprod
    rw [hsing, Finset.prod_singleton, hq1, pow_one] at hprod
    exact hcomp (hnu' ▸ hprod ▸ (hU_ge5 q hq).1)
  by_cases h1471 : m = 14 ∧ a = 7 ∧ t = 1
  · rcases h1471 with ⟨rfl, ha7, ht1⟩
    exact case_14_7_1 hodd hn_lt ha7 (by simpa [u, U, t, ha7] using ht1)
  have hL2 := log2_pos
  have hL3lo := log3_lo
  have hL3hi := log3_hi
  have hL5lo := log5_lo
  have h5t_le_u : 5 ^ t ≤ u := by
    calc 5 ^ t = ∏ q ∈ U, 5 ^ (u.factorization q) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ q ∈ U, q ^ (u.factorization q) := Finset.prod_le_prod' fun q hq =>
          Nat.pow_le_pow_left (hU_ge5 q hq).2 _
      _ = u := prod_primeFactors_pow_eq_self hu_pos.ne'
  have h3a5t_lt : 3 ^ a * 5 ^ t < 2 ^ m := calc
    3 ^ a * 5 ^ t ≤ 3 ^ a * u := Nat.mul_le_mul_left _ h5t_le_u
    _ = n := hnu
    _ < 2 ^ m := hn_lt
  have h3a5_lt : 3 ^ a * 5 < 2 ^ m := calc
    3 ^ a * 5 = 3 ^ a * 5 ^ 1 := by ring
    _ ≤ 3 ^ a * 5 ^ t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht_pos)
    _ < 2 ^ m := h3a5t_lt
  have hlog_nu : (a : ℝ) * Real.log 3 + Real.log (u : ℝ) < (m : ℝ) * Real.log 2 := by
    have h1 : (3 : ℝ) ^ a * (u : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast (hnu.symm ▸ hn_lt)
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by exact_mod_cast hu_pos.ne'), Real.log_pow, Real.log_pow] at h2
    exact h2
  have hlog_u_ge : (t : ℝ) * Real.log 5 ≤ Real.log (u : ℝ) := by
    have hreal : (5 : ℝ) ^ t ≤ (u : ℝ) := by exact_mod_cast h5t_le_u
    have hlog := Real.log_le_log (by positivity) hreal
    rwa [Real.log_pow] at hlog
  have ha_ub10 : 15849 * a + 23214 * t < 10000 * m := by
    have h1 : ((15849 : ℝ) / 10000 * (a : ℝ) + (23214 : ℝ) / 10000 * (t : ℝ)) * Real.log 2 <
        (m : ℝ) * Real.log 2 := by nlinarith
    have h2 : (15849 : ℝ) * (a : ℝ) + 23214 * (t : ℝ) < 10000 * (m : ℝ) := by nlinarith
    exact_mod_cast h2
  have ha_ub : 1584 * a + 2321 ≤ 1000 * m := by
    have : 15849 * a + 23214 < 10000 * m := by nlinarith
    omega
  set yNat := 1000 * m - 1584 * a
  have ha_le_amax : a ≤ (10000 * m - 23214) / 15849 := by
    have : 15849 * a ≤ 10000 * m - 23214 := by omega
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 15849)).mpr (by omega)
  have ht_le_tmax : t ≤ (10000 * m - 15849 * a) / 23214 := by
    have : 23214 * t ≤ 10000 * m - 15849 * a := by omega
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 23214)).mpr (by linarith)
  have htable : atBoundScaled m a t ≤ 1000 * leFast m := by
    have h1 := List.all_eq_true.mp atBoundScaled_ok (m - 13) (List.mem_range.mpr (by omega))
    simp only [show 13 + (m - 13) = m by omega] at h1
    have h2 := List.all_eq_true.mp h1 a (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 (t - 1) (List.mem_range.mpr (by omega))
    simp only [show t - 1 + 1 = t by omega] at h3
    have hcond_false : ((a == 0 && t == 1) || (m == 14 && a == 7 && t == 1)) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨?_, ?_⟩
      · by_cases ha0 : a = 0
        · exact Or.inr (fun ht1 => hnot_01 ⟨ha0, ht1⟩)
        · exact Or.inl ha0
      · by_cases hm14 : m = 14
        · by_cases ha7 : a = 7
          · exact Or.inr (fun ht1 => h1471 ⟨hm14, ha7, ht1⟩)
          · exact Or.inl (Or.inr ha7)
        · exact Or.inl (Or.inl hm14)
    rw [if_neg (by simp [hcond_false])] at h3
    exact of_decide_eq_true h3
  have hlog_u_le_y : Real.log (u : ℝ) ≤ (yNat : ℝ) / 1000 * Real.log 2 := by
    have hy_eq : (yNat : ℝ) = 1000 * (m : ℝ) - 1584 * (a : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hy_eq]
    nlinarith
  have hord_le : orders n ≤ 2 ^ ordLogSum a t := by
    have hsum_s : ∑ p ∈ n.primeFactors, n.factorization p = a + t := by
      rw [hP_eq]
      split_ifs with ha0
      · rw [ha0, zero_add]
        exact Finset.sum_congr rfl fun p hp => hfac_u p hp
      · rw [Finset.sum_insert hU_disj]
        congr 1
        exact Finset.sum_congr rfl fun p hp => hfac_u p hp
    have hprod_ge : a.factorial ≤ ∏ p ∈ n.primeFactors, (n.factorization p).factorial := by
      rw [hP_eq]
      split_ifs with ha0
      · rw [ha0, Nat.factorial_zero]
        exact Finset.prod_pos fun p _ => Nat.factorial_pos _
      · rw [Finset.prod_insert hU_disj]
        exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p _ => Nat.factorial_pos _)
    have hord1 : orders n ≤ (a + t).factorial / a.factorial := by
      unfold orders
      rw [hsum_s]
      exact Nat.div_le_div_left hprod_ge (Nat.factorial_pos a)
    exact hord1.trans (falling_fac_le_two_pow (by omega))
  have hlog_pp :
      Real.log (primeProd n : ℝ) ≤
        ((((a ^ 3 - a) / 6 : ℕ) : ℝ) * Real.log 3) +
        ((a : ℝ) * (((t : ℝ) + 1) / 2 * Real.log (u : ℝ) - (t : ℝ) * Real.log 2)) +
        ((t : ℝ) * (if 3 ≤ a then
            ((a : ℝ) * (((a / 3 : ℕ) : ℝ) + 1) / 2) * Real.log 3 - ((a / 3 : ℕ) : ℝ) * Real.log 2
          else 0)) +
        (if t = 1 then 0
         else if t = 2 then Real.log (u : ℝ)
         else (Real.log (u : ℝ)) ^ 3 / (6 * ((43 : ℝ) / 20 * Real.log 2) ^ 2) -
           (t : ℝ) * Real.log 5 / 6) := by
    have hlog_expand : Real.log (primeProd n : ℝ) =
        ∑ p ∈ n.primeFactors,
          (((((n.factorization p) ^ 3 - n.factorization p) / 6 : ℕ) : ℝ) * Real.log p +
            (n.factorization p : ℝ) * (∑ q ∈ n.primeFactors.erase p, (cross n p q : ℝ)) * Real.log p) := by
      unfold primeProd
      rw [Nat.cast_prod, Real.log_prod (fun p hp => by
        exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      apply Finset.sum_congr rfl
      intro p _
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, add_mul]
    rw [hlog_expand]
    have hsplit_3 :
        ∑ p ∈ n.primeFactors,
          (((((n.factorization p) ^ 3 - n.factorization p) / 6 : ℕ) : ℝ) * Real.log p +
            (n.factorization p : ℝ) * (∑ q ∈ n.primeFactors.erase p, (cross n p q : ℝ)) * Real.log p) =
        (((((a ^ 3 - a) / 6 : ℕ) : ℝ) * Real.log 3) +
          (a : ℝ) * (∑ q ∈ U, (cross n 3 q : ℝ)) * Real.log 3) +
        (∑ p ∈ U, (n.factorization p : ℝ) * (if a = 0 then 0 else (cross n p 3 : ℝ)) * Real.log p) +
        ((∑ p ∈ U, ((((n.factorization p) ^ 3 - n.factorization p) / 6 : ℕ) : ℝ) * Real.log p) +
          (∑ p ∈ U, (n.factorization p : ℝ) * (∑ q ∈ U.erase p, (cross n p q : ℝ)) * Real.log p)) := by
      rw [hP_eq]
      split_ifs with ha0
      · simp only [ha0, zero_pow (by decide : 3 ≠ 0), Nat.sub_self, Nat.zero_div, Nat.cast_zero,
          zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
        rw [Finset.sum_add_distrib]
      · rw [Finset.sum_insert hU_disj, Finset.erase_insert hU_disj]
        have hU_term : ∀ p ∈ U,
            (((((n.factorization p) ^ 3 - n.factorization p) / 6 : ℕ) : ℝ) * Real.log p +
              (n.factorization p : ℝ) * (∑ q ∈ (insert 3 U).erase p, (cross n p q : ℝ)) * Real.log p) =
            (((((n.factorization p) ^ 3 - n.factorization p) / 6 : ℕ) : ℝ) * Real.log p +
              (n.factorization p : ℝ) * (∑ q ∈ U.erase p, (cross n p q : ℝ)) * Real.log p) +
              (n.factorization p : ℝ) * (cross n p 3 : ℝ) * Real.log p := by
          intro p hp
          have hne : (3 : ℕ) ≠ p := fun h => hU_disj (h ▸ hp)
          rw [Finset.erase_insert_of_ne hne, Finset.sum_insert (fun h => hU_disj (Finset.mem_of_mem_erase h))]
          ring
        rw [Finset.sum_congr rfl hU_term, Finset.sum_add_distrib, Finset.sum_add_distrib]
        change ((((a ^ 3 - a) / 6 : ℕ) : ℝ) * Real.log 3 +
            (a : ℝ) * (∑ q ∈ U, (cross n 3 q : ℝ)) * Real.log 3) + _ = _
        ring
    rw [hsplit_3]
    have h_c3u : (a : ℝ) * (∑ q ∈ U, (cross n 3 q : ℝ)) * Real.log 3 ≤
        (a : ℝ) * (((t : ℝ) + 1) / 2 * Real.log (u : ℝ) - (t : ℝ) * Real.log 2) := by
      have h1 : (∑ q ∈ U, (cross n 3 q : ℝ)) * Real.log 3 ≤
          ((t : ℝ) + 1) / 2 * Real.log (u : ℝ) - (t : ℝ) * Real.log 2 := by
        rw [Finset.sum_mul]
        have hq_each : ∀ q ∈ U, (cross n 3 q : ℝ) * Real.log 3 ≤
            ((u.factorization q : ℝ) * ((t : ℝ) + 1) / 2) * Real.log q - (u.factorization q : ℝ) * Real.log 2 := by
          intro q hq
          have hsc := sum_cross_log_le (n := n) (hU_ge5 q hq).1 (by have := (hU_ge5 q hq).2; omega) {3}
            (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact ⟨by decide, by decide⟩)
          rw [Finset.sum_singleton, hfac_u q hq] at hsc
          have haq_le_t : (u.factorization q : ℝ) ≤ (t : ℝ) := by
            exact_mod_cast Finset.single_le_sum (f := fun r => u.factorization r) (fun _ _ => Nat.zero_le _) hq
          have hLq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (hU_ge5 q hq).1.one_le)
          have hmul_nn : 0 ≤ (u.factorization q : ℝ) * Real.log (q : ℝ) :=
            mul_nonneg (Nat.cast_nonneg _) hLq
          have hcast3 : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
          rw [hcast3] at hsc
          nlinarith
        have hsum_u : ∑ q ∈ U, (u.factorization q : ℝ) * Real.log q = Real.log (u : ℝ) := by
          have hp : ∏ q ∈ U, (q : ℝ) ^ (u.factorization q) = (u : ℝ) := by
            exact_mod_cast prod_primeFactors_pow_eq_self hu_pos.ne'
          rw [← hp, Real.log_prod (fun q hq => pow_ne_zero _ (by exact_mod_cast (hU_ge5 q hq).1.ne_zero))]
          simp_rw [Real.log_pow]
        calc ∑ q ∈ U, (cross n 3 q : ℝ) * Real.log 3
            ≤ ∑ q ∈ U, (((u.factorization q : ℝ) * ((t : ℝ) + 1) / 2) * Real.log q -
                (u.factorization q : ℝ) * Real.log 2) := Finset.sum_le_sum hq_each
          _ = ((t : ℝ) + 1) / 2 * (∑ q ∈ U, (u.factorization q : ℝ) * Real.log q) -
                (∑ q ∈ U, (u.factorization q : ℝ)) * Real.log 2 := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]
              congr 1; apply Finset.sum_congr rfl; intro q _; ring
          _ = ((t : ℝ) + 1) / 2 * Real.log (u : ℝ) - (t : ℝ) * Real.log 2 := by
              rw [hsum_u, ← Nat.cast_sum]
      calc (a : ℝ) * (∑ q ∈ U, (cross n 3 q : ℝ)) * Real.log 3
          = (a : ℝ) * ((∑ q ∈ U, (cross n 3 q : ℝ)) * Real.log 3) := by ring
        _ ≤ (a : ℝ) * (((t : ℝ) + 1) / 2 * Real.log (u : ℝ) - (t : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h_cu3 :
        ∑ p ∈ U, (n.factorization p : ℝ) * (if a = 0 then 0 else (cross n p 3 : ℝ)) * Real.log p ≤
          (t : ℝ) * (if 3 ≤ a then
            ((a : ℝ) * (((a / 3 : ℕ) : ℝ) + 1) / 2) * Real.log 3 - ((a / 3 : ℕ) : ℝ) * Real.log 2
          else 0) := by
      set B3 : ℝ := if 3 ≤ a then
          ((a : ℝ) * (((a / 3 : ℕ) : ℝ) + 1) / 2) * Real.log 3 - ((a / 3 : ℕ) : ℝ) * Real.log 2
        else 0
      have hB3_nn : 0 ≤ B3 := by
        dsimp [B3]; split_ifs with ha3
        · have ha3_r : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
          have hk_nn : (0 : ℝ) ≤ ((a / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
          have h32 : Real.log 2 < (3 : ℝ) / 2 * Real.log 3 := by linarith
          nlinarith [mul_le_mul_of_nonneg_left (show (3 : ℝ) / 2 * Real.log 3 ≤ (a : ℝ) / 2 * Real.log 3 by nlinarith) hk_nn]
        · exact le_rfl
      calc ∑ p ∈ U, (n.factorization p : ℝ) * (if a = 0 then 0 else (cross n p 3 : ℝ)) * Real.log p
          ≤ ∑ p ∈ U, (u.factorization p : ℝ) * B3 := by
            apply Finset.sum_le_sum
            intro p hp
            rw [hfac_u p hp]
            split_ifs with ha0
            · simp; exact mul_nonneg (Nat.cast_nonneg _) hB3_nn
            · calc (u.factorization p : ℝ) * (cross n p 3 : ℝ) * Real.log p
                  = (u.factorization p : ℝ) * ((cross n p 3 : ℝ) * Real.log p) := by ring
                _ ≤ (u.factorization p : ℝ) * B3 :=
                    mul_le_mul_of_nonneg_left (cross_prime_three_le (n := n) (hU_ge5 p hp).1 (hU_ge5 p hp).2)
                      (Nat.cast_nonneg _)
        _ = (t : ℝ) * B3 := by rw [← Finset.sum_mul, ← Nat.cast_sum]
    have h_uint := log_u_internal_le hu_pos hu_ne1 hU_ge5 hfac_u
    dsimp only at h_uint
    linarith only [h_c3u, h_cu3, h_uint]
  have hord_pos : 0 < orders n := orders_pos n
  have hpp_pos : 0 < primeProd n :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hlog_ord : Real.log (orders n : ℝ) ≤ (ordLogSum a t : ℝ) * Real.log 2 := by
    have h1 : (orders n : ℝ) ≤ (2 : ℝ) ^ ordLogSum a t := by exact_mod_cast hord_le
    have h2 := Real.log_le_log (by exact_mod_cast hord_pos) h1
    rwa [Real.log_pow] at h2
  have hlog_ext_le : Real.log (extensions n : ℝ) ≤ (leFast m : ℝ) * Real.log 2 := by
    have hmul_log : Real.log (extensions n : ℝ) =
        Real.log (orders n : ℝ) + Real.log (primeProd n : ℝ) := by
      unfold extensions
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hord_pos.ne') (by exact_mod_cast hpp_pos.ne')]
    rw [hmul_log]
    exact scaled_bound_of_log_ineqs (Real.log_nonneg (by exact_mod_cast hu_pos))
      hlog_u_le_y hlog_ord hlog_pp htable
  have hext_le : extensions n ≤ 2 ^ leFast m := by
    have hpos : (0 : ℝ) < (extensions n : ℝ) := by
      unfold extensions; exact_mod_cast Nat.mul_pos hord_pos hpp_pos
    have hlog2E : Real.log ((2 : ℝ) ^ leFast m) = (leFast m : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hreal : (extensions n : ℝ) ≤ (2 : ℝ) ^ leFast m :=
      (Real.log_le_log_iff hpos (by positivity)).mp (hlog2E ▸ hlog_ext_le)
    exact_mod_cast hreal
  exact (upper_le_extensions (by omega)).trans (hext_le.trans (two_pow_le_lower (leFast_le_lowerExp m)))

end Erdos1160.R2H3R1H3

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2_H3_R1.H3 := by
  intro n m hm4 hm300 hodd hcomp hlo hhi
  change Erdos1160.R2H3R1H3.upper n m ≤ Erdos1160.R2H3R1H3.lower m
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlo
  by_cases hm10 : m ≤ 10
  · exact Erdos1160.R2H3R1H3.case_small_m hm4 hm10
  by_cases hm62 : 62 ≤ m
  · exact Erdos1160.R2H3R1H3.case_large_m hm62 hm300 hodd hn_pos hhi
  by_cases hm11 : m = 11
  · subst hm11; exact Erdos1160.R2H3R1H3.case_m_11 hodd hcomp hlo hhi
  by_cases hm12 : m = 12
  · subst hm12; exact Erdos1160.R2H3R1H3.case_m_12 hodd hcomp hlo hhi
  by_cases h3 : n = 3 ^ (n.factorization 3)
  · exact Erdos1160.R2H3R1H3.case_pure_three (by omega) (by omega) hlo hhi h3
  exact Erdos1160.R2H3R1H3.case_mid_non_three (by omega) (by omega) hodd hcomp hn_pos hhi h3
