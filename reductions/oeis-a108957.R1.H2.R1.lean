import OMAReductions.R_oeis_a108957_R1

-- Project the independently developed residue-budget proof to R1.H2.
-- Public reduction R1 by @ptc-prover-bot (PR #112097).

namespace OMA.R_oeis_a108957_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop := by
  classical
  let analytic (p : ℕ) : Prop :=
      let q := (p-1).primeFactorsList.foldr max 1
      let m := (p-1)/q
      1000 < p ∧ IsPrimitiveRoot (2 : ZMod p) (p-1) ∧
        (m=2 ∨ m=4 ∨ (200000 < p ∧ 1000 < q ∧ 2*m^3 ≤ q))
  exact ∀ B : ℕ, let S := (B.primesLE.filter (· ≠ 2)).filter analytic
    ∃ r : ℕ → ℕ, (∀ p ∈ S, ¬r p ≡ 1 [MOD p]) ∧
      ∀ (second : Bool) (k : ℕ),
        let i : Fin 4 := ⟨k%4, Nat.mod_lt _ (by decide)⟩
        (∑ p ∈ S.filter (fun p => 2^k ≡ r p + second.toNat [MOD p]),
          Real.log ((p : ℝ)/((p : ℝ)-1))) ≤
          (((if second then ![158280, 160558, 156459, 145638] i else ![220958, 102080, 236579, 102100] i) : ℕ) : ℝ)/1000000

def H2 : Prop := by
  classical
  let analytic (p : ℕ) : Prop :=
      let q := (p-1).primeFactorsList.foldr max 1
      let m := (p-1)/q
      1000 < p ∧ IsPrimitiveRoot (2 : ZMod p) (p-1) ∧
        (m=2 ∨ m=4 ∨ (200000 < p ∧ 1000 < q ∧ 2*m^3 ≤ q))
  exact ∀ B : ℕ, let S := (B.primesLE.filter (· ≠ 2)).filter (fun p => ¬analytic p)
    ∃ r : ℕ → ℕ, (∀ p ∈ S, ¬r p ≡ 1 [MOD p]) ∧
      ∀ (second : Bool) (k : ℕ),
        let i : Fin 4 := ⟨k%4, Nat.mod_lt _ (by decide)⟩
        (∑ p ∈ S.filter (fun p => 2^k ≡ r p + second.toNat [MOD p]),
          Real.log ((p : ℝ)/((p : ℝ)-1))) ≤
          (((if second then ![128070, 124450, 128070, 138974] i else ![203087, 589066, 453675, 589066] i) : ℕ) : ℝ)/1000000

theorem main : H1 → H2 → OMA.R_oeis_a108957_R1.H2 := by
  classical
  intro hAnalytic hOther

  /- Take the representative in the second complete period. -/
  have representative {ι : Type} (r m : ι → ℕ) (l : List ι)
      (hc : l.Pairwise fun a b => (m a).Coprime (m b))
      (hm : ∀ i ∈ l, m i ≠ 0) :
      ∃ n, (l.map m).prod ≤ n ∧ n < 2 * (l.map m).prod ∧
        ∀ i ∈ l, n ≡ r i [MOD m i] := by
    let z := Nat.chineseRemainderOfList r m l hc
    have hz : (z : ℕ) < (l.map m).prod :=
      Nat.chineseRemainderOfList_lt_prod r m l hc hm
    have hp : ∀ i ∈ l, m i ∣ (l.map m).prod :=
      fun i hi => List.dvd_prod (List.mem_map_of_mem hi)
    refine ⟨(l.map m).prod + z, by omega, by omega, ?_⟩
    intro i hi
    have hzero : (l.map m).prod ≡ 0 [MOD m i] := by
      exact (Nat.modEq_zero_iff_dvd).mpr (hp i hi)
    simpa using hzero.add (z.prop i hi)

  /- Divisibility by 2 and 4 of the powers used in the two families. -/
  have pow_two_moduli (k : Nat) :
      (1 ≤ k → 2 ^ k % 2 = 0) ∧ (2 ≤ k → 2 ^ k % 4 = 0) := by
    constructor
    · intro hk
      cases k with
      | zero => exact False.elim ((by decide : ¬ 1 ≤ 0) hk)
      | succ k => simp [Nat.pow_succ]
    · intro hk
      cases k with
      | zero => exact False.elim ((by decide : ¬ 2 ≤ 0) hk)
      | succ k =>
        cases k with
        | zero => exact False.elim ((by decide : ¬ 2 ≤ 1) hk)
        | succ k =>
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
          simp

  /- The common exceptional positive difference is 4 modulo 8. -/
  have exceptions {n : Nat} (hn : n % 8 = 5) :
      n - 1 = n + 1 - 2 ∧ (n - 1) % 8 = 4 := by
    constructor
    · exact (Nat.add_sub_add_right n 1 1).symm
    · have hn' : n = 5 + 8 * (n / 8) := by
        rw [← hn, Nat.mod_add_div]
      rw [hn', Nat.add_comm 5, Nat.add_sub_assoc (by decide : 1 ≤ 5), Nat.add_mod]
      simp

  have sub_preserves_mod {n r m : Nat} (h : r ≤ n) (hr : r % m = 0) :
      (n - r) % m = n % m := by
    conv => rhs; rw [← Nat.sub_add_cancel h, Nat.add_mod, hr, Nat.add_zero, Nat.mod_mod]

  /- The first family is odd away from exponent zero. -/
  have first_odd {n k : Nat} (hn : n % 8 = 5) (hk : 1 ≤ k) (h : 2 ^ k < n) :
      (n - 2 ^ k) % 2 = 1 := by
    have hp := (pow_two_moduli k).1 hk
    have h2 : n % 2 = 1 := by
      calc
        n % 2 = (n % 8) % 2 := (Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8)).symm
        _ = 1 := by rw [hn]
    exact (sub_preserves_mod (Nat.le_of_lt h) hp).trans h2

  /- The second family has exactly one factor 2 away from exponents zero and one. -/
  have second_even {n k : Nat} (hn : n % 8 = 5) (hk : 2 ≤ k) (h : 2 ^ k < n + 1) :
      (n + 1 - 2 ^ k) % 4 = 2 := by
    have hp := (pow_two_moduli k).2 hk
    have h4 : n % 4 = 1 := by
      calc
        n % 4 = (n % 8) % 4 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 8)).symm
        _ = 1 := by rw [hn]
    rw [sub_preserves_mod (Nat.le_of_lt h) hp, Nat.add_mod, h4]

  let exponent (second : Bool) (k : Nat) : Nat :=
    if second then (if k = 0 then 0 else if k = 1 then 2 else 1)
    else (if k = 0 then 2 else 0)

  have power_remainder {n k : Nat} {second : Bool}
      (hn : n % 8 = 5) (hk : 2^k < n+second.toNat) :
      (n+second.toNat-2^k) % (2 * 2^exponent second k) = 2^exponent second k := by
    cases second
    · change 2^k < n at hk
      by_cases hz : k = 0
      · subst k
        simpa [exponent] using (exceptions hn).2
      · simpa [exponent, hz] using first_odd hn (by omega) hk
    · change 2^k < n+1 at hk
      by_cases hz : k = 0
      · subst k
        have h := Nat.mod_mod_of_dvd n (show 2 ∣ 8 by decide)
        rw [hn] at h
        simpa [exponent] using h.symm
      · by_cases ho : k = 1
        · subst k
          simpa [exponent, ← (exceptions hn).1] using
            (exceptions hn).2
        · simpa [exponent, hz, ho] using second_even hn (by omega) hk

  have odd_factor {t b : Nat} (h : t % (2*b) = b) :
      ∃ u, t = b*u ∧ 0 < u ∧ u % 2 = 1 := by
    refine ⟨2*(t/(2*b))+1, ?_, by omega, by omega⟩
    have he := Nat.mod_add_div t (2*b)
    rw [h] at he
    calc
      t = b + (2*b)*(t/(2*b)) := he.symm
      _ = b*(2*(t/(2*b))+1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_comm, Nat.mul_comm 2 b]

  have decompose {n k : Nat} {second : Bool}
      (hn : n % 8 = 5) (hk : 2^k < n+second.toNat) :
      ∃ u, n+second.toNat-2^k = 2^exponent second k*u ∧ 0 < u ∧ u % 2 = 1 :=
    odd_factor (power_remainder hn hk)

  /- The log weights in the CRT proof bound the genuine sum of divisors.
      The prime tail uses only the product of the distinct large prime factors. -/



  let weight (p : ℕ) : ℝ := Real.log ((p : ℝ) / ((p : ℝ) - 1))

  have log_weight_le {p : ℕ} (hp : 1 < p) :
      weight p ≤ (1:ℝ)/((p:ℝ)-1) := by
    have h : (1:ℝ) < p := by exact_mod_cast hp
    have hd : 0 < (p:ℝ)-1 := sub_pos.mpr h
    unfold weight
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hd)).trans_eq ?_
    rw [div_sub_one hd.ne',sub_sub_cancel]

  have geom_ratio {x : ℝ} (hx : 1 < x) (e : ℕ) :
      (∑ i ∈ Finset.range (e+1), x^i) / x^e ≤ x/(x-1) := by
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hx1 : 0 < x-1 := sub_pos.mpr hx
    have he : 0 < x^e := pow_pos hx0 _
    rw [geom_sum_eq hx.ne', div_div, le_div_iff₀ hx1]
    calc
      (x^(e+1)-1)/((x-1)*x^e)*(x-1) = (x^(e+1)-1)/x^e := by
        field_simp
      _ ≤ x := (div_le_iff₀ he).mpr (by rw [pow_succ']; exact sub_le_self _ zero_le_one)

  have log_divisor_ratio {n : ℕ} (hn : n ≠ 0) :
      Real.log ((↑(∑ d ∈ n.divisors, d) : ℝ)/(n : ℝ)) ≤
        ∑ p ∈ n.primeFactors, weight p := by
    let s := n.primeFactors
    have hp (p : ℕ) (h : p ∈ s) : 1 < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hsig : 0 < (↑(ArithmeticFunction.sigma 1 n) : ℝ) := by
      exact_mod_cast (ArithmeticFunction.sigma_pos_iff.mpr (Nat.pos_of_ne_zero hn))
    have hf :
        (↑(ArithmeticFunction.sigma 1 n) : ℝ) / (n : ℝ) =
          ∏ p ∈ s, (∑ i ∈ Finset.range (n.factorization p+1), (p : ℝ)^i)/(p : ℝ)^(n.factorization p) := by
      rw [Finset.prod_div_distrib]
      congr 1
      · rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
        simp only [Nat.mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, s]
      · have hcast := congrArg (fun a : ℕ => (a : ℝ)) (Nat.prod_primeFactors_pow_factorization hn)
        simpa only [Nat.cast_prod, Nat.cast_pow, s] using hcast
    have hg : (↑(ArithmeticFunction.sigma 1 n) : ℝ) / (n : ℝ) ≤
        ∏ p ∈ s, (p : ℝ)/((p : ℝ)-1) := by
      rw [hf]
      exact Finset.prod_le_prod (fun p h => div_nonneg (Finset.sum_nonneg fun _ _ =>
        pow_nonneg (le_of_lt (lt_trans zero_lt_one (hp p h))) _) (pow_nonneg (Nat.cast_nonneg p) _))
        (fun p h => geom_ratio (hp p h) _)
    rw [← ArithmeticFunction.sigma_one_apply]
    change Real.log ((↑(ArithmeticFunction.sigma 1 n) : ℝ)/(n : ℝ)) ≤
      ∑ p ∈ s, Real.log ((p : ℝ)/((p : ℝ)-1))
    rw [← Real.log_prod (fun p h =>
      ne_of_gt (div_pos (lt_trans zero_lt_one (hp p h)) (sub_pos.mpr (hp p h))))]
    exact Real.log_le_log (div_pos hsig hn0) hg

  have large_prime_weight {n B : ℕ} (hn : n ≠ 0) (hB : 1 < B) :
      ∑ p ∈ n.primeFactors.filter (B < ·), weight p ≤
        Real.log (n : ℝ) / ((B : ℝ) * Real.log (B : ℝ)) := by
    let s := n.primeFactors.filter (B < ·)
    have hBR : 1 < (B : ℝ) := by exact_mod_cast hB
    have hB0 : 0 < (B : ℝ) := lt_trans zero_lt_one hBR
    have hlog : 0 < Real.log (B : ℝ) := Real.log_pos hBR
    have hBp (p : ℕ) (h : p ∈ s) : (B : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_filter.mp h).2
    have hp (p : ℕ) (h : p ∈ s) : 0 < (p : ℝ) :=
      lt_of_lt_of_le hB0 (le_trans (le_add_of_nonneg_right zero_le_one) (hBp p h))
    have hprodDvd : (∏ p ∈ s, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
    have hprod : (∏ p ∈ s, (p : ℝ)) ≤ (n : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hprodDvd
    have hslog : (s.card : ℝ)*Real.log (B : ℝ) ≤ Real.log (n : ℝ) := by
      calc
        _ = ∑ p ∈ s, Real.log (B : ℝ) := by simp
        _ ≤ ∑ p ∈ s, Real.log (p : ℝ) := Finset.sum_le_sum fun p h =>
          Real.log_le_log hB0 (le_trans (le_add_of_nonneg_right zero_le_one) (hBp p h))
        _ = Real.log (∏ p ∈ s, (p : ℝ)) := (Real.log_prod fun p h => (hp p h).ne').symm
        _ ≤ _ := Real.log_le_log (Finset.prod_pos fun p h => hp p h) hprod
    have hw (p : ℕ) (h : p ∈ s) : weight p ≤ 1/(B : ℝ) := by
      have hbase : (B : ℝ) ≤ (p : ℝ)-1 := (le_sub_iff_add_le).mpr (hBp p h)
      have hgap : 0 < (p : ℝ)-1 := lt_of_lt_of_le hB0 hbase
      unfold weight
      refine (Real.log_le_sub_one_of_pos (div_pos (hp p h) hgap)).trans ?_
      rw [div_sub_one hgap.ne', sub_sub_cancel]
      exact one_div_le_one_div_of_le hB0 hbase
    have hs : (∑ p ∈ s, weight p) ≤ (s.card : ℝ)/(B : ℝ) := by
      calc
        _ ≤ ∑ p ∈ s, 1/(B : ℝ) := Finset.sum_le_sum hw
        _ = _ := by simp [div_eq_mul_inv]
    apply (le_div_iff₀ (mul_pos hB0 hlog)).mpr
    calc
      _ ≤ ((s.card : ℝ)/(B : ℝ)) * ((B : ℝ)*Real.log (B : ℝ)) :=
        mul_le_mul_of_nonneg_right hs (mul_nonneg hB0.le hlog.le)
      _ = (s.card : ℝ)*Real.log (B : ℝ) := by rw [← mul_assoc, div_mul_cancel₀ _ hB0.ne']
      _ ≤ _ := hslog

  /- Once B is large enough, every positive integer under the CRT size bound
      has small total logarithmic weight from primes greater than B. -/
  have uniform_tail (ε : ℝ) (he : 0 < ε) :
      ∃ B₀ : ℕ, ∀ {B n : ℕ}, B₀ ≤ B → n ≠ 0 → n ≤ 16*4^B →
        ∑ p ∈ n.primeFactors.filter (B < ·), weight p < ε := by
    let c := Real.log 16 + Real.log 4
    obtain ⟨B₀, hB₀⟩ := exists_nat_gt (max 2 (Real.exp (c/ε)))
    refine ⟨B₀, ?_⟩
    intro B n hB hn hnBound
    have hBN : (B₀ : ℝ) ≤ B := by exact_mod_cast hB
    have hBR : 1 < (B : ℝ) := by
      have htwo : (2 : ℝ) < B := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hB₀) hBN
      exact lt_trans (by norm_num) htwo
    have hp : 0 < (B : ℝ) := lt_trans zero_lt_one hBR
    have hlog : 0 < Real.log (B : ℝ) := Real.log_pos hBR
    have hsmall : c/ε < Real.log (B : ℝ) :=
      (Real.lt_log_iff_exp_lt hp).mpr
        (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hB₀) hBN)
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hnBound' : (n : ℝ) ≤ 16*4^(B : ℕ) := by exact_mod_cast hnBound
    have hnlog : Real.log (n : ℝ) ≤ Real.log 16 + (B : ℝ)*Real.log 4 := by
      have h := Real.log_le_log hn0 hnBound'
      rwa [Real.log_mul (by norm_num) (pow_ne_zero _ (by norm_num)), Real.log_pow] at h
    have hconst : Real.log (n : ℝ) ≤ (B : ℝ)*c := by
      refine hnlog.trans ?_
      dsimp [c]
      rw [mul_add]
      have h := mul_le_mul_of_nonneg_right hBR.le (Real.log_nonneg (by norm_num : 1 ≤ (16 : ℝ)))
      exact add_le_add (by simpa only [one_mul] using h) le_rfl
    refine (large_prime_weight hn (by exact_mod_cast hBR)).trans_lt ?_
    apply (div_lt_iff₀ (mul_pos hp hlog)).mpr
    refine hconst.trans_lt ?_
    have hc := (div_lt_iff₀ he).mp hsmall
    have hk := mul_lt_mul_of_pos_left hc hp
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hk

  /- A log budget for the odd part implies the original strict deficiency
      inequality after the fixed two-adic part is put back. -/
  have deficient_from_odd_part {b u : ℕ} (hb : 0 < b) (hu : 0 < u)
      (hcop : b.Coprime u)
      (hbudget : ∑ p ∈ u.primeFactors, weight p <
        Real.log 2 - Real.log ((↑(ArithmeticFunction.sigma 1 b) : ℝ)/(b : ℝ))) :
      ∑ d ∈ (b*u).divisors, d < 2*(b*u) := by
    let br := (↑(ArithmeticFunction.sigma 1 b) : ℝ)/(b : ℝ)
    let ur := (↑(ArithmeticFunction.sigma 1 u) : ℝ)/(u : ℝ)
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
    have hbr : 0 < br := div_pos (by exact_mod_cast ArithmeticFunction.sigma_pos_iff.mpr hb) hb'
    have hur : 0 < ur := div_pos (by exact_mod_cast ArithmeticFunction.sigma_pos_iff.mpr hu) hu'
    have hlog : Real.log ur < Real.log 2 - Real.log br := by
      have h := log_divisor_ratio hu.ne'
      rw [← ArithmeticFunction.sigma_one_apply] at h
      exact h.trans_lt hbudget
    have htotal : br*ur < 2 := by
      apply (Real.log_lt_log_iff (mul_pos hbr hur) (by norm_num : 0 < (2 : ℝ))).mp
      rw [Real.log_mul hbr.ne' hur.ne', add_comm]
      exact lt_sub_iff_add_lt.mp hlog
    have hratio : (↑(ArithmeticFunction.sigma 1 (b*u)) : ℝ)/(b*u : ℝ) = br*ur := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.cast_mul]
      exact (div_mul_div_comm _ _ _ _).symm
    have h := (div_lt_iff₀ (mul_pos hb' hu')).mp (hratio.trans_lt htotal)
    rw [← ArithmeticFunction.sigma_one_apply]
    exact_mod_cast h

  /- Reduction of the exact pair of infinitude conclusions to finite residue
      assignments with uniform strict logarithmic budgets. -/



  let selectedCharge (B t : ℕ) : ℝ :=
    ∑ p ∈ t.primeFactors.filter (fun p => p ≤ B ∧ p ≠ 2), weight p

  let budget (v : ℕ) : ℝ :=
    Real.log 2 - Real.log ((↑(ArithmeticFunction.sigma 1 (2^v)) : ℝ)/((2^v : ℕ) : ℝ))

  let terms : Set ℕ :=
    {n | 2 ≤ n ∧ ∀ k : ℕ, 2^k < n → ArithmeticFunction.sigma 1 (n-2^k) < 2*(n-2^k)}

  have weight_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ weight p := by
    have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    unfold weight
    apply Real.log_nonneg
    apply (le_div_iff₀ (sub_pos.mpr hp')).mpr
    rw [one_mul]
    exact sub_le_self _ zero_le_one

  have deficient_of_budget {B n k : ℕ} {second : Bool} {ε : ℝ}
      (hn : n % 8 = 5) (hk : 2^k < n+second.toNat)
      (hbound : n+second.toNat ≤ 16*4^B)
      (htail : ∀ {u : ℕ}, u ≠ 0 → u ≤ 16*4^B →
        ∑ p ∈ u.primeFactors.filter (B < ·), weight p < ε)
      (hcharge : selectedCharge B (n+second.toNat-2^k)+ε ≤ budget (exponent second k)) :
      ArithmeticFunction.sigma 1 (n+second.toNat-2^k) < 2*(n+second.toNat-2^k) := by
    let t := n+second.toNat-2^k
    let e := exponent second k
    obtain ⟨u, hu, hu0, huodd⟩ := decompose hn hk
    have ht : 0 < t := by exact Nat.sub_pos_of_lt hk
    have huv : u ∣ t := by
      change t = 2^e*u at hu
      rw [hu, Nat.mul_comm]
      exact Nat.dvd_mul_right _ _
    have huSize : u ≤ 16*4^B :=
      (Nat.le_of_dvd ht huv).trans ((Nat.sub_le _ _).trans hbound)
    have hcommon : (u.primeFactors.filter (fun p => p ≤ B)) ⊆
        (t.primeFactors.filter (fun p => p ≤ B ∧ p ≠ 2)) := by
      intro p h
      obtain ⟨hp, hB⟩ := mem_filter.mp h
      have hdiv := Nat.dvd_of_mem_primeFactors hp
      have hneq : p ≠ 2 := by
        intro he
        rw [he] at hdiv
        exact (by omega : ¬ 2 ∣ u) hdiv
      exact mem_filter.mpr ⟨(Nat.prime_of_mem_primeFactors hp).mem_primeFactors
        (hdiv.trans huv) ht.ne', hB, hneq⟩
    have hsmall :
        ∑ p ∈ u.primeFactors.filter (fun p => p ≤ B), weight p ≤ selectedCharge B t := by
      apply sum_le_sum_of_subset_of_nonneg hcommon
      intro p hp _
      exact weight_nonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    have hfull : ∑ p ∈ u.primeFactors, weight p < budget e := by
      rw [← sum_filter_add_sum_filter_not u.primeFactors (fun p => p ≤ B)]
      simp only [not_le]
      exact (add_lt_add_of_le_of_lt hsmall (htail hu0.ne' huSize)).trans_le hcharge
    have hodd : Odd u := ⟨u/2, by omega⟩
    have hcop : (2^e : ℕ).Coprime u := (Nat.coprime_two_left.mpr hodd).pow_left _
    change ArithmeticFunction.sigma 1 t < 2*t
    rw [show t = 2^e*u from hu, ArithmeticFunction.sigma_one_apply]
    exact deficient_from_odd_part (pow_pos (by decide : 0 < (2 : ℕ)) _) hu0 hcop hfull

  have from_uniform_assignments (ε : ℝ) (he : 0 < ε)
      (assign : ∀ M B₀ : ℕ, ∃ B ≥ B₀, ∃ n, M < n ∧ 2 ≤ n ∧ n%8 = 5 ∧
        n+1 ≤ 16*4^B ∧ ∀ (second : Bool) (k : ℕ), 2^k < n+second.toNat →
          selectedCharge B (n+second.toNat-2^k)+ε ≤ budget (exponent second k)) :
      terms.Infinite ∧ {n : ℕ | n ∈ terms ∧ n+1 ∈ terms}.Infinite := by
    obtain ⟨B₀, htail⟩ := uniform_tail ε he
    have hinf : {n : ℕ | n ∈ terms ∧ n+1 ∈ terms}.Infinite := by
      apply Set.infinite_of_forall_exists_gt
      intro M
      obtain ⟨B, hB, n, hnM, hn, hmod, hsize, hcharge⟩ := assign M B₀
      have hd (second : Bool) (k : ℕ) (hk : 2^k < n+second.toNat) :
          ArithmeticFunction.sigma 1 (n+second.toNat-2^k) <
            2*(n+second.toNat-2^k) :=
        deficient_of_budget hmod hk (le_trans (Nat.add_le_add_left (by cases second <;> decide) _) hsize)
          (htail hB) (hcharge second k hk)
      exact ⟨n, ⟨⟨hn, hd false⟩, ⟨by omega, hd true⟩⟩, hnM⟩
    exact ⟨hinf.mono (fun _ h => h.1), hinf⟩

  /- Convert prime-wise residue assignments into arbitrarily large witnesses. -/



  let assignedCharge (B : ℕ) (r : ℕ → ℕ) (second : Bool) (k : ℕ) : ℝ :=
    ∑ p ∈ (Nat.primesLE B).filter (fun p => p ≠ 2 ∧ 2^k ≡ r p+second.toNat [MOD p]), weight p

  have selected_le_assigned {B n k : ℕ} {r : ℕ → ℕ} {second : Bool}
      (hn : ∀ p ∈ Nat.primesLE B, p ≠ 2 → n ≡ r p [MOD p])
      (hk : 2^k < n+second.toNat) :
      selectedCharge B (n+second.toNat-2^k) ≤ assignedCharge B r second k := by
    unfold selectedCharge assignedCharge
    apply sum_le_sum_of_subset_of_nonneg
    · intro p h
      obtain ⟨hfact,hB,h2⟩ := mem_filter.mp h
      have hp : p ∈ Nat.primesLE B := Nat.mem_primesLE.mpr ⟨hB, Nat.prime_of_mem_primeFactors hfact⟩
      have hdiff : 2^k ≡ n+second.toNat [MOD p] :=
        (Nat.modEq_iff_dvd' hk.le).mpr (Nat.dvd_of_mem_primeFactors hfact)
      exact mem_filter.mpr ⟨hp, h2, hdiff.trans ((hn p hp h2).add_right _)⟩
    · intro p hp _
      exact weight_nonneg (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)

  have residue_witness (B : ℕ) (hB : 2 < B) (r : ℕ → ℕ) :
      ∃ n, B < n ∧ n%8 = 5 ∧ n+1 ≤ 16*4^B ∧
        ∀ p ∈ Nat.primesLE B, p ≠ 2 → n ≡ r p [MOD p] := by
    let F := Nat.primesLE B
    let m (p : ℕ) := if p = 2 then 8 else p
    let v (p : ℕ) := if p = 2 then 5 else r p
    have hp (p) (h : p ∈ F.toList) := Nat.prime_of_mem_primesLE (Finset.mem_toList.mp h)
    have hpair : F.toList.Pairwise (fun p q => (m p).Coprime (m q)) := by
      apply List.Pairwise.imp_of_mem _ F.nodup_toList
      intro p q hpL hqL hne
      have h := (Nat.coprime_primes (hp p hpL) (hp q hqL)).mpr hne
      by_cases hp2 : p = 2
      · have hq2 : q ≠ 2 := fun h' => hne (hp2.trans h'.symm)
        simpa [m, hp2, hq2] using h.pow_left 3
      · by_cases hq2 : q = 2
        · simpa [m, hp2, hq2] using h.pow_right 3
        · simpa [m, hp2, hq2] using h
    have hm : ∀ p ∈ F.toList, m p ≠ 0 := by
      intro p h
      by_cases he : p = 2
      · simp [m, he]
      · simpa [m, he] using (hp p h).ne_zero
    obtain ⟨n, hnL, hnU, hn⟩ := representative v m F.toList hpair hm
    rw [F.prod_map_toList] at hnL hnU
    have hlow : primorial B ≤ ∏ p ∈ F, m p := by
      rw [primorial_eq_prod_primesLE]
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p _
      by_cases he : p = 2 <;> simp [m, he]
    let f (p : ℕ) := if p = 2 then 8 else 1
    have hf : (∏ p ∈ F, f p) ≤ 8 := by
      classical
      simp only [f, Finset.prod_ite_eq']
      split_ifs <;> decide
    have hupper : ∏ p ∈ F, m p ≤ 8 * 4^B := by
      calc
        _ ≤ ∏ p ∈ F, f p*p := by
          apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          intro p _
          by_cases he : p = 2 <;> simp [m, f, he]
        _ = (∏ p ∈ F, f p)*primorial B := by rw [prod_mul_distrib, primorial_eq_prod_primesLE]
        _ ≤ _ := Nat.mul_le_mul hf (primorial_le_four_pow _)
    have h2 : (2 : ℕ) ∈ F := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
    have hmod : n ≡ 5 [MOD 8] := by simpa [m, v] using hn 2 (Finset.mem_toList.mpr h2)
    have hsize : n+1 ≤ 16*4^B := (Nat.succ_le_of_lt hnU).trans (by
      simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 2 hupper)
    refine ⟨n, (lt_primorial_self hB).trans_le (hlow.trans hnL), hmod, hsize, ?_⟩
    intro p hpF hp2
    simpa [m, v, hp2] using hn p (Finset.mem_toList.mpr hpF)

  have from_residue_budgets (ε : ℝ) (he : 0 < ε)
      (allocate : ∀ B : ℕ, ∃ r : ℕ → ℕ, ∀ (second : Bool) (k : ℕ),
        assignedCharge B r second k+ε ≤ budget (exponent second k)) :
      terms.Infinite ∧ {n : ℕ | n ∈ terms ∧ n+1 ∈ terms}.Infinite := by
    apply from_uniform_assignments ε he
    intro M B₀
    let B := max 3 (max M B₀)
    have hB : 2 < B := by exact lt_of_lt_of_le (by decide) (le_max_left _ _)
    obtain ⟨r, hr⟩ := allocate B
    obtain ⟨n, hn, hmod, hsize, hres⟩ := residue_witness B hB r
    refine ⟨B, le_trans (le_max_right _ _) (le_max_right _ _), n, ?_, by omega, hmod, hsize, ?_⟩
    · exact (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hn
    · intro second k hk
      exact (add_le_add (selected_le_assigned hres hk) le_rfl).trans (hr second k)

  /- Rational logarithm intervals for the finite and asymptotic sieve bridges. -/



  let oddSeries (x : ℚ) (terms : ℕ) : ℚ :=
    ∑ i ∈ range terms, x^(2*i+1)/(2*(i : ℚ)+1)

  let remainder (x : ℚ) (terms : ℕ) : ℚ :=
    x^(2*terms+1)/(1-x^2)

  /- An exact rational enclosure. The nonnegative remainder bounds the entire
      tail and is evaluated only on rational inputs. -/
  have log_interval {a b : ℚ} (hab : b ≤ a) (hb : 0 < b) (terms : ℕ) :
      let x := (a-b)/(a+b)
      ((2*oddSeries x terms : ℚ) : ℝ) ≤ Real.log ((a : ℝ)/(b : ℝ)) ∧
      Real.log ((a : ℝ)/(b : ℝ)) ≤ ((2*(oddSeries x terms + remainder x terms) : ℚ) : ℝ) := by
    let x := (a-b)/(a+b)
    have hba : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    have hsum : 0 < (a : ℝ)+(b : ℝ) := by linarith
    have hx : (x : ℝ) = ((a : ℝ)-(b : ℝ))/((a : ℝ)+(b : ℝ)) := by
      simp [x]
    have hnon : 0 ≤ (x : ℝ) := by rw [hx]; exact div_nonneg (sub_nonneg.mpr hba) hsum.le
    have hlt : (x : ℝ) < 1 := by rw [hx, div_lt_one hsum]; linarith
    have hratio : (1+(x : ℝ))/(1-(x : ℝ)) = (a : ℝ)/(b : ℝ) := by
      apply (div_eq_iff (by linarith)).mpr
      rw [hx]
      field_simp [ne_of_gt hb', ne_of_gt hsum]
      ring
    have hcast :
        (oddSeries x terms : ℝ) = ∑ i ∈ range terms, (x : ℝ)^(2*i+1)/(2*(i : ℝ)+1) := by
      simp [oddSeries]
    have hlo := Real.sum_range_le_log_div hnon hlt terms
    have hhi := Real.log_div_le_sum_range_add hnon hlt terms
    rw [hratio, ← hcast] at hlo hhi
    change ((2*oddSeries x terms : ℚ) : ℝ) ≤ Real.log ((a : ℝ)/(b : ℝ)) ∧
      Real.log ((a : ℝ)/(b : ℝ)) ≤ ((2*(oddSeries x terms + remainder x terms) : ℚ) : ℝ)
    constructor
    · push_cast
      linarith
    · push_cast [remainder]
      linarith

  have log_two_bounds : (6931 : ℝ)/10000 < Real.log 2 ∧ Real.log 2 < (6933 : ℝ)/10000 := by
    have h := log_interval (a := 2) (b := 1) (by norm_num) (by norm_num) 4
    norm_num at h
    constructor
    · apply lt_of_lt_of_le _ h.1
      norm_num [oddSeries, Finset.sum_range_succ]
    · apply lt_of_le_of_lt h.2
      norm_num [oddSeries, remainder, Finset.sum_range_succ]

  have log_two_tight :
      (693147180 : ℝ)/1000000000 ≤ Real.log 2 ∧
        Real.log 2 ≤ (693147181 : ℝ)/1000000000 := by
    have h := log_interval (a := 2) (b := 1) (by norm_num) (by norm_num) 10
    norm_num at h
    constructor
    · exact le_trans (by norm_num [oddSeries, Finset.sum_range_succ]) h.1
    · exact h.2.trans (by norm_num [oddSeries, remainder, Finset.sum_range_succ])

  /- The final strict numerical comparisons for all four exponent classes. -/



  let cap (second : Bool) (i : Fin 4) : ℕ :=
    if second then ![286350,285008,284529,284612] i
    else ![424045,691146,690254,691166] i

  have log_three_four :
      (2:ℝ)/7+2/1029 ≤ Real.log ((4:ℝ)/3) := by
    have h := log_interval (a := 4) (b := 3) (by norm_num) (by norm_num) 2
    norm_num [oddSeries,Finset.sum_range_succ] at h
    linarith only [h.1]

  have log_seven_eight : (2:ℝ)/15 ≤ Real.log ((8:ℝ)/7) := by
    have h := log_interval (a := 8) (b := 7) (by norm_num) (by norm_num) 1
    norm_num [oddSeries,Finset.sum_range_succ] at h
    exact h.1

  have strict_first (i : Fin 4) :
      (cap false i:ℝ)/1000000+1/1000 < Real.log 2 := by
    have h := log_two_tight.1
    refine lt_of_lt_of_le ?_ h
    fin_cases i <;> norm_num [cap]

  have strict_second (i : Fin 4) :
      (cap true i:ℝ)/1000000+1/1000 < Real.log ((4:ℝ)/3) := by
    refine lt_of_lt_of_le ?_ log_three_four
    fin_cases i <;> norm_num [cap]

  have strict_exception : (1:ℝ)/1000 < Real.log ((8:ℝ)/7) :=
    lt_of_lt_of_le (by norm_num) log_seven_eight

  let charge (S : Finset ℕ) (r : ℕ → ℕ) (second : Bool) (k : ℕ) : ℝ :=
    ∑ p ∈ S.filter (fun p => 2^k ≡ r p+second.toNat [MOD p]),weight p

  have glue_charge
      (S : Finset ℕ) (c : ℕ → Bool) (r : Bool → ℕ → ℕ) (second : Bool) (k : ℕ) :
      charge S (fun p => r (c p) p) second k =
        ∑ i : Bool, charge (S.filter fun p => c p=i) (r i) second k := by
    classical
    let T := S.filter (fun p => 2^k ≡ r (c p) p+second.toNat [MOD p])
    change ∑ p ∈ T,weight p = _
    rw [← sum_fiberwise T c weight]
    apply sum_congr rfl
    intro i _
    unfold charge T
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hS,hp⟩,hc⟩
      exact ⟨⟨hS,hc⟩,by simpa only [hc] using hp⟩
    · rintro ⟨⟨hS,hc⟩,hp⟩
      exact ⟨⟨hS,by simpa only [hc] using hp⟩,hc⟩

  have budgets_exact :
      budget 0 = Real.log 2 ∧ budget 1 = Real.log ((4:ℝ)/3) ∧
        budget 2 = Real.log ((8:ℝ)/7) := by
    unfold budget
    simp only [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    norm_num [sum_range_succ]
    rw [← Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ)/2 ≠ 0),
        ← Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (7:ℝ)/4 ≠ 0)]
    norm_num

  let analytic (p : ℕ) : Prop :=
      let q := (p-1).primeFactorsList.foldr max 1
      let m := (p-1)/q
      1000 < p ∧ IsPrimitiveRoot (2 : ZMod p) (p-1) ∧
        (m=2 ∨ m=4 ∨ (200000 < p ∧ 1000 < q ∧ 2*m^3 ≤ q))

  let allowance (isAnalytic second : Bool) (i : Fin 4) : Nat :=
    if isAnalytic then
      if second then ![158280,160558,156459,145638] i else ![220958,102080,236579,102100] i
    else
      if second then ![128070,124450,128070,138974] i else ![203087,589066,453675,589066] i
  have allowance_split (second : Bool) (i : Fin 4) :
      (∑ b : Bool, allowance b second i) = cap second i := by
    cases second <;> fin_cases i <;> decide
  refine (from_residue_budgets ((1 : ℝ)/1000) (by norm_num) ?_).2
  intro B
  let S := B.primesLE.filter (· ≠ 2)
  let c (p : Nat) : Bool := decide (analytic p)
  obtain ⟨rA, avoidA, loadA⟩ := hAnalytic B
  obtain ⟨rO, avoidO, loadO⟩ := hOther B
  let r (b : Bool) (p : Nat) := if b then rA p else rO p
  let r₀ (p : Nat) := r (c p) p
  have filterA : S.filter (fun p => c p = true) = S.filter analytic := by
    ext p
    simp [c]
  have filterO : S.filter (fun p => c p = false) = S.filter (fun p => ¬analytic p) := by
    ext p
    simp [c]
  have hex (p : Nat) (hp : p ∈ S) : ¬r₀ p ≡ 1 [MOD p] := by
    by_cases ha : analytic p
    · have h := avoidA p (Finset.mem_filter.mpr ⟨hp,ha⟩)
      simpa [r₀,r,c,ha] using h
    · have h := avoidO p (Finset.mem_filter.mpr ⟨hp,ha⟩)
      simpa [r₀,r,c,ha] using h
  have hload (b second : Bool) (k : Nat) :
      charge (S.filter fun p => c p=b) (r b) second k ≤
        ((allowance b second ⟨k%4,Nat.mod_lt _ (by decide)⟩ : Nat) : ℝ)/1000000 := by
    cases b
    · rw [filterO]
      simpa [charge,r,allowance,weight,S,analytic] using loadO second k
    · rw [filterA]
      simpa [charge,r,allowance,weight,S,analytic] using loadA second k
  have heq (second : Bool) (k : Nat) :
      assignedCharge B r₀ second k = charge S r₀ second k := by
    simp only [assignedCharge,charge,S,filter_filter]
  have H (second : Bool) (k : Nat) :
      assignedCharge B r₀ second k ≤ ((cap second ⟨k%4,Nat.mod_lt _ (by decide)⟩ : Nat) : ℝ)/1000000 := by
    rw [heq,show r₀=(fun p => r (c p) p) by rfl,glue_charge S c r second k]
    refine (sum_le_sum fun j _ => hload j second k).trans ?_
    rw [← sum_div,← Nat.cast_sum,allowance_split]
  have h₀ : assignedCharge B r₀ false 0 = 0 := by
    rw [heq]
    simp only [charge]
    refine sum_eq_zero fun p hp => ?_
    have h : r₀ p ≡ 1 [MOD p] := by simpa using (mem_filter.mp hp).2.symm
    exact False.elim (hex _ (mem_filter.mp hp).1 h)
  have h₁ : assignedCharge B r₀ true 1 = 0 := by
    rw [heq]
    simp only [charge]
    refine sum_eq_zero fun p hp => ?_
    have h : 1+1 ≡ r₀ p+1 [MOD p] := by simpa using (mem_filter.mp hp).2
    exact False.elim (hex _ (mem_filter.mp hp).1 (Nat.ModEq.add_right_cancel' 1 h).symm)
  refine ⟨r₀,fun second k => ?_⟩
  obtain ⟨b0,b1,b2⟩ := budgets_exact
  let i (k : ℕ) : Fin 4 := ⟨k%4,Nat.mod_lt _ (by decide)⟩
  cases second
  · by_cases hk : k=0
    · subst k
      simpa [exponent,h₀,b2] using strict_exception.le
    · rw [show exponent false k=0 by simp [exponent,hk],b0]
      exact (add_le_add (H false k) le_rfl).trans (strict_first (i k)).le
  · by_cases hk0 : k=0
    · subst k
      rw [show exponent true 0=0 by rfl,b0]
      have hlog : Real.log ((4:ℝ)/3) ≤ Real.log 2 :=
        Real.log_le_log (by norm_num) (by norm_num)
      exact ((add_le_add (H true 0) le_rfl).trans (strict_second (i 0)).le).trans hlog
    · by_cases hk1 : k=1
      · subst k
        simpa [exponent,h₁,b2] using strict_exception.le
      · rw [show exponent true k=1 by simp [exponent,hk0,hk1],b1]
        exact (add_le_add (H true k) le_rfl).trans (strict_second (i k)).le

end OMA.R_oeis_a108957_R1_H2_R1
