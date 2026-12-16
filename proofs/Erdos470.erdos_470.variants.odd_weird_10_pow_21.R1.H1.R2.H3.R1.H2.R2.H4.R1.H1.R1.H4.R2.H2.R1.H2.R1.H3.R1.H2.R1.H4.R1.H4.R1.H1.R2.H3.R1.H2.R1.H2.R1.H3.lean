import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H2_R1

/-!
# Cutoff-105 Closure for `[(3,2,true),(5,2,false),(11,1,false),(103,1,false)]` + 3 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H2_R1.H3`:
`closes [(3,2,true),(5,2,false),(11,1,false),(103,1,false)] 105 3 (10 ^ 21)`.

## Proof structure
1. **Core Exclusion (`e5 ≥ 3 ∧ e11 ≥ 2` impossible):**
   - By `sigmaPE_ratio_mono`, `e5 ≥ 3 ∧ e11 ≥ 2 ∧ e103 ≥ 1` forces
     `σ(3^2 · 5^e5 · 11^e11 · 103^e103) / (3^2 · 5^e5 · 11^e11 · 103^e103) ≥ (13/9)(156/125)(133/121)(104/103) > 2`,
     contradicting proper-divisor deficiency of `3^2 · 5^e5 · 11^e11 · 103^e103`.
   - Hence either **Regime 1 (`e11 = 1`)** or **Regime 2 (`e5 = 2, e11 ≥ 2`)**.
2. **Regime 1 (`e11 = 1`, `e5 ≥ 2`, 100% symbolic):**
   - `105 = 3 * 35` is composite and `Odd p1`, so `107 ≤ p1`, `109 ≤ p2`, `111 ≤ p3`.
   - Multiplicative bounds give `p1 ≤ 542`; size gives `p2 ≤ 6200000` and `p3 ≤ 600000` for `a3 ≥ 2`.
   - `base2475_goodCov` covers `[23, 2338]` and `seed8_small_cov_2475` covers `{1} ∪ ([3, 21] \ {7})`
     in `(2475).divisors`. Lifting across `5^(e5 - 2)` (using `[9, 13]` in `(99).divisors`),
     `103^e103`, `p1^a1`, `p2^a2` via `goodCov_mul_prime_pow_fast` (`3*p + 22 ≤ U`) gives
     `GoodCov A.divisors U4` with `2475 * U4 = 2338 * A`.
   - Since `12 = σ(11) ∣ S_A`, `3 ∣ A`, and `Odd A`, `D_A = 2*A - S_A` satisfies `3 ∣ D_A` and
     `D_A % 4 = 2`, hence `D_A ≥ 6`. For `a3 = 1`, either `Δ ≤ U4` (covered directly) or
     `U4 < Δ < 2*A - 6*p3`, forcing `3*p3 + 22 ≤ U4` so `goodCov_mul_prime_pow_fast` lifts `p3`.
     For `a3 ≥ 2`, `3*p3 + 22 ≤ U4` directly. Thus `Δ < 23`.
   - Since `12 ∣ σ(n)`, `3 ∣ n`, `Odd n`, we get `Δ % 12 = 6`, so `Δ ∈ {6, 18}`, both covered by
     `seed8_small_cov_2475`: contradiction.
3. **Regime 2 (`e5 = 2`, `e11 ≥ 2`, `e103 ≥ 1`):**
   - Multiplicative bounds give `p1 ≤ 570`; lifting `base27225_goodCov` across `11^(e11 - 2)`,
     `103^e103`, `p1^a1`, `p2^a2` gives `GoodCov A.divisors U4` (`27225 * U4 = 26351 * A`,
     `U4 ≥ 31,655,166,439`).
   - For `a3 ≥ 2`, `p3 ≤ 180000` lifts directly; for `a3 = 1`, either `3*p3 + 22 ≤ U4` (lifts directly),
     or `U4 < 3*p3 + 22` forces `2 ∣ D_A` (`D_A ≥ 2`, else all-even prefix gives `p3 < 26000`),
     so `Δ` is covered directly or via `Δ - p3` or `Δ - 3*p3` in `[23, U4]`. Thus `Δ < 23`.
   - By `seed8_small_cov_2475`, `Δ ∈ {2, 7, 22}`, forcing `3 ∤ σ(n)` and `5 ∤ σ(n)`.
   - Size and mod-3/mod-5 elimination force `e103 ∈ {1, 4}` and `e11 ∈ {2, 6, 8, 10}` with
     `¬ (6 ≤ e11 ∧ e103 = 4)`. Moreover `Δ = 7` forces `e103 = 4` and `a1, a2, a3 ≥ 2`, exceeding `10^21`,
     so `Δ ∈ {2, 22}`.
   - Dynamic `p2 ≤ 2*S1/D1 + 1`, general `a3 ≥ 2` exact `p3 = S2/D2 + 1` reduction, and eleven
     compact `decide +kernel` shards over `checkP1List` (with `allUpTo` + `notDiv103`) eliminate all
     remaining cases cleanly in the standard Lean kernel.

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining reduction blob `5afdaa402046f06e5dfe9ab9560592d8bfb373fe`.
- Adapts the pure-`ℕ` `sigmaPE`, `GoodCov`, and `checkA1/A2/A3` machinery from `@bdolan02`'s
  accepted Erdős #470 closures (including cutoff 129 H3 and cutoff 1785 H2).
- Proof formalization of `H3`: `@bdolan02`.
-/

namespace Erdos470Cutoff105H3

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE`, monotonicity, parity, and pseudoperfect helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih => simp only [sigmaPE]; omega

private lemma base_le_pow {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by
  simp [sigmaPE, add_comm]

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 1 < p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ (e + 1) := by
  have h : sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp [sigmaPE]; omega
    | succ k ih =>
      rw [sigmaPE, add_mul]
      have h1 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 2) := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p), ← pow_succ]
      have h2 : k + 1 + 1 = k + 2 := by omega
      rw [h2]; omega
  omega

private lemma sigmaPE_ratio_mono {p a b : ℕ} (hp : 1 < p) (hab : a ≤ b) :
    sigmaPE p a * p ^ b ≤ sigmaPE p b * p ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ k ih =>
    have hstep : sigmaPE p (a + k) * p ^ (a + k + 1) ≤ sigmaPE p (a + k + 1) * p ^ (a + k) := by
      have hlt := sigmaPE_mul_pred_lt hp (a + k)
      have h1 : sigmaPE p (a + k) * p ≤ sigmaPE p (a + k) + p ^ (a + k + 1) := by
        have hsub : sigmaPE p (a + k) * (p - 1) + sigmaPE p (a + k) = sigmaPE p (a + k) * p := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        omega
      have h2 : sigmaPE p (a + k) * p * p ^ (a + k) ≤
          (sigmaPE p (a + k) + p ^ (a + k + 1)) * p ^ (a + k) :=
        Nat.mul_le_mul_right _ h1
      have hlhs : sigmaPE p (a + k) * p ^ (a + k + 1) = sigmaPE p (a + k) * p * p ^ (a + k) := by
        rw [pow_succ]; ring
      rw [hlhs, sigmaPE]
      exact h2
    have hm1 : sigmaPE p a * p ^ (a + k + 1) * p ^ (a + k) ≤
        sigmaPE p (a + k + 1) * p ^ a * p ^ (a + k) := by
      have h1 : sigmaPE p a * p ^ (a + k) * p ^ (a + k + 1) ≤
          sigmaPE p (a + k) * p ^ a * p ^ (a + k + 1) :=
        Nat.mul_le_mul_right _ ih
      have h2 : sigmaPE p (a + k) * p ^ (a + k + 1) * p ^ a ≤
          sigmaPE p (a + k + 1) * p ^ (a + k) * p ^ a :=
        Nat.mul_le_mul_right _ hstep
      calc sigmaPE p a * p ^ (a + k + 1) * p ^ (a + k)
          = sigmaPE p a * p ^ (a + k) * p ^ (a + k + 1) := by ring
        _ ≤ sigmaPE p (a + k) * p ^ a * p ^ (a + k + 1) := h1
        _ = sigmaPE p (a + k) * p ^ (a + k + 1) * p ^ a := by ring
        _ ≤ sigmaPE p (a + k + 1) * p ^ (a + k) * p ^ a := h2
        _ = sigmaPE p (a + k + 1) * p ^ a * p ^ (a + k) := by ring
    exact Nat.le_of_mul_le_mul_right hm1 (Nat.pow_pos (by omega))

private lemma sigmaPE_ratio_lt_of_ge {p c : ℕ} (hc : 1 < c) (hcp : c ≤ p) (a : ℕ) :
    sigmaPE p a * (c - 1) < c * p ^ a := by
  have hp1 : 1 < p := lt_of_lt_of_le hc hcp
  have h1 : sigmaPE p a * (p - 1) < p * p ^ a := by
    simpa [pow_succ'] using sigmaPE_mul_pred_lt hp1 a
  have h2 : sigmaPE p a * (p - 1) * (c - 1) < p * p ^ a * (c - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h3 : p * (c - 1) ≤ c * (p - 1) := by
    have hpc : p * (c - 1) + p = p * c := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ c)]
    have hcp' : c * (p - 1) + c = c * p := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have hcomm : p * c = c * p := mul_comm p c
    omega
  have h4 : p * p ^ a * (c - 1) ≤ c * p ^ a * (p - 1) := by
    calc p * p ^ a * (c - 1) = p ^ a * (p * (c - 1)) := by ring
      _ ≤ p ^ a * (c * (p - 1)) := Nat.mul_le_mul_left _ h3
      _ = c * p ^ a * (p - 1) := by ring
  have h5 : sigmaPE p a * (c - 1) * (p - 1) < c * p ^ a * (p - 1) := by
    have heq : sigmaPE p a * (c - 1) * (p - 1) = sigmaPE p a * (p - 1) * (c - 1) := by ring
    rw [heq]; exact lt_of_lt_of_le h2 h4
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma two_dvd_sigmaPE_of_odd {p e : ℕ} (hp : Odd p) (he : Odd e) :
    2 ∣ sigmaPE p e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by rfl, sigmaPE_one]
    rcases hp with ⟨m, rfl⟩
    exact ⟨m + 1, by ring⟩
  | succ k ih =>
    have hstep : sigmaPE p (2 * (k + 1) + 1) =
        sigmaPE p (2 * k + 1) + p ^ (2 * k + 2) + p ^ (2 * k + 3) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, sigmaPE, sigmaPE]
    rw [hstep]
    have hodd1 : Odd (p ^ (2 * k + 2)) := hp.pow
    have hodd2 : Odd (p ^ (2 * k + 3)) := hp.pow
    rcases ih with ⟨a, ha⟩
    rcases hodd1 with ⟨b, hb⟩
    rcases hodd2 with ⟨c, hc⟩
    exact ⟨a + b + c + 1, by omega⟩

private lemma pseudoperfect_of_sub_eq {n : ℕ} (hn : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hprop : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
    (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
  have hsdiff : ∑ d ∈ n.properDivisors \ T, d + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  omega

private lemma subset_properDivisors_of_sum_lt {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ n.divisors) (hsum : ∑ d ∈ S, d < n) :
    S ⊆ n.properDivisors := by
  intro d hd
  have hmem := Nat.mem_divisors.mp (hS hd)
  rw [Nat.mem_properDivisors]
  refine ⟨hmem.1, ?_⟩
  have hle : d ≤ ∑ x ∈ S, x := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
  omega

/- ### Part 2: `GoodCov` over `[23, U]`, `2475` / `27225` bases, and `3*p + 22 ≤ U` lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def GoodCov (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ s, 23 ≤ s → s ≤ U → HasSum D s

private def canMake : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => if d ≤ t then canMake ds (t - d) || canMake ds t else canMake ds t

private lemma canMake_sound {l : List ℕ} {t : ℕ} (hnd : l.Nodup) (h : canMake l t = true) :
    HasSum l.toFinset t := by
  induction l generalizing t with
  | nil =>
    simp only [canMake, beq_iff_eq] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not, hds_nd⟩
    unfold canMake at h
    split_ifs at h with hle
    · simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rcases ih hds_nd h1 with ⟨S, hSsub, hSsum⟩
        have hd_notS : d ∉ S := fun hm => hd_not (List.mem_toFinset.mp (hSsub hm))
        refine ⟨insert d S, ?_, ?_⟩
        · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d hSsub
        · rw [Finset.sum_insert hd_notS, hSsum]; omega
      · rcases ih hds_nd h2 with ⟨S, hSsub, hSsum⟩
        exact ⟨S, by rw [List.toFinset_cons]; exact Finset.Subset.trans hSsub (Finset.subset_insert d _), hSsum⟩
    · rcases ih hds_nd h with ⟨S, hSsub, hSsum⟩
      exact ⟨S, by rw [List.toFinset_cons]; exact Finset.Subset.trans hSsub (Finset.subset_insert d _), hSsum⟩

private def seed8List : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33]
private def extra2475List : List ℕ := [45, 55, 75, 99, 165, 225, 275, 495, 825]
private def extra27225List : List ℕ :=
  [45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075]
private def win5List : List ℕ := [1, 3, 9, 11]
private def win11List : List ℕ := [1, 3, 5, 9, 15, 25]

private lemma seed8_sub_2475 : seed8List.toFinset ⊆ (2475 : ℕ).divisors := by
  have hall : seed8List.all (fun d => decide (2475 % d = 0 ∧ d ≠ 0)) = true := by decide
  intro d hd
  have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
  simp only [decide_eq_true_eq] at h1
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩

private lemma seed8_goodCov : GoodCov seed8List.toFinset 79 := by
  have hchk : (List.range 80).all (fun s => decide (s < 23) || canMake seed8List s) = true := by
    decide +kernel
  have hnd : seed8List.Nodup := by decide
  intro s hlo hhi
  have h1 := List.all_eq_true.mp hchk s (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hlt | hmk
  · omega
  · exact canMake_sound hnd hmk

private lemma seed8_small_cov_2475 :
    ∀ s, (s = 1 ∨ (3 ≤ s ∧ s < 23 ∧ s ≠ 7 ∧ s ≠ 22)) → HasSum (2475 : ℕ).divisors s := by
  have hchk :
      (List.range 23).all (fun s => decide (s = 0 ∨ s = 2 ∨ s = 7 ∨ s = 22) || canMake seed8List s) = true := by
    decide +kernel
  have hnd : seed8List.Nodup := by decide
  intro s hs
  have hlt23 : s < 23 := by omega
  have h1 := List.all_eq_true.mp hchk s (List.mem_range.mpr hlt23)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hbad | hmk
  · omega
  · rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub seed8_sub_2475, hSsum⟩

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hd_not : d ∉ D) (hd_le : d ≤ U - 22) :
    GoodCov (insert d D) (U + d) := by
  intro s hlo hhi
  by_cases hsU : s ≤ U
  · rcases hcov s hlo hsU with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · rcases hcov (s - d) (by omega) (by omega) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 22) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hnd : ds.Nodup)
    (hdisj : ∀ d ∈ ds, d ∉ D) (hchk : checkInsertChain U ds = true) :
    GoodCov (D ∪ ds.toFinset) (U + ds.sum) := by
  induction ds generalizing D U with
  | nil => simpa using hcov
  | cons d rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not_rest, hrest_nd⟩
    simp only [checkInsertChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hd_le, hrest_chk⟩
    have hd_notD : d ∉ D := hdisj d (List.mem_cons_self ..)
    have hcov1 : GoodCov (insert d D) (U + d) := goodCov_insert hcov hd_notD hd_le
    have hdisj1 : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxD
      · exact hd_not_rest hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxD
    have hih := ih hcov1 hrest_nd hdisj1 hrest_chk
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp
    rw [hunion] at hih
    simpa [List.sum_cons, Nat.add_assoc] using hih

private lemma base2475_goodCov : GoodCov (2475 : ℕ).divisors 2338 := by
  have hchk : checkInsertChain 79 extra2475List = true := by decide
  have hnd : extra2475List.Nodup := by decide
  have hdisj : ∀ d ∈ extra2475List, d ∉ seed8List.toFinset := by decide
  have hsum : 79 + extra2475List.sum = 2338 := by decide
  have hcov := goodCov_chain seed8_goodCov hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed8List.toFinset ∪ extra2475List.toFinset ⊆ (2475 : ℕ).divisors := by
    have hall : (seed8List ++ extra2475List).all (fun d => decide (2475 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed8List ++ extra2475List := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hlo hhi
  rcases hcov s hlo hhi with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma base27225_goodCov : GoodCov (27225 : ℕ).divisors 26351 := by
  have hchk : checkInsertChain 79 extra27225List = true := by decide
  have hnd : extra27225List.Nodup := by decide
  have hdisj : ∀ d ∈ extra27225List, d ∉ seed8List.toFinset := by decide
  have hsum : 79 + extra27225List.sum = 26351 := by decide
  have hcov := goodCov_chain seed8_goodCov hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed8List.toFinset ∪ extra27225List.toFinset ⊆ (27225 : ℕ).divisors := by
    have hall : (seed8List ++ extra27225List).all (fun d => decide (27225 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed8List ++ extra27225List := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hlo hhi
  rcases hcov s hlo hhi with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma win5_cov : ∀ t, 9 ≤ t → t < 9 + 5 → HasSum (99 : ℕ).divisors t := by
  have hchk : (List.range 14).all (fun s => decide (s < 9) || canMake win5List s) = true := by
    decide +kernel
  have hnd : win5List.Nodup := by decide
  have hsub : win5List.toFinset ⊆ (99 : ℕ).divisors := by
    have hall : win5List.all (fun d => decide (99 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t hlo hhi
  have h1 := List.all_eq_true.mp hchk t (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hlt | hmk
  · omega
  · rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma win11_cov : ∀ t, 23 ≤ t → t < 23 + 11 → HasSum (225 : ℕ).divisors t := by
  have hchk : (List.range 34).all (fun s => decide (s < 23) || canMake win11List s) = true := by
    decide +kernel
  have hnd : win11List.Nodup := by decide
  have hsub : win11List.toFinset ⊆ (225 : ℕ).divisors := by
    have hall : win11List.all (fun d => decide (225 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t hlo hhi
  have h1 := List.all_eq_true.mp hchk t (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hlt | hmk
  · omega
  · rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma hasSum_disjoint_union {D1 D2 : Finset ℕ} {a b : ℕ}
    (hdisj : Disjoint D1 D2) (h1 : HasSum D1 a) (h2 : HasSum D2 b) :
    HasSum (D1 ∪ D2) (a + b) := by
  rcases h1 with ⟨S1, hS1, hs1⟩
  rcases h2 with ⟨S2, hS2, hs2⟩
  refine ⟨S1 ∪ S2, Finset.union_subset_union hS1 hS2, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hS1 hS2 hdisj), hs1, hs2]

private lemma hasSum_image_mul {D : Finset ℕ} {p a : ℕ} (hp : 0 < p) (h : HasSum D a) :
    HasSum (D.image (p * ·)) (p * a) := by
  rcases h with ⟨S, hS, hs⟩
  refine ⟨S.image (p * ·), Finset.image_subset_image hS, ?_⟩
  rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hp.ne' hxy), ← Finset.mul_sum, hs]

private lemma hasSum_mono_dvd {a b s : ℕ} (hb : 0 < b) (hdvd : a ∣ b) (h : HasSum a.divisors s) :
    HasSum b.divisors s := by
  rcases h with ⟨S, hSsub, hSsum⟩
  refine ⟨S, ?_, hSsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors (hSsub hd)) hdvd, hb.ne'⟩

private lemma goodCov_mul_div_prime_pow {m m_cop U p c : ℕ}
    (hm : 0 < m) (hp : p.Prime)
    (hsub : m_cop ∣ m) (hnd : ¬ p ∣ m_cop)
    (hcov : GoodCov m.divisors U)
    (hwin : ∀ t, c ≤ t → t < c + p → HasSum m_cop.divisors t)
    (hstep : 23 * p + c + p ≤ U + 1)
    (k : ℕ) :
    GoodCov (m * p ^ k).divisors (U * p ^ k) := by
  have hppos : 0 < p := hp.pos
  induction k with
  | zero => simpa using hcov
  | succ k ih =>
    have hpk_pos : 0 < p ^ k := Nat.pow_pos hppos
    have hUk_ge : U ≤ U * p ^ k := Nat.le_mul_of_pos_right U hpk_pos
    have hmp_pos : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (Nat.pow_pos hppos)
    have hcop_sub : m_cop.divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_trans (Nat.dvd_of_mem_divisors hx) hsub) _, hmp_pos.ne'⟩
    have hprev_sub : (m * p ^ k).divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      refine Nat.mem_divisors.mpr ⟨?_, hmp_pos.ne'⟩
      rw [show m * p ^ (k + 1) = (m * p ^ k) * p by rw [pow_succ]; ring]
      exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) p
    have himg_sub : (m * p ^ k).divisors.image (p * ·) ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      refine Nat.mem_divisors.mpr ⟨?_, hmp_pos.ne'⟩
      rw [show m * p ^ (k + 1) = p * (m * p ^ k) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hd)
    have hdisj : Disjoint m_cop.divisors ((m * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hlo hhi
    by_cases hsU : s ≤ U * p ^ k
    · rcases ih s hlo hsU with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hprev_sub, hSsum⟩
    · set r := (s - c) % p
      set q := (s - c) / p
      set t := c + r
      have hr_lt : r < p := Nat.mod_lt _ hppos
      have hdm : p * q + r = s - c := Nat.div_add_mod (s - c) p
      have hs_eq : t + p * q = s := by omega
      have hq_lo : 23 ≤ q := by
        have h1 : p * 23 ≤ p * q := by omega
        exact Nat.le_of_mul_le_mul_left h1 hppos
      have hq_hi : q ≤ U * p ^ k := by
        have h1 : p * q ≤ p * (U * p ^ k) := by
          have : p * (U * p ^ k) = U * p ^ (k + 1) := by rw [pow_succ]; ring
          omega
        exact Nat.le_of_mul_le_mul_left h1 hppos
      have h1 : HasSum m_cop.divisors t := hwin t (by omega) (by omega)
      have h2 : HasSum ((m * p ^ k).divisors.image (p * ·)) (p * q) :=
        hasSum_image_mul hppos (ih q hq_lo hq_hi)
      rcases hasSum_disjoint_union hdisj h1 h2 with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hcop_sub himg_sub), by omega⟩

private lemma goodCov_mul_prime_pow_fast {m U p : ℕ}
    (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (h2475 : 2475 ∣ m)
    (hcov : GoodCov m.divisors U) (hstep : 3 * p + 22 ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) := by
  have hppos : 0 < p := hp.pos
  induction e with
  | zero => simpa using hcov
  | succ k ih =>
    have hpk_pos : 0 < p ^ k := Nat.pow_pos hppos
    have hUk_ge : U ≤ U * p ^ k := Nat.le_mul_of_pos_right U hpk_pos
    have hmk_pos : 0 < m * p ^ k := Nat.mul_pos hm hpk_pos
    have hmp_pos : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (Nat.pow_pos hppos)
    have h2475_k : 2475 ∣ m * p ^ k := dvd_mul_of_dvd_left h2475 _
    have hm_sub : m.divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, hmp_pos.ne'⟩
    have hprev_sub : (m * p ^ k).divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      refine Nat.mem_divisors.mpr ⟨?_, hmp_pos.ne'⟩
      rw [show m * p ^ (k + 1) = (m * p ^ k) * p by rw [pow_succ]; ring]
      exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) p
    have himg_sub : (m * p ^ k).divisors.image (p * ·) ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      refine Nat.mem_divisors.mpr ⟨?_, hmp_pos.ne'⟩
      rw [show m * p ^ (k + 1) = p * (m * p ^ k) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hd)
    have hdisj : Disjoint m.divisors ((m * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hlo hhi
    by_cases hsU : s ≤ U * p ^ k
    · rcases ih s hlo hsU with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hprev_sub, hSsum⟩
    · set r := (s - 23) % p
      set q := (s - 23) / p
      set t := 23 + r
      have hr_lt : r < p := Nat.mod_lt _ hppos
      have hdm : p * q + r = s - 23 := Nat.div_add_mod (s - 23) p
      have hq_lo : 2 ≤ q := by
        have h1 : p * 2 ≤ p * q := by omega
        exact Nat.le_of_mul_le_mul_left h1 hppos
      have hq_hi : q ≤ U * p ^ k := by
        have h1 : p * q ≤ p * (U * p ^ k) := by
          have : p * (U * p ^ k) = U * p ^ (k + 1) := by rw [pow_succ]; ring
          omega
        exact Nat.le_of_mul_le_mul_left h1 hppos
      by_cases hbad : q = 2 ∨ q = 7 ∨ q = 22
      · set q' := q - 1
        set t' := t + p
        have ht'_sum : HasSum m.divisors t' := hcov t' (by omega) (by omega)
        have hq'_sum : HasSum (m * p ^ k).divisors q' :=
          hasSum_mono_dvd hmk_pos h2475_k (seed8_small_cov_2475 q' (by omega))
        have h2 := hasSum_image_mul hppos hq'_sum
        rcases hasSum_disjoint_union hdisj ht'_sum h2 with ⟨S, hSsub, hSsum⟩
        have heq_s : t' + p * q' = s := by
          have hqq : q' + 1 = q := by omega
          calc t' + p * q' = t + p * (q' + 1) := by dsimp only [t']; ring
            _ = t + p * q := by rw [hqq]
            _ = s := by omega
        exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hm_sub himg_sub), by omega⟩
      · have ht_sum : HasSum m.divisors t := hcov t (by omega) (by omega)
        have hq_sum : HasSum (m * p ^ k).divisors q := by
          by_cases hq23 : 23 ≤ q
          · exact ih q hq23 hq_hi
          · exact hasSum_mono_dvd hmk_pos h2475_k (seed8_small_cov_2475 q (by omega))
        have h2 := hasSum_image_mul hppos hq_sum
        rcases hasSum_disjoint_union hdisj ht_sum h2 with ⟨S, hSsub, hSsum⟩
        exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hm_sub himg_sub), by omega⟩

private lemma hasSum_add_mul_prime {A p t c : ℕ}
    (hA : 0 < A) (hp : p.Prime) (hnd : ¬ p ∣ A) (hc : c ∣ A)
    (ht : HasSum A.divisors t) :
    HasSum (A * p).divisors (t + p * c) := by
  have hppos : 0 < p := hp.pos
  have hAp : 0 < A * p := Nat.mul_pos hA hppos
  have hA_sub : A.divisors ⊆ (A * p).divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) p, hAp.ne'⟩
  have himg_sub : A.divisors.image (p * ·) ⊆ (A * p).divisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    refine Nat.mem_divisors.mpr ⟨?_, hAp.ne'⟩
    rw [mul_comm A p]
    exact mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hd)
  have hdisj : Disjoint A.divisors (A.divisors.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
    exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
  have hc_sum : HasSum A.divisors c :=
    ⟨{c}, fun x hx => by
      simp only [Finset.mem_singleton] at hx; subst hx
      exact Nat.mem_divisors.mpr ⟨hc, hA.ne'⟩, by simp⟩
  rcases hasSum_disjoint_union hdisj ht (hasSum_image_mul hppos hc_sum) with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hA_sub himg_sub), hSsum⟩

/- ### Part 3: Core exclusion (`e5 ≥ 3 ∧ e11 ≥ 2`) and Regime 1 (`e11 = 1`) symbolic kill -/

private lemma p1_ge_107 {p1 : ℕ} (hp1 : p1.Prime) (hodd1 : Odd p1) (hlo : 105 ≤ p1) :
    107 ≤ p1 := by
  have hne105 : p1 ≠ 105 := by
    intro h
    rw [h] at hp1
    have h3 : 3 ∣ 105 := ⟨35, by norm_num⟩
    rcases hp1.eq_one_or_self_of_dvd 3 h3 with h1 | h2 <;> omega
  rcases hodd1 with ⟨k, hk⟩
  omega

private lemma not_dvd_prefix_9 {p e5 e11 e103 : ℕ} (hp : p.Prime) (hlo : 107 ≤ p) :
    ¬ p ∣ 9 * 5 ^ e5 * 11 ^ e11 * 103 ^ e103 := by
  intro hd
  rcases hp.dvd_mul.mp hd with h1 | h103
  · rcases hp.dvd_mul.mp h1 with h2 | h11
    · rcases hp.dvd_mul.mp h2 with h9 | h5
      · have := Nat.le_of_dvd (by norm_num) h9; omega
      · have := hp.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
  · have := hp.dvd_of_dvd_pow h103; have := Nat.le_of_dvd (by norm_num) this; omega

private lemma not_both_e5_ge3_e11_ge2
    {e5 e11 e103 : ℕ} (he5 : 3 ≤ e5) (he11 : 2 ≤ e11) (he103 : 1 ≤ e103)
    (hdef0 : 13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 103 e103 <
      2 * (9 * 5 ^ e5 * 11 ^ e11 * 103 ^ e103)) :
    False := by
  have hm5 : 156 * 5 ^ e5 ≤ sigmaPE 5 e5 * 125 := by
    have h := sigmaPE_ratio_mono (p := 5) (by norm_num) he5
    have hs : sigmaPE 5 3 = 156 := by decide
    have hp : (5 : ℕ) ^ 3 = 125 := by norm_num
    rwa [hs, hp] at h
  have hm11 : 133 * 11 ^ e11 ≤ sigmaPE 11 e11 * 121 := by
    have h := sigmaPE_ratio_mono (p := 11) (by norm_num) he11
    have hs : sigmaPE 11 2 = 133 := by decide
    have hp : (11 : ℕ) ^ 2 = 121 := by norm_num
    rwa [hs, hp] at h
  have hm103 : 104 * 103 ^ e103 ≤ sigmaPE 103 e103 * 103 := by
    have h := sigmaPE_ratio_mono (p := 103) (by norm_num) he103
    have hs : sigmaPE 103 1 = 104 := by decide
    have hp : (103 : ℕ) ^ 1 = 103 := by norm_num
    rwa [hs, hp] at h
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul hm5 hm11) hm103
  have h1 : 13 * (156 * 133 * 104) * (5 ^ e5 * 11 ^ e11 * 103 ^ e103) ≤
      13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 103 e103 * (125 * 121 * 103) := by
    have ha : 13 * (156 * 133 * 104) * (5 ^ e5 * 11 ^ e11 * 103 ^ e103) =
        13 * (156 * 5 ^ e5 * (133 * 11 ^ e11) * (104 * 103 ^ e103)) := by ring
    have hb : 13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 103 e103 * (125 * 121 * 103) =
        13 * (sigmaPE 5 e5 * 125 * (sigmaPE 11 e11 * 121) * (sigmaPE 103 e103 * 103)) := by ring
    rw [ha, hb]
    exact Nat.mul_le_mul_left 13 hprod
  have h2 : 13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 103 e103 * (125 * 121 * 103) <
      2 * 9 * (125 * 121 * 103) * (5 ^ e5 * 11 ^ e11 * 103 ^ e103) := by
    have hr := Nat.mul_lt_mul_of_pos_right hdef0 (show 0 < 125 * 121 * 103 by norm_num)
    have hc : 2 * (9 * 5 ^ e5 * 11 ^ e11 * 103 ^ e103) * (125 * 121 * 103) =
        2 * 9 * (125 * 121 * 103) * (5 ^ e5 * 11 ^ e11 * 103 ^ e103) := by ring
    omega
  have h3 : 13 * (156 * 133 * 104) < 2 * 9 * (125 * 121 * 103) :=
    Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  norm_num at h3

private lemma regime1_p1_le_542
    {e5 e103 a1 a2 a3 p1 p2 p3 n : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 99 * 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      156 * sigmaPE 5 e5 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p1 ≤ 542 := by
  by_contra hgt
  have hp1_ge : 543 ≤ p1 := by omega
  have hr5 := sigmaPE_ratio_lt_of_ge (p := 5) (c := 5) (by omega) (le_refl 5) e5
  have hr103 := sigmaPE_ratio_lt_of_ge (p := 103) (c := 103) (by omega) (le_refl 103) e103
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 543) (by omega) hp1_ge a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 545) (by omega) (by omega) a2
  have hrp3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 547) (by omega) (by omega) a3
  have hm4 := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hr5 hr103) hrp1) hrp2) hrp3
  have hconst : 156 * (5 * 103 * 543 * 545 * 547) ≤
      2 * 99 * (4 * 102 * 542 * 544 * 546) := by norm_num
  set Q := 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hscale : (∑ d ∈ n.divisors, d) * (4 * 102 * 542 * 544 * 546) <
      2 * n * (4 * 102 * 542 * 544 * 546) := by
    have hlhs : (∑ d ∈ n.divisors, d) * (4 * 102 * 542 * 544 * 546) =
        156 * (sigmaPE 5 e5 * 4 * (sigmaPE 103 e103 * 102) * (sigmaPE p1 a1 * 542) *
          (sigmaPE p2 a2 * 544) * (sigmaPE p3 a3 * 546)) := by
      rw [hsig_eq]; ring
    have hrhs_prod : 5 * 5 ^ e5 * (103 * 103 ^ e103) * (543 * p1 ^ a1) *
        (545 * p2 ^ a2) * (547 * p3 ^ a3) = (5 * 103 * 543 * 545 * 547) * Q := by
      dsimp only [Q]; ring
    have hlt1 : 156 * (sigmaPE 5 e5 * 4 * (sigmaPE 103 e103 * 102) * (sigmaPE p1 a1 * 542) *
        (sigmaPE p2 a2 * 544) * (sigmaPE p3 a3 * 546)) <
        156 * ((5 * 103 * 543 * 545 * 547) * Q) := by
      rw [← hrhs_prod]
      exact Nat.mul_lt_mul_of_pos_left hm4 (by omega)
    have hle2 : 156 * ((5 * 103 * 543 * 545 * 547) * Q) ≤
        2 * n * (4 * 102 * 542 * 544 * 546) := by
      have hne : 2 * n * (4 * 102 * 542 * 544 * 546) =
          (2 * 99 * (4 * 102 * 542 * 544 * 546)) * Q := by
        rw [hn_eq]; dsimp only [Q]; ring
      rw [hne, ← mul_assoc]
      exact Nat.mul_le_mul_right Q hconst
    rw [hlhs]
    exact lt_of_lt_of_le hlt1 hle2
  have hcontr := Nat.mul_lt_mul_of_pos_right hab (show 0 < 4 * 102 * 542 * 544 * 546 by norm_num)
  omega

private lemma regime1_goodCovA
    {e5 e103 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he5 : 2 ≤ e5) (he103 : 1 ≤ e103) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp1_lo : 107 ≤ p1) (hp1_hi : p1 ≤ 542) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 99 * 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) :
    let A := 99 * 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2
    ∃ U4, GoodCov A.divisors U4 ∧ 2475 * U4 = 2338 * A ∧ 2338 * 103 * 107 * 109 ≤ U4 := by
  set k5 := e5 - 2
  have hk5_eq : 99 * 5 ^ e5 = 2475 * 5 ^ k5 := by
    have : e5 = 2 + k5 := by omega
    rw [this, pow_add]; ring
  have h5p : Nat.Prime 5 := by norm_num
  have h103p : Nat.Prime 103 := by norm_num
  have hpow5 : 1 ≤ 5 ^ k5 := Nat.one_le_pow k5 5 (by norm_num)
  have hpow103 : 103 ≤ 103 ^ e103 := base_le_pow (by omega) he103
  have hpow1 : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
  have hpow2 : p2 ≤ p2 ^ a2 := base_le_pow (by omega) ha2
  have hpow3 : p3 ≤ p3 ^ a3 := base_le_pow (by omega) ha3
  have hn_eq' : n = 2475 * 5 ^ k5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_eq, hk5_eq]
  have hp2_hi : p2 ≤ 6200000 := by
    by_contra hgt
    have h1 : 6200001 ≤ p2 := by omega
    have h2 : 6200001 ≤ p3 := by omega
    have hmul : 2475 * 1 * 103 * 107 * 6200001 * 6200001 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpow5) hpow103) (le_trans hp1_lo hpow1))
        (le_trans h1 hpow2)) (le_trans h2 hpow3)
    have hbig : LIMIT ≤ 2475 * 1 * 103 * 107 * 6200001 * 6200001 := by norm_num [LIMIT]
    omega
  have hc1 := goodCov_mul_div_prime_pow (by norm_num) h5p (by norm_num : 99 ∣ 2475)
    (by norm_num : ¬ 5 ∣ 99) base2475_goodCov win5_cov (by norm_num) k5
  have hU1_ge : 2338 ≤ 2338 * 5 ^ k5 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
  have hnd103 : ¬ 103 ∣ 2475 * 5 ^ k5 := by
    intro hd
    rcases h103p.dvd_mul.mp hd with h1 | h2
    · have : 2475 % 103 ≠ 0 := by norm_num
      exact this (Nat.mod_eq_zero_of_dvd h1)
    · have := h103p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hm1_pos : 0 < 2475 * 5 ^ k5 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  have hc2 := goodCov_mul_prime_pow_fast hm1_pos h103p hnd103 (dvd_mul_right 2475 _) hc1 (by omega) e103
  have hU2_ge : 2338 * 103 ≤ 2338 * 5 ^ k5 * 103 ^ e103 := Nat.mul_le_mul hU1_ge hpow103
  have hnd_p1 : ¬ p1 ∣ 2475 * 5 ^ k5 * 103 ^ e103 := by
    have : 2475 * 5 ^ k5 * 103 ^ e103 = 9 * 5 ^ e5 * 11 ^ 1 * 103 ^ e103 := by
      rw [← hk5_eq]; ring
    rw [this]; exact not_dvd_prefix_9 hp1 hp1_lo
  have hm2_pos : 0 < 2475 * 5 ^ k5 * 103 ^ e103 := Nat.mul_pos hm1_pos (Nat.pow_pos (by norm_num))
  have hc3 := goodCov_mul_prime_pow_fast hm2_pos hp1 hnd_p1
    ⟨5 ^ k5 * 103 ^ e103, by ring⟩ hc2 (by omega) a1
  have hU3_ge : 2338 * 103 * 107 ≤ 2338 * 5 ^ k5 * 103 ^ e103 * p1 ^ a1 :=
    Nat.mul_le_mul hU2_ge (le_trans hp1_lo hpow1)
  have hnd_p2 : ¬ p2 ∣ 2475 * 5 ^ k5 * 103 ^ e103 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | h2
    · have : 2475 * 5 ^ k5 * 103 ^ e103 = 9 * 5 ^ e5 * 11 ^ 1 * 103 ^ e103 := by
        rw [← hk5_eq]; ring
      rw [this] at h1; exact not_dvd_prefix_9 hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hm3_pos : 0 < 2475 * 5 ^ k5 * 103 ^ e103 * p1 ^ a1 :=
    Nat.mul_pos hm2_pos (Nat.pow_pos hp1.pos)
  have hc4 := goodCov_mul_prime_pow_fast hm3_pos hp2 hnd_p2
    ⟨5 ^ k5 * 103 ^ e103 * p1 ^ a1, by ring⟩ hc3 (by omega) a2
  have hU4_ge : 2338 * 103 * 107 * 109 ≤ 2338 * 5 ^ k5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_le_mul hU3_ge (le_trans (by omega) hpow2)
  refine ⟨2338 * 5 ^ k5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2, ?_, ?_, hU4_ge⟩
  · simpa [hk5_eq] using hc4
  · rw [hk5_eq]; ring

private lemma diff_ge_six_of_dvd12_dvd3_odd {A SA : ℕ}
    (hlt : SA < 2 * A) (h12 : 12 ∣ SA) (h3 : 3 ∣ A) (hodd : Odd A) :
    6 ≤ 2 * A - SA := by
  rcases h12 with ⟨q1, rfl⟩
  rcases h3 with ⟨q2, rfl⟩
  rcases hodd with ⟨m, hm⟩
  omega

private lemma diff_ge_two_of_dvd2 {A SA : ℕ} (hlt : SA < 2 * A) (h2 : 2 ∣ SA) :
    2 ≤ 2 * A - SA := by
  rcases h2 with ⟨q, rfl⟩; omega

private lemma delta_add_mul_eq_SA {A SA p3 n S : ℕ}
    (hdef : SA < 2 * A) (hab : 2 * n < S) (hn : n = A * p3) (hsig : S = SA * (p3 + 1)) :
    (S - 2 * n) + (2 * A - SA) * p3 = SA := by
  have hsub : (2 * A - SA) * p3 + SA * p3 = 2 * A * p3 := by
    rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
  have h1 : S = SA * p3 + SA := by rw [hsig, mul_add, mul_one]
  have h2 : 2 * n = 2 * A * p3 := by rw [hn]; ring
  omega

private lemma step_of_U4_lt_delta_r1 {A SA U4 Δ p3 : ℕ}
    (hdef : SA < 2 * A) (hU4eq : 2475 * U4 = 2338 * A) (hU4ge : 2338 * 103 * 107 * 109 ≤ U4)
    (hgt : ¬ Δ ≤ U4) (hDeq : Δ + (2 * A - SA) * p3 = SA) (h6p3 : 6 * p3 ≤ (2 * A - SA) * p3) :
    3 * p3 + 22 ≤ U4 := by omega

private lemma delta_add_2p3_lt {A SA Δ p3 : ℕ}
    (hdef : SA < 2 * A) (hDeq : Δ + (2 * A - SA) * p3 = SA) (h2p3 : 2 * p3 ≤ (2 * A - SA) * p3) :
    Δ + 2 * p3 < 2 * A := by omega

private lemma sub3p3_bounds {A U4 Δ p3 : ℕ}
    (hU4eq : 27225 * U4 = 26351 * A) (hU4ge : 31655166439 ≤ U4)
    (hstep : ¬ 3 * p3 + 22 ≤ U4)
    (hsub1 : ¬ Δ - p3 ≤ U4) (hub : Δ + 2 * p3 < 2 * A) :
    23 ≤ Δ - 3 * p3 ∧ Δ - 3 * p3 ≤ U4 ∧ (Δ - 3 * p3) + p3 * 3 = Δ := by omega

private lemma delta_mod12_eq_six {n S : ℕ} (hab : 2 * n < S)
    (h12 : 12 ∣ S) (h3 : 3 ∣ n) (hodd : Odd n) :
    (S - 2 * n) % 12 = 6 := by
  rcases h12 with ⟨q1, rfl⟩
  rcases h3 with ⟨q2, rfl⟩
  rcases hodd with ⟨m, hm⟩
  omega

private lemma mod12_six_ok {d : ℕ} (h1 : d < 23) (h2 : d % 12 = 6) :
    d = 1 ∨ (3 ≤ d ∧ d < 23 ∧ d ≠ 7 ∧ d ≠ 22) := by omega

private lemma delta_le_of_mul_110_r1 {n S U : ℕ}
    (hmul : S * 110 < 2 * 111 * n) (h1 : 2475 * U = 2338 * n) :
    S - 2 * n ≤ U := by omega

private lemma delta_le_of_mul_110_r2 {n S U : ℕ}
    (hmul : S * 110 < 2 * 111 * n) (h1 : 27225 * U = 26351 * n) :
    S - 2 * n ≤ U := by omega

private lemma regime1_contra
    {e5 e103 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he5 : 2 ≤ e5) (he103 : 1 ≤ e103) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 107 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 99 * 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      156 * sigmaPE 5 e5 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hnd_p3 : ¬ p3 ∣ 99 * 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2)
    (hdefA : 156 * sigmaPE 5 e5 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (99 * 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2)) :
    False := by
  set A := 99 * 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2
  set SA := 156 * sigmaPE 5 e5 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2
  have hA_pos : 0 < A :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos (by norm_num))) (Nat.pow_pos hp1.pos)) (Nat.pow_pos hp2.pos)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hA_pos (Nat.pow_pos hp3.pos)
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 : n < ∑ d ∈ n.properDivisors, d := hw.1
    have h2 : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
    omega
  have hp1_hi : p1 ≤ 542 := regime1_p1_le_542 hp12 hp23 hn_eq hsig_eq hab
  rcases regime1_goodCovA he5 he103 ha1 ha2 ha3 hp1 hp2 hp1_lo hp1_hi hp12 hp23 hn_eq hn_lt with
    ⟨U4, hU4cov, hU4eq, hU4ge⟩
  have h2475_A : 2475 ∣ A := by
    have h5_2 : 5 ^ 2 ∣ 5 ^ e5 := Nat.pow_dvd_pow 5 he5
    rcases h5_2 with ⟨q, hq⟩
    exact ⟨q * 103 ^ e103 * p1 ^ a1 * p2 ^ a2, by dsimp only [A]; rw [hq]; ring⟩
  have h2475_n : 2475 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left h2475_A _
  have h2475_le_n : 2475 ≤ n := Nat.le_of_dvd hn_pos h2475_n
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta_lt_n : Δ < n := by
    have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 111) (by omega) (by omega) a3
    have hmul : (∑ d ∈ n.divisors, d) * 110 < 2 * 111 * n := by
      have hlhs : (∑ d ∈ n.divisors, d) * 110 = SA * (sigmaPE p3 a3 * 110) := by
        rw [hsig_eq]; dsimp only [SA]; ring
      have hrhs : 2 * 111 * n = (2 * A) * (111 * p3 ^ a3) := by
        rw [hn_eq]; dsimp only [A]; ring
      rw [hlhs, hrhs]; exact Nat.mul_lt_mul'' hdefA hr3
    omega
  have hDelta_lt_23 : Δ < 23 := by
    by_contra hge
    have hlo : 23 ≤ Δ := by omega
    by_cases ha3_one : a3 = 1
    · by_cases hleU : Δ ≤ U4
      · rcases hasSum_mono_dvd hn_pos ⟨p3 ^ a3, hn_eq⟩ (hU4cov Δ hlo hleU) with ⟨S, hSsub, hSsum⟩
        exact hw.2 (pseudoperfect_of_sub_eq hn_pos hab (subset_properDivisors_of_sum_lt hSsub (by omega)) hSsum)
      · have hoddA : Odd A := by
          dsimp only [A]
          have h99 : Odd 99 := ⟨49, by norm_num⟩
          have h5 : Odd 5 := ⟨2, by norm_num⟩
          have h103 : Odd 103 := ⟨51, by norm_num⟩
          exact (((h99.mul h5.pow).mul h103.pow).mul hodd1.pow).mul hodd2.pow
        have h12_SA : 12 ∣ SA := ⟨13 * sigmaPE 5 e5 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2, by dsimp only [SA]; ring⟩
        have h3_A : 3 ∣ A := dvd_trans (by norm_num : 3 ∣ 2475) h2475_A
        have hDA_ge6 : 6 ≤ 2 * A - SA := diff_ge_six_of_dvd12_dvd3_odd hdefA h12_SA h3_A hoddA
        have hDelta_eq : Δ + (2 * A - SA) * p3 = SA :=
          delta_add_mul_eq_SA hdefA hab
            (by rw [hn_eq, ha3_one, pow_one])
            (by rw [hsig_eq, ha3_one, sigmaPE_one])
        have h6p3 : 6 * p3 ≤ (2 * A - SA) * p3 := Nat.mul_le_mul_right p3 hDA_ge6
        have hstep : 3 * p3 + 22 ≤ U4 :=
          step_of_U4_lt_delta_r1 hdefA hU4eq hU4ge hleU hDelta_eq h6p3
        have hc5 := goodCov_mul_prime_pow_fast hA_pos hp3 hnd_p3 h2475_A hU4cov hstep 1
        have hDelta_le : Δ ≤ U4 * p3 := by
          have h1 : 2475 * (U4 * p3) = 2338 * n := by
            rw [hn_eq, ha3_one, pow_one]; calc 2475 * (U4 * p3) = (2475 * U4) * p3 := by ring
              _ = (2338 * A) * p3 := by rw [hU4eq]
              _ = 2338 * (A * p3) := by ring
          have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 111) (by omega) (by omega) a3
          have hmul : (∑ d ∈ n.divisors, d) * 110 < 2 * 111 * n := by
            have hlhs : (∑ d ∈ n.divisors, d) * 110 = SA * (sigmaPE p3 a3 * 110) := by
              rw [hsig_eq]; dsimp only [SA]; ring
            have hrhs : 2 * 111 * n = (2 * A) * (111 * p3 ^ a3) := by
              rw [hn_eq]; dsimp only [A]; ring
            rw [hlhs, hrhs]; exact Nat.mul_lt_mul'' hdefA hr3
          exact delta_le_of_mul_110_r1 hmul h1
        rcases hc5 Δ hlo (by simpa [pow_one] using hDelta_le) with ⟨S, hSsub, hSsum⟩
        have hSsub' : S ⊆ n.divisors := by simpa [hn_eq, ha3_one] using hSsub
        exact hw.2 (pseudoperfect_of_sub_eq hn_pos hab (subset_properDivisors_of_sum_lt hSsub' (by omega)) hSsum)
    · have hp3_hi : p3 ≤ 600000 := by
        by_contra hgt
        have h5_2 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by norm_num) he5
        have h103_1 : 103 ≤ 103 ^ e103 := base_le_pow (by omega) he103
        have h1 : 107 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
        have h2 : 109 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
        have h3 : 600001 ^ 2 ≤ p3 ^ a3 :=
          le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by omega))
        have hmul : 99 * 5 ^ 2 * 103 * 107 * 109 * 600001 ^ 2 ≤ n := by
          rw [hn_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ h5_2) h103_1) h1) h2) h3
        have hbig : LIMIT ≤ 99 * 5 ^ 2 * 103 * 107 * 109 * 600001 ^ 2 := by norm_num [LIMIT]
        omega
      have hstep2 : 3 * p3 + 22 ≤ U4 :=
        le_trans (by omega : 3 * p3 + 22 ≤ 2338 * 103 * 107 * 109) hU4ge
      have hc5 := goodCov_mul_prime_pow_fast hA_pos hp3 hnd_p3 h2475_A hU4cov hstep2 a3
      have hDelta_le : Δ ≤ U4 * p3 ^ a3 := by
        have h1 : 2475 * (U4 * p3 ^ a3) = 2338 * n := by
          rw [hn_eq]; calc 2475 * (U4 * p3 ^ a3) = (2475 * U4) * p3 ^ a3 := by ring
            _ = (2338 * A) * p3 ^ a3 := by rw [hU4eq]
            _ = 2338 * (A * p3 ^ a3) := by ring
        have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 111) (by omega) (by omega) a3
        have hmul : (∑ d ∈ n.divisors, d) * 110 < 2 * 111 * n := by
          have hlhs : (∑ d ∈ n.divisors, d) * 110 = SA * (sigmaPE p3 a3 * 110) := by
            rw [hsig_eq]; dsimp only [SA]; ring
          have hrhs : 2 * 111 * n = (2 * A) * (111 * p3 ^ a3) := by
            rw [hn_eq]; dsimp only [A]; ring
          rw [hlhs, hrhs]; exact Nat.mul_lt_mul'' hdefA hr3
        exact delta_le_of_mul_110_r1 hmul h1
      rcases hc5 Δ hlo hDelta_le with ⟨S, hSsub, hSsum⟩
      have hSsub' : S ⊆ n.divisors := by simpa [hn_eq] using hSsub
      exact hw.2 (pseudoperfect_of_sub_eq hn_pos hab (subset_properDivisors_of_sum_lt hSsub' (by omega)) hSsum)
  have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]
    exact ⟨13 * sigmaPE 5 e5 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have h3_n : 3 ∣ n := dvd_trans (by norm_num : 3 ∣ 2475) h2475_n
  have hodd_n : Odd n := by
    rw [hn_eq]
    have h99 : Odd 99 := ⟨49, by norm_num⟩
    have h5 : Odd 5 := ⟨2, by norm_num⟩
    have h103 : Odd 103 := ⟨51, by norm_num⟩
    exact ((((h99.mul h5.pow).mul h103.pow).mul hodd1.pow).mul hodd2.pow).mul hodd3.pow
  have hmod12 : Δ % 12 = 6 := delta_mod12_eq_six hab h12_sig h3_n hodd_n
  rcases hasSum_mono_dvd hn_pos h2475_n (seed8_small_cov_2475 Δ (mod12_six_ok hDelta_lt_23 hmod12)) with ⟨S, hSsub, hSsum⟩
  exact hw.2 (pseudoperfect_of_sub_eq hn_pos hab (subset_properDivisors_of_sum_lt hSsub (by omega)) hSsum)

/- ### Part 4: Regime 2 (`e5 = 2`, `e11 ≥ 2`) symbolic reduction -/

private lemma regime2_p1_le_570
    {e11 e103 a1 a2 a3 p1 p2 p3 n : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p1 ≤ 570 := by
  by_contra hgt
  have hp1_ge : 571 ≤ p1 := by omega
  have hr11 := sigmaPE_ratio_lt_of_ge (p := 11) (c := 11) (by omega) (le_refl 11) e11
  have hr103 := sigmaPE_ratio_lt_of_ge (p := 103) (c := 103) (by omega) (le_refl 103) e103
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 571) (by omega) hp1_ge a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 573) (by omega) (by omega) a2
  have hrp3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 575) (by omega) (by omega) a3
  have hm4 := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hr11 hr103) hrp1) hrp2) hrp3
  have hconst : 403 * (11 * 103 * 571 * 573 * 575) ≤
      2 * 225 * (10 * 102 * 570 * 572 * 574) := by norm_num
  set Q := 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hscale : (∑ d ∈ n.divisors, d) * (10 * 102 * 570 * 572 * 574) <
      2 * n * (10 * 102 * 570 * 572 * 574) := by
    have hlhs : (∑ d ∈ n.divisors, d) * (10 * 102 * 570 * 572 * 574) =
        403 * (sigmaPE 11 e11 * 10 * (sigmaPE 103 e103 * 102) * (sigmaPE p1 a1 * 570) *
          (sigmaPE p2 a2 * 572) * (sigmaPE p3 a3 * 574)) := by
      rw [hsig_eq]; ring
    have hrhs_prod : 11 * 11 ^ e11 * (103 * 103 ^ e103) * (571 * p1 ^ a1) *
        (573 * p2 ^ a2) * (575 * p3 ^ a3) = (11 * 103 * 571 * 573 * 575) * Q := by
      dsimp only [Q]; ring
    have hlt1 : 403 * (sigmaPE 11 e11 * 10 * (sigmaPE 103 e103 * 102) * (sigmaPE p1 a1 * 570) *
        (sigmaPE p2 a2 * 572) * (sigmaPE p3 a3 * 574)) <
        403 * ((11 * 103 * 571 * 573 * 575) * Q) := by
      rw [← hrhs_prod]
      exact Nat.mul_lt_mul_of_pos_left hm4 (by omega)
    have hle2 : 403 * ((11 * 103 * 571 * 573 * 575) * Q) ≤
        2 * n * (10 * 102 * 570 * 572 * 574) := by
      have hne : 2 * n * (10 * 102 * 570 * 572 * 574) =
          (2 * 225 * (10 * 102 * 570 * 572 * 574)) * Q := by
        rw [hn_eq]; dsimp only [Q]; ring
      rw [hne, ← mul_assoc]
      exact Nat.mul_le_mul_right Q hconst
    rw [hlhs]
    exact lt_of_lt_of_le hlt1 hle2
  have hcontr := Nat.mul_lt_mul_of_pos_right hab (show 0 < 10 * 102 * 570 * 572 * 574 by norm_num)
  omega

private lemma regime2_goodCovA
    {e11 e103 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he11 : 2 ≤ e11) (he103 : 1 ≤ e103) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp1_lo : 107 ≤ p1) (hp1_hi : p1 ≤ 570) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) :
    let A := 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2
    ∃ U4, GoodCov A.divisors U4 ∧ 27225 * U4 = 26351 * A ∧ 26351 * 103 * 107 * 109 ≤ U4 := by
  set k11 := e11 - 2
  have hk11_eq : 225 * 11 ^ e11 = 27225 * 11 ^ k11 := by
    have : e11 = 2 + k11 := by omega
    rw [this, pow_add]; ring
  have h11p : Nat.Prime 11 := by norm_num
  have h103p : Nat.Prime 103 := by norm_num
  have hpow11 : 1 ≤ 11 ^ k11 := Nat.one_le_pow k11 11 (by norm_num)
  have hpow103 : 103 ≤ 103 ^ e103 := base_le_pow (by omega) he103
  have hpow1 : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
  have hpow2 : p2 ≤ p2 ^ a2 := base_le_pow (by omega) ha2
  have hpow3 : p3 ≤ p3 ^ a3 := base_le_pow (by omega) ha3
  have hn_eq' : n = 27225 * 11 ^ k11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_eq, hk11_eq]
  have hp2_hi : p2 ≤ 1900000 := by
    by_contra hgt
    have h1 : 1900001 ≤ p2 := by omega
    have h2 : 1900001 ≤ p3 := by omega
    have hmul : 27225 * 1 * 103 * 107 * 1900001 * 1900001 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpow11) hpow103) (le_trans hp1_lo hpow1))
        (le_trans h1 hpow2)) (le_trans h2 hpow3)
    have hbig : LIMIT ≤ 27225 * 1 * 103 * 107 * 1900001 * 1900001 := by norm_num [LIMIT]
    omega
  have hc1 := goodCov_mul_div_prime_pow (by norm_num) h11p (by norm_num : 225 ∣ 27225)
    (by norm_num : ¬ 11 ∣ 225) base27225_goodCov win11_cov (by norm_num) k11
  have hU1_ge : 26351 ≤ 26351 * 11 ^ k11 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
  have hnd103 : ¬ 103 ∣ 27225 * 11 ^ k11 := by
    intro hd
    rcases h103p.dvd_mul.mp hd with h1 | h2
    · have : 27225 % 103 ≠ 0 := by norm_num
      exact this (Nat.mod_eq_zero_of_dvd h1)
    · have := h103p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hm1_pos : 0 < 27225 * 11 ^ k11 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  have hc2 := goodCov_mul_prime_pow_fast hm1_pos h103p hnd103
    ⟨11 * 11 ^ k11, by ring⟩ hc1 (by omega) e103
  have hU2_ge : 26351 * 103 ≤ 26351 * 11 ^ k11 * 103 ^ e103 := Nat.mul_le_mul hU1_ge hpow103
  have hnd_p1 : ¬ p1 ∣ 27225 * 11 ^ k11 * 103 ^ e103 := by
    have : 27225 * 11 ^ k11 * 103 ^ e103 = 9 * 5 ^ 2 * 11 ^ e11 * 103 ^ e103 := by
      rw [← hk11_eq]; ring
    rw [this]; exact not_dvd_prefix_9 hp1 hp1_lo
  have hm2_pos : 0 < 27225 * 11 ^ k11 * 103 ^ e103 := Nat.mul_pos hm1_pos (Nat.pow_pos (by norm_num))
  have hc3 := goodCov_mul_prime_pow_fast hm2_pos hp1 hnd_p1
    ⟨11 * 11 ^ k11 * 103 ^ e103, by ring⟩ hc2 (by omega) a1
  have hU3_ge : 26351 * 103 * 107 ≤ 26351 * 11 ^ k11 * 103 ^ e103 * p1 ^ a1 :=
    Nat.mul_le_mul hU2_ge (le_trans hp1_lo hpow1)
  have hnd_p2 : ¬ p2 ∣ 27225 * 11 ^ k11 * 103 ^ e103 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | h2
    · have : 27225 * 11 ^ k11 * 103 ^ e103 = 9 * 5 ^ 2 * 11 ^ e11 * 103 ^ e103 := by
        rw [← hk11_eq]; ring
      rw [this] at h1; exact not_dvd_prefix_9 hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hm3_pos : 0 < 27225 * 11 ^ k11 * 103 ^ e103 * p1 ^ a1 :=
    Nat.mul_pos hm2_pos (Nat.pow_pos hp1.pos)
  have hc4 := goodCov_mul_prime_pow_fast hm3_pos hp2 hnd_p2
    ⟨11 * 11 ^ k11 * 103 ^ e103 * p1 ^ a1, by ring⟩ hc3 (by omega) a2
  have hU4_ge : 26351 * 103 * 107 * 109 ≤ 26351 * 11 ^ k11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_le_mul hU3_ge (le_trans (by omega) hpow2)
  refine ⟨26351 * 11 ^ k11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2, ?_, ?_, hU4_ge⟩
  · simpa [hk11_eq] using hc4
  · rw [hk11_eq]; ring

private lemma regime2_delta_lt_23
    {e11 e103 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he11 : 2 ≤ e11) (he103 : 1 ≤ e103) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2)
    (hp1_lo : 107 ≤ p1) (hp1_hi : p1 ≤ 570) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hn_pos : 0 < n) (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (hnp : ¬ n.Pseudoperfect)
    (hnd_p3 : ¬ p3 ∣ 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2)
    (hdefA : 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2)) :
    (∑ d ∈ n.divisors, d) - 2 * n < 23 := by
  set A := 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2
  set SA := 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2
  have hA_pos : 0 < A :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos (by norm_num))) (Nat.pow_pos hp1.pos)) (Nat.pow_pos hp2.pos)
  rcases regime2_goodCovA he11 he103 ha1 ha2 ha3 hp1 hp2 hp1_lo hp1_hi hp12 hp23 hn_eq hn_lt with
    ⟨U4, hU4cov, hU4eq, hU4ge⟩
  have h2475_A : 2475 ∣ A := by
    have h11_2 : 11 ^ 2 ∣ 11 ^ e11 := Nat.pow_dvd_pow 11 he11
    rcases h11_2 with ⟨q, hq⟩
    exact ⟨11 * q * 103 ^ e103 * p1 ^ a1 * p2 ^ a2, by dsimp only [A]; rw [hq]; ring⟩
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hmul_110 : (∑ d ∈ n.divisors, d) * 110 < 2 * 111 * n := by
    have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 111) (by omega) (by omega) a3
    have hlhs : (∑ d ∈ n.divisors, d) * 110 = SA * (sigmaPE p3 a3 * 110) := by
      rw [hsig_eq]; dsimp only [SA]; ring
    have hrhs : 2 * 111 * n = (2 * A) * (111 * p3 ^ a3) := by
      rw [hn_eq]; dsimp only [A]; ring
    rw [hlhs, hrhs]; exact Nat.mul_lt_mul'' hdefA hr3
  have hDelta_lt_n : Δ < n := by omega
  by_contra hge
  have hlo : 23 ≤ Δ := by omega
  by_cases ha3_one : a3 = 1
  · by_cases hstep : 3 * p3 + 22 ≤ U4
    · have hc5 := goodCov_mul_prime_pow_fast hA_pos hp3 hnd_p3 h2475_A hU4cov hstep 1
      have h1 : 27225 * (U4 * p3) = 26351 * n := by
        rw [hn_eq, ha3_one, pow_one]
        calc 27225 * (U4 * p3) = (27225 * U4) * p3 := by ring
          _ = (26351 * A) * p3 := by rw [hU4eq]
          _ = 26351 * (A * p3) := by ring
      have hDelta_le : Δ ≤ U4 * p3 := by omega
      rcases hc5 Δ hlo (by simpa [pow_one] using hDelta_le) with ⟨S, hSsub, hSsum⟩
      have hSsub' : S ⊆ n.divisors := by simpa [hn_eq, ha3_one] using hSsub
      exact hnp (pseudoperfect_of_sub_eq hn_pos hab (subset_properDivisors_of_sum_lt hSsub' (by omega)) hSsum)
    · have hp3_hi : p3 ≤ 30576277500 := by
        by_contra hgt
        have h11_2 : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by norm_num) he11
        have h103_1 : 103 ≤ 103 ^ e103 := base_le_pow (by omega) he103
        have h1 : 107 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
        have h2 : 109 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
        have hmul : 225 * 11 ^ 2 * 103 * 107 * 109 * 30576277501 ≤ n := by
          rw [hn_eq, ha3_one, pow_one]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ h11_2) h103_1) h1) h2) (by omega)
        have hbig : LIMIT ≤ 225 * 11 ^ 2 * 103 * 107 * 109 * 30576277501 := by norm_num [LIMIT]
        omega
      have hp3_le_U4 : p3 + 23 ≤ U4 := by omega
      have hsome_odd : Odd e11 ∨ Odd e103 ∨ Odd a1 ∨ Odd a2 := by
        by_contra hnone
        have he103_2 : 2 ≤ e103 := by
          have : e103 % 2 = 0 := by by_contra hmod; exact hnone (Or.inr (Or.inl ⟨e103 / 2, by omega⟩))
          omega
        have ha1_2 : 2 ≤ a1 := by
          have : a1 % 2 = 0 := by by_contra hmod; exact hnone (Or.inr (Or.inr (Or.inl ⟨a1 / 2, by omega⟩)))
          omega
        have ha2_2 : 2 ≤ a2 := by
          have : a2 % 2 = 0 := by by_contra hmod; exact hnone (Or.inr (Or.inr (Or.inr ⟨a2 / 2, by omega⟩)))
          omega
        have h11 : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by norm_num) he11
        have h103 : 103 ^ 2 ≤ 103 ^ e103 := Nat.pow_le_pow_right (by norm_num) he103_2
        have h1 : 107 ^ 2 ≤ p1 ^ a1 :=
          le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right (by omega) ha1_2)
        have h2 : 109 ^ 2 ≤ p2 ^ a2 :=
          le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) ha2_2)
        have hp3_big : 26000 ≤ p3 := by omega
        have hmul : 225 * 11 ^ 2 * 103 ^ 2 * 107 ^ 2 * 109 ^ 2 * 26000 ≤ n := by
          rw [hn_eq, ha3_one, pow_one]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ h11) h103) h1) h2) hp3_big
        have hbig : LIMIT ≤ 225 * 11 ^ 2 * 103 ^ 2 * 107 ^ 2 * 109 ^ 2 * 26000 := by norm_num [LIMIT]
        omega
      have h2_SA : 2 ∣ SA := by
        dsimp only [SA]
        rcases hsome_odd with h | h | h | h
        · rcases two_dvd_sigmaPE_of_odd (⟨5, by norm_num⟩ : Odd 11) h with ⟨q, hq⟩
          exact ⟨403 * q * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2, by rw [hq]; ring⟩
        · rcases two_dvd_sigmaPE_of_odd (⟨51, by norm_num⟩ : Odd 103) h with ⟨q, hq⟩
          exact ⟨403 * sigmaPE 11 e11 * q * sigmaPE p1 a1 * sigmaPE p2 a2, by rw [hq]; ring⟩
        · rcases two_dvd_sigmaPE_of_odd hodd1 h with ⟨q, hq⟩
          exact ⟨403 * sigmaPE 11 e11 * sigmaPE 103 e103 * q * sigmaPE p2 a2, by rw [hq]; ring⟩
        · rcases two_dvd_sigmaPE_of_odd hodd2 h with ⟨q, hq⟩
          exact ⟨403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * q, by rw [hq]; ring⟩
      have hDA_ge2 : 2 ≤ 2 * A - SA := diff_ge_two_of_dvd2 hdefA h2_SA
      have hDelta_eq : Δ + (2 * A - SA) * p3 = SA :=
        delta_add_mul_eq_SA hdefA hab
          (by rw [hn_eq, ha3_one, pow_one])
          (by rw [hsig_eq, ha3_one, sigmaPE_one])
      have h2p3 : 2 * p3 ≤ (2 * A - SA) * p3 := Nat.mul_le_mul_right p3 hDA_ge2
      have hDelta_ub : Δ + 2 * p3 < 2 * A := delta_add_2p3_lt hdefA hDelta_eq h2p3
      have hn_Ap : n = A * p3 := by rw [hn_eq, ha3_one, pow_one]
      by_cases hleU : Δ ≤ U4
      · rcases hasSum_mono_dvd hn_pos ⟨p3, hn_Ap⟩ (hU4cov Δ hlo hleU) with ⟨S, hSsub, hSsum⟩
        exact hnp (pseudoperfect_of_sub_eq hn_pos hab (subset_properDivisors_of_sum_lt hSsub (hSsum.trans_lt hDelta_lt_n)) hSsum)
      · by_cases hsub1 : Δ - p3 ≤ U4
        · have ht1 : HasSum A.divisors (Δ - p3) := hU4cov (Δ - p3) (by omega) hsub1
          have hs := hasSum_add_mul_prime hA_pos hp3 hnd_p3 (one_dvd A) ht1
          have heq : (Δ - p3) + p3 * 1 = Δ := by omega
          rw [← hn_Ap, heq] at hs
          rcases hs with ⟨S, hSsub, hSsum⟩
          exact hnp (pseudoperfect_of_sub_eq hn_pos hab (subset_properDivisors_of_sum_lt hSsub (hSsum.trans_lt hDelta_lt_n)) hSsum)
        · rcases sub3p3_bounds hU4eq hU4ge hstep hsub1 hDelta_ub with ⟨h3lo, h3hi, heq⟩
          have ht3 : HasSum A.divisors (Δ - 3 * p3) := hU4cov (Δ - 3 * p3) h3lo h3hi
          have h3_A : 3 ∣ A := dvd_trans (by norm_num : 3 ∣ 2475) h2475_A
          have hs := hasSum_add_mul_prime hA_pos hp3 hnd_p3 h3_A ht3
          rw [← hn_Ap, heq] at hs
          rcases hs with ⟨S, hSsub, hSsum⟩
          exact hnp (pseudoperfect_of_sub_eq hn_pos hab (subset_properDivisors_of_sum_lt hSsub (hSsum.trans_lt hDelta_lt_n)) hSsum)
  · have hp3_hi : p3 ≤ 180000 := by
      by_contra hgt
      have h11_2 : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by norm_num) he11
      have h103_1 : 103 ≤ 103 ^ e103 := base_le_pow (by omega) he103
      have h1 : 107 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
      have h2 : 109 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
      have h3 : 180001 ^ 2 ≤ p3 ^ a3 :=
        le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by omega))
      have hmul : 225 * 11 ^ 2 * 103 * 107 * 109 * 180001 ^ 2 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ h11_2) h103_1) h1) h2) h3
      have hbig : LIMIT ≤ 225 * 11 ^ 2 * 103 * 107 * 109 * 180001 ^ 2 := by norm_num [LIMIT]
      omega
    have hstep2 : 3 * p3 + 22 ≤ U4 :=
      le_trans (by omega : 3 * p3 + 22 ≤ 26351 * 103 * 107 * 109) hU4ge
    have hc5 := goodCov_mul_prime_pow_fast hA_pos hp3 hnd_p3 h2475_A hU4cov hstep2 a3
    have h1 : 27225 * (U4 * p3 ^ a3) = 26351 * n := by
      rw [hn_eq]
      calc 27225 * (U4 * p3 ^ a3) = (27225 * U4) * p3 ^ a3 := by ring
        _ = (26351 * A) * p3 ^ a3 := by rw [hU4eq]
        _ = 26351 * (A * p3 ^ a3) := by ring
    have hDelta_le : Δ ≤ U4 * p3 ^ a3 := delta_le_of_mul_110_r2 hmul_110 h1
    rcases hc5 Δ hlo hDelta_le with ⟨S, hSsub, hSsum⟩
    have hSsub' : S ⊆ n.divisors := by simpa [hn_eq] using hSsub
    exact hnp (pseudoperfect_of_sub_eq hn_pos hab (subset_properDivisors_of_sum_lt hSsub' (hSsum.trans_lt hDelta_lt_n)) hSsum)

private lemma regime2_delta_and_exps
    {e11 e103 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he11 : 2 ≤ e11) (he103 : 1 ≤ e103) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 107 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hn_pos : 0 < n) (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (hnp : ¬ n.Pseudoperfect)
    (hDelta_lt : (∑ d ∈ n.divisors, d) - 2 * n < 23) :
    let Δ := (∑ d ∈ n.divisors, d) - 2 * n
    (Δ = 2 ∨ Δ = 22) ∧ ¬ 3 ∣ ∑ d ∈ n.divisors, d ∧ ¬ 5 ∣ ∑ d ∈ n.divisors, d ∧
    ((e11 = 2 ∧ e103 = 1) ∨ (e11 = 2 ∧ e103 = 4) ∨ (e11 = 6 ∧ e103 = 1) ∨
      (e11 = 8 ∧ e103 = 1) ∨ (e11 = 10 ∧ e103 = 1)) := by
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hdvd2475 : 2475 ∣ n := by
    have h11_2 : 11 ^ 2 ∣ 11 ^ e11 := Nat.pow_dvd_pow 11 he11
    rcases h11_2 with ⟨q, hq⟩
    exact ⟨11 * q * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq, hq]; ring⟩
  have h2475_le : 2475 ≤ n := Nat.le_of_dvd hn_pos hdvd2475
  have hDelta_2_7_22 : Δ = 2 ∨ Δ = 7 ∨ Δ = 22 := by
    by_contra hnot
    rcases hasSum_mono_dvd hn_pos hdvd2475 (seed8_small_cov_2475 Δ (by omega)) with ⟨S, hSsub, hSsum⟩
    exact hnp (pseudoperfect_of_sub_eq hn_pos hab (subset_properDivisors_of_sum_lt hSsub (by omega)) hSsum)
  have h3_n : 3 ∣ n := dvd_trans (by norm_num : 3 ∣ 2475) hdvd2475
  have h5_n : 5 ∣ n := dvd_trans (by norm_num : 5 ∣ 2475) hdvd2475
  have hnd3 : ¬ 3 ∣ ∑ d ∈ n.divisors, d := by
    rcases h3_n with ⟨q, hq⟩
    intro ⟨r, hr⟩
    rcases hDelta_2_7_22 with h | h | h <;> omega
  have hnd5 : ¬ 5 ∣ ∑ d ∈ n.divisors, d := by
    rcases h5_n with ⟨q, hq⟩
    intro ⟨r, hr⟩
    rcases hDelta_2_7_22 with h | h | h <;> omega
  have hpow11_2 : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by norm_num) he11
  have hpow103 : 103 ≤ 103 ^ e103 := base_le_pow (by omega) he103
  have hpow1 : 107 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have hpow2 : 109 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
  have hpow3 : 111 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
  have he11_le : e11 ≤ 10 := by
    by_contra hgt
    have h11 : 11 ^ 11 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 225 * 11 ^ 11 * 103 * 107 * 109 * 111 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ h11) hpow103) hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 225 * 11 ^ 11 * 103 * 107 * 109 * 111 := by norm_num [LIMIT]
    omega
  have he103_le : e103 ≤ 5 := by
    by_contra hgt
    have h6 : 103 ^ 6 ≤ 103 ^ e103 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 225 * 11 ^ 2 * 103 ^ 6 * 107 * 109 * 111 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpow11_2) h6) hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 225 * 11 ^ 2 * 103 ^ 6 * 107 * 109 * 111 := by norm_num [LIMIT]
    omega
  have he11_cases : e11 = 2 ∨ e11 = 6 ∨ e11 = 8 ∨ e11 = 10 := by
    have hall : e11 = 2 ∨ e11 = 3 ∨ e11 = 4 ∨ e11 = 5 ∨ e11 = 6 ∨ e11 = 7 ∨ e11 = 8 ∨ e11 = 9 ∨ e11 = 10 := by omega
    rcases hall with h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 11 3 = 3 * 488 := by decide
      rw [hd]; exact ⟨403 * 488 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exfalso; apply hnd5; rw [hsig_eq, h]
      have hd : sigmaPE 11 4 = 5 * 3221 := by decide
      rw [hd]; exact ⟨403 * 3221 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 11 5 = 3 * 59052 := by decide
      rw [hd]; exact ⟨403 * 59052 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exact Or.inr (Or.inl h)
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 11 7 = 3 * 7145296 := by decide
      rw [hd]; exact ⟨403 * 7145296 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 11 9 = 3 * 864580820 := by decide
      rw [hd]; exact ⟨403 * 864580820 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exact Or.inr (Or.inr (Or.inr h))
  have he103_cases : e103 = 1 ∨ e103 = 4 := by
    have hall : e103 = 1 ∨ e103 = 2 ∨ e103 = 3 ∨ e103 = 4 ∨ e103 = 5 := by omega
    rcases hall with h | h | h | h | h
    · exact Or.inl h
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 103 2 = 3 * 3571 := by decide
      rw [hd]; exact ⟨403 * sigmaPE 11 e11 * 3571 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exfalso; apply hnd5; rw [hsig_eq, h]
      have hd : sigmaPE 103 3 = 5 * 220688 := by decide
      rw [hd]; exact ⟨403 * sigmaPE 11 e11 * 220688 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exact Or.inr h
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 103 5 = 3 * 3902131688 := by decide
      rw [hd]; exact ⟨403 * sigmaPE 11 e11 * 3902131688 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hnot_both : ¬ (6 ≤ e11 ∧ e103 = 4) := by
    rintro ⟨h6, h4⟩
    have h11_6 : 11 ^ 6 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by norm_num) h6
    have hmul : 225 * 11 ^ 6 * 103 ^ 4 * 107 * 109 * 111 ≤ n := by
      rw [hn_eq, h4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ h11_6) (le_refl _)) hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 225 * 11 ^ 6 * 103 ^ 4 * 107 * 109 * 111 := by norm_num [LIMIT]
    omega
  have hne7 : Δ ≠ 7 := by
    intro h7
    have hnd2 : ¬ 2 ∣ ∑ d ∈ n.divisors, d := by intro ⟨q, hq⟩; omega
    have he103_4 : e103 = 4 := by
      rcases he103_cases with h1 | h4
      · exfalso; apply hnd2; rw [hsig_eq, h1]
        have hs1 : sigmaPE 103 1 = 2 * 52 := by decide
        rw [hs1]; exact ⟨403 * sigmaPE 11 e11 * 52 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
      · exact h4
    have ha1_2 : 2 ≤ a1 := by
      have : a1 % 2 = 0 := by
        by_contra hmod
        apply hnd2; rw [hsig_eq]
        rcases two_dvd_sigmaPE_of_odd hodd1 (⟨a1 / 2, by omega⟩ : Odd a1) with ⟨q, hq⟩
        exact ⟨403 * sigmaPE 11 e11 * sigmaPE 103 e103 * q * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hq]; ring⟩
      omega
    have ha2_2 : 2 ≤ a2 := by
      have : a2 % 2 = 0 := by
        by_contra hmod
        apply hnd2; rw [hsig_eq]
        rcases two_dvd_sigmaPE_of_odd hodd2 (⟨a2 / 2, by omega⟩ : Odd a2) with ⟨q, hq⟩
        exact ⟨403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * q * sigmaPE p3 a3, by rw [hq]; ring⟩
      omega
    have ha3_2 : 2 ≤ a3 := by
      have : a3 % 2 = 0 := by
        by_contra hmod
        apply hnd2; rw [hsig_eq]
        rcases two_dvd_sigmaPE_of_odd hodd3 (⟨a3 / 2, by omega⟩ : Odd a3) with ⟨q, hq⟩
        exact ⟨403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * q, by rw [hq]; ring⟩
      omega
    have h1 : 107 ^ 2 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right (by omega) ha1_2)
    have h2 : 109 ^ 2 ≤ p2 ^ a2 :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) ha2_2)
    have h3 : 111 ^ 2 ≤ p3 ^ a3 :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) ha3_2)
    have hmul : 225 * 11 ^ 2 * 103 ^ 4 * 107 ^ 2 * 109 ^ 2 * 111 ^ 2 ≤ n := by
      rw [hn_eq, he103_4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpow11_2) (le_refl _)) h1) h2) h3
    have hbig : LIMIT ≤ 225 * 11 ^ 2 * 103 ^ 4 * 107 ^ 2 * 109 ^ 2 * 111 ^ 2 := by norm_num [LIMIT]
    omega
  have hDelta_2_22 : Δ = 2 ∨ Δ = 22 := by rcases hDelta_2_7_22 with h | h | h <;> tauto
  refine ⟨hDelta_2_22, hnd3, hnd5, ?_⟩
  rcases he11_cases with h11 | h11 | h11 | h11 <;> rcases he103_cases with h103 | h103
  · exact Or.inl ⟨h11, h103⟩
  · exact Or.inr (Or.inl ⟨h11, h103⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h11, h103⟩))
  · exfalso; exact hnot_both ⟨by omega, h103⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h11, h103⟩)))
  · exfalso; exact hnot_both ⟨by omega, h103⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h11, h103⟩)))
  · exfalso; exact hnot_both ⟨by omega, h103⟩

/- ### Part 5: Part B — Dynamic `p2` cap, `allUpTo` tail-recursive sieve, and 11 `decide +kernel` shards -/

private lemma p2_le_of_abundant
    {A1 S1 p2 p3 a2 a3 : ℕ}
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : S1 < 2 * A1)
    (hab : 2 * (A1 * p2 ^ a2 * p3 ^ a3) < S1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 ≤ 2 * S1 / (2 * A1 - S1) + 1 := by
  set D1 := 2 * A1 - S1
  have hD1_pos : 0 < D1 := by omega
  have hr2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := p2) (by omega) (le_refl p2) a2
  have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := p2 + 2) (by omega) hp23 a3
  have hm := Nat.mul_lt_mul'' hr2 hr3
  have hS1_pos : 0 < S1 := by
    by_contra h0
    have : S1 = 0 := by omega
    rw [this] at hab; simp at hab
  have h1 : 2 * (A1 * p2 ^ a2 * p3 ^ a3) * ((p2 - 1) * (p2 + 1)) <
      S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((p2 - 1) * (p2 + 1)) :=
    Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega) (by omega))
  have h2 : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((p2 - 1) * (p2 + 1)) <
      S1 * (p2 * p2 ^ a2 * ((p2 + 2) * p3 ^ a3)) := by
    have hlhs : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((p2 - 1) * (p2 + 1)) =
        S1 * (sigmaPE p2 a2 * (p2 - 1) * (sigmaPE p3 a3 * (p2 + 1))) := by ring
    rw [hlhs]
    exact Nat.mul_lt_mul_of_pos_left hm hS1_pos
  have h3 : 2 * A1 * ((p2 - 1) * (p2 + 1)) * (p2 ^ a2 * p3 ^ a3) <
      S1 * (p2 * (p2 + 2)) * (p2 ^ a2 * p3 ^ a3) := by
    have ha : 2 * (A1 * p2 ^ a2 * p3 ^ a3) * ((p2 - 1) * (p2 + 1)) =
        2 * A1 * ((p2 - 1) * (p2 + 1)) * (p2 ^ a2 * p3 ^ a3) := by ring
    have hb : S1 * (p2 * p2 ^ a2 * ((p2 + 2) * p3 ^ a3)) =
        S1 * (p2 * (p2 + 2)) * (p2 ^ a2 * p3 ^ a3) := by ring
    omega
  have h4 : 2 * A1 * ((p2 - 1) * (p2 + 1)) < S1 * (p2 * (p2 + 2)) :=
    Nat.lt_of_mul_lt_mul_right h3
  have h5 : D1 * (p2 - 1) * (p2 + 1) < 2 * S1 * (p2 + 1) := by
    have hsplit : 2 * A1 = D1 + S1 := by omega
    have hdiff : p2 * (p2 + 2) = (p2 - 1) * (p2 + 1) + (2 * p2 + 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ p2)
      simp only [add_tsub_cancel_left]
      ring
    rw [hsplit, hdiff] at h4
    nlinarith
  have h6 : D1 * (p2 - 1) < 2 * S1 := Nat.lt_of_mul_lt_mul_right h5
  have hdm : D1 * (2 * S1 / D1) + (2 * S1) % D1 = 2 * S1 := Nat.div_add_mod (2 * S1) D1
  have hrm : (2 * S1) % D1 < D1 := Nat.mod_lt (2 * S1) hD1_pos
  by_contra hgt
  have hmul : D1 * (2 * S1 / D1 + 1) ≤ D1 * (p2 - 1) := Nat.mul_le_mul_left D1 (by omega)
  have hmul' : D1 * (2 * S1 / D1 + 1) = D1 * (2 * S1 / D1) + D1 := by ring
  omega

private lemma p3_eq_div_add_one {D S2 p3 a3 Δ : ℕ}
    (hD : 0 < D) (hp3 : 2 ≤ p3) (ha3 : 2 ≤ a3) (hΔ : Δ < S2)
    (heq : D * p3 ^ a3 + Δ = S2 * sigmaPE p3 (a3 - 1)) :
    p3 = S2 / D + 1 := by
  have h1 : S2 < D * p3 := by
    set k := a3 - 2
    have ha3_eq : a3 = k + 2 := by omega
    have ha3_sub : a3 - 1 = k + 1 := by omega
    rw [ha3_sub, ha3_eq] at heq
    have hsig_ge : 1 + p3 ^ (k + 1) ≤ sigmaPE p3 (k + 1) := by
      rw [sigmaPE]
      have := sigmaPE_pos p3 k
      omega
    have hmul : S2 * (1 + p3 ^ (k + 1)) ≤ S2 * sigmaPE p3 (k + 1) :=
      Nat.mul_le_mul_left S2 hsig_ge
    have hgt : S2 * p3 ^ (k + 1) < D * p3 ^ (k + 2) := by
      have : S2 * (1 + p3 ^ (k + 1)) = S2 + S2 * p3 ^ (k + 1) := by ring
      omega
    have hgt' : S2 * p3 ^ (k + 1) < (D * p3) * p3 ^ (k + 1) := by
      have : D * p3 ^ (k + 2) = (D * p3) * p3 ^ (k + 1) := by rw [pow_succ']; ring
      omega
    exact Nat.lt_of_mul_lt_mul_right hgt'
  have h2 : D * p3 < S2 + D := by
    have hlt_sig : sigmaPE p3 (a3 - 1) * (p3 - 1) < p3 ^ a3 := by
      have : (a3 - 1) + 1 = a3 := by omega
      simpa [this] using sigmaPE_mul_pred_lt (by omega : 1 < p3) (a3 - 1)
    have hS2_pos : 0 < S2 := by omega
    have hmul1 : D * p3 ^ a3 * (p3 - 1) ≤ S2 * sigmaPE p3 (a3 - 1) * (p3 - 1) := by
      rw [← heq]
      exact Nat.mul_le_mul_right _ (by omega)
    have hmul2 : S2 * sigmaPE p3 (a3 - 1) * (p3 - 1) < S2 * p3 ^ a3 := by
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hlt_sig hS2_pos
    have hmul3 : D * (p3 - 1) * p3 ^ a3 < S2 * p3 ^ a3 := by
      have hcomm : D * (p3 - 1) * p3 ^ a3 = D * p3 ^ a3 * (p3 - 1) := by ring
      rw [hcomm]
      exact lt_of_le_of_lt hmul1 hmul2
    have hlt_d : D * (p3 - 1) < S2 := Nat.lt_of_mul_lt_mul_right hmul3
    have : D * (p3 - 1) + D = D * p3 := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p3)]
    omega
  have hdm : D * (S2 / D) + S2 % D = S2 := Nat.div_add_mod S2 D
  have hrm : S2 % D < D := Nat.mod_lt S2 hD
  have hgt : S2 / D < p3 := by
    by_contra hle
    have hmul : D * p3 ≤ D * (S2 / D) := Nat.mul_le_mul_left D (by omega)
    omega
  have hle : p3 ≤ S2 / D + 1 := by
    by_contra hgt'
    have hmul : D * (S2 / D + 2) ≤ D * p3 := Nat.mul_le_mul_left D (by omega)
    have hmul' : D * (S2 / D + 2) = D * (S2 / D) + 2 * D := by ring
    omega
  omega

private def smallPrimes103 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

private def notDiv103 (p : ℕ) : Bool :=
  smallPrimes103.all (fun q => p % q != 0)

private lemma notDiv103_of_prime {p : ℕ} (hp : p.Prime) (hlo : 107 ≤ p) :
    notDiv103 p = true := by
  unfold notDiv103
  rw [List.all_eq_true]
  intro q hq
  have hq_bounds : 2 ≤ q ∧ q ≤ 103 := by
    have hall : smallPrimes103.all (fun x => decide (2 ≤ x ∧ x ≤ 103)) = true := by decide
    have h1 := List.all_eq_true.mp hall q hq
    simpa [decide_eq_true_eq] using h1
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2 <;> omega

private def candsStep2Chunk (pred : ℕ → Bool) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | cur, k + 1 =>
    if pred cur then cur :: candsStep2Chunk pred (cur + 2) k
    else candsStep2Chunk pred (cur + 2) k

private def candsStep2Blocks (pred : ℕ → Bool) (chunkSize : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | cur, b + 1 =>
    candsStep2Chunk pred cur chunkSize ++
      candsStep2Blocks pred chunkSize (cur + 2 * chunkSize) b

private def allUpTo (cap : ℕ) (f : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => if cap < x then true else if f x then allUpTo cap f xs else false

private lemma candsStep2Chunk_lt {pred : ℕ → Bool} {cur k x : ℕ}
    (hx : x ∈ candsStep2Chunk pred cur k) : x < cur + 2 * k := by
  induction k generalizing cur with
  | zero => simp [candsStep2Chunk] at hx
  | succ k ih =>
    unfold candsStep2Chunk at hx
    split_ifs at hx with hp
    · rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := ih hx'; omega
    · have := ih hx; omega

private lemma allUpTo_append_left {cap : ℕ} {f : ℕ → Bool} {l1 l2 : List ℕ}
    (h : allUpTo cap f (l1 ++ l2) = true) :
    allUpTo cap f l1 = true := by
  induction l1 with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append] at h
    unfold allUpTo at h ⊢
    by_cases hgt : cap < a
    · rw [if_pos hgt]
    · rw [if_neg hgt] at h ⊢
      by_cases hfa : f a = true
      · rw [if_pos hfa] at h ⊢; exact ih h
      · rw [if_neg hfa] at h; simp at h

private lemma allUpTo_append_right {cap : ℕ} {f : ℕ → Bool} {l1 l2 : List ℕ}
    (hle : ∀ x ∈ l1, x ≤ cap) (h : allUpTo cap f (l1 ++ l2) = true) :
    allUpTo cap f l2 = true := by
  induction l1 with
  | nil => exact h
  | cons a as ih =>
    simp only [List.cons_append] at h
    unfold allUpTo at h
    have ha : ¬ cap < a := Nat.not_lt.mpr (hle a List.mem_cons_self)
    rw [if_neg ha] at h
    by_cases hfa : f a = true
    · rw [if_pos hfa] at h
      exact ih (fun x hx => hle x (List.mem_cons_of_mem a hx)) h
    · rw [if_neg hfa] at h; simp at h

private lemma allUpTo_chunk_sound {cap : ℕ} {pred f : ℕ → Bool} {cur k p : ℕ}
    (hlo : cur ≤ p) (hhi : p < cur + 2 * k) (hmod : (p - cur) % 2 = 0)
    (hpred : pred p = true) (hcap : p ≤ cap)
    (hchk : allUpTo cap f (candsStep2Chunk pred cur k) = true) :
    f p = true := by
  induction k generalizing cur with
  | zero => omega
  | succ k ih =>
    unfold candsStep2Chunk at hchk
    by_cases hpc : pred cur = true
    · rw [if_pos hpc] at hchk
      unfold allUpTo at hchk
      have hnot_gt : ¬ cap < cur := by omega
      rw [if_neg hnot_gt] at hchk
      by_cases hf : f cur = true
      · rw [if_pos hf] at hchk
        by_cases heq : p = cur
        · subst heq; exact hf
        · exact ih (by omega) (by omega) (by omega) hchk
      · rw [if_neg hf] at hchk; simp at hchk
    · rw [if_neg hpc] at hchk
      have hne : p ≠ cur := by intro heq; subst heq; exact hpc hpred
      exact ih (by omega) (by omega) (by omega) hchk

private lemma allUpTo_blocks_sound {cap : ℕ} {pred f : ℕ → Bool} {chunkSize cur b p : ℕ}
    (hlo : cur ≤ p) (hhi : p < cur + 2 * (b * chunkSize)) (hmod : (p - cur) % 2 = 0)
    (hpred : pred p = true) (hcap : p ≤ cap)
    (hchk : allUpTo cap f (candsStep2Blocks pred chunkSize cur b) = true) :
    f p = true := by
  induction b generalizing cur with
  | zero => omega
  | succ b ih =>
    unfold candsStep2Blocks at hchk
    by_cases hlt : p < cur + 2 * chunkSize
    · exact allUpTo_chunk_sound hlo hlt hmod hpred hcap (allUpTo_append_left hchk)
    · have hle_chunk : ∀ x ∈ candsStep2Chunk pred cur chunkSize, x ≤ cap := by
        intro x hx
        have := candsStep2Chunk_lt hx
        omega
      have hrest := allUpTo_append_right hle_chunk hchk
      have hhi' : p < cur + 2 * chunkSize + 2 * (b * chunkSize) := by
        have : (b + 1) * chunkSize = chunkSize + b * chunkSize := by ring
        omega
      exact ih (by omega) hhi' (by omega) hrest

private def p2All24k : List ℕ := candsStep2Blocks notDiv103 64 109 185

private def checkDelta1 (A2 S2 D2 p2 delta : ℕ) : Bool :=
  if (S2 - delta) % D2 != 0 then true
  else
    let p3 := (S2 - delta) / D2
    !(p2 < p3 && A2 * p3 < LIMIT)

private def checkA3Loop (A2 S2 D2 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a3 => decide (LIMIT ≤ A2 * (p2 + 2) ^ a3)
  | fuel + 1, a3 =>
    if LIMIT ≤ A2 * (p2 + 2) ^ a3 then true
    else
      let okThis :=
        if a3 == 1 then
          if S2 ≤ D2 * (p2 + 2) then true
          else checkDelta1 A2 S2 D2 p2 2 && checkDelta1 A2 S2 D2 p2 22
        else
          if S2 ≤ D2 * (p2 + 1) then true
          else
            let p3 := S2 / D2 + 1
            let pa := p3 ^ a3
            let rhs := S2 * sigmaPE p3 (a3 - 1)
            !(p2 < p3 && A2 * pa < LIMIT && (D2 * pa + 2 == rhs || D2 * pa + 22 == rhs))
      if okThis then checkA3Loop A2 S2 D2 p2 fuel (a3 + 1) else false

private def checkA2Loop (A1 S1 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a2 => decide (LIMIT ≤ A1 * p2 ^ a2 * (p2 + 2))
  | fuel + 1, a2 =>
    let A2 := A1 * p2 ^ a2
    if LIMIT ≤ A2 * (p2 + 2) then true
    else
      let S2 := S1 * sigmaPE p2 a2
      let okThis :=
        if S2 % 3 == 0 || S2 % 5 == 0 || 2 * A2 ≤ S2 then true
        else
          let D2 := 2 * A2 - S2
          checkA3Loop A2 S2 D2 p2 9 1
      if okThis then checkA2Loop A1 S1 p2 fuel (a2 + 1) else false

private def checkA1Loop (M SM p1 : ℕ) : ℕ → ℕ → Bool
  | 0, a1 => decide (LIMIT ≤ M * p1 ^ a1 * (p1 + 2) * (p1 + 4))
  | fuel + 1, a1 =>
    let A1 := M * p1 ^ a1
    if LIMIT ≤ A1 * (p1 + 2) * (p1 + 4) then true
    else
      let S1 := SM * sigmaPE p1 a1
      let okThis :=
        if S1 % 3 == 0 || S1 % 5 == 0 || 2 * A1 ≤ S1 then true
        else
          let D1 := 2 * A1 - S1
          let p2Cap := 2 * S1 / D1 + 1
          decide (p2Cap ≤ 23788) &&
            allUpTo p2Cap (fun p2 =>
              if p2 ≤ p1 then true else checkA2Loop A1 S1 p2 9 1) p2All24k
      if okThis then checkA1Loop M SM p1 fuel (a1 + 1) else false

private def checkP1Chunk (M SM : ℕ) (start steps : ℕ) : Bool :=
  (candsStep2Chunk notDiv103 start steps).all (fun p1 => checkA1Loop M SM p1 9 1)

private lemma checkDelta1_sound
    {A2 S2 D2 p2 p3 delta : ℕ}
    (hD2 : 0 < D2) (hp23 : p2 + 2 ≤ p3)
    (hmain : D2 * p3 = S2 - delta) (hlt : A2 * p3 < LIMIT)
    (hchk : checkDelta1 A2 S2 D2 p2 delta = true) :
    False := by
  unfold checkDelta1 at hchk
  have hmod0 : (S2 - delta) % D2 = 0 := by rw [← hmain, mul_comm, Nat.mul_mod_left]
  have hnot_mod : ¬ ((S2 - delta) % D2 != 0) = true := by simp [hmod0]
  rw [if_neg hnot_mod] at hchk
  have hdiv : (S2 - delta) / D2 = p3 := by rw [← hmain, Nat.mul_div_right p3 hD2]
  rw [hdiv] at hchk
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
  rcases hchk with h1 | h2 <;> omega

private lemma checkA3_sound
    {A2 S2 p2 p3 a3 Δ fuel a3_lo : ℕ}
    (ha3_ge : a3_lo ≤ a3) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S2 < 2 * A2)
    (hΔ_2_22 : Δ = 2 ∨ Δ = 22) (hΔ_lt : Δ < S2)
    (hsig_eq : S2 * sigmaPE p3 a3 = 2 * (A2 * p3 ^ a3) + Δ)
    (hn_lt : A2 * p3 ^ a3 < LIMIT)
    (hchk : checkA3Loop A2 S2 (2 * A2 - S2) p2 fuel a3_lo = true) :
    False := by
  set D2 := 2 * A2 - S2
  have hD2 : 0 < D2 := by omega
  have hpow_ge : ∀ k, k ≤ a3 → A2 * (p2 + 2) ^ k ≤ A2 * p3 ^ a3 := fun k hk =>
    Nat.mul_le_mul_left A2
      (le_trans (Nat.pow_le_pow_left hp23 k) (Nat.pow_le_pow_right (by omega) hk))
  induction fuel generalizing a3_lo with
  | zero =>
    simp only [checkA3Loop, decide_eq_true_eq] at hchk
    have := hpow_ge a3_lo ha3_ge; omega
  | succ fuel ih =>
    unfold checkA3Loop at hchk
    dsimp only at hchk
    have hnot_big : ¬ LIMIT ≤ A2 * (p2 + 2) ^ a3_lo := by have := hpow_ge a3_lo ha3_ge; omega
    rw [if_neg hnot_big] at hchk
    set okThis :=
      if (a3_lo == 1) = true then
        if S2 ≤ D2 * (p2 + 2) then true
        else checkDelta1 A2 S2 D2 p2 2 && checkDelta1 A2 S2 D2 p2 22
      else
        if S2 ≤ D2 * (p2 + 1) then true
        else
          !(decide (p2 < S2 / D2 + 1) && decide (A2 * (S2 / D2 + 1) ^ a3_lo < LIMIT) &&
            (D2 * (S2 / D2 + 1) ^ a3_lo + 2 == S2 * sigmaPE (S2 / D2 + 1) (a3_lo - 1) ||
              D2 * (S2 / D2 + 1) ^ a3_lo + 22 == S2 * sigmaPE (S2 / D2 + 1) (a3_lo - 1)))
    have ⟨hok, hnext⟩ : okThis = true ∧ checkA3Loop A2 S2 D2 p2 fuel (a3_lo + 1) = true := by
      by_cases h1 : okThis = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : a3 = a3_lo
    · subst heq
      dsimp only [okThis] at hok
      by_cases ha3_1 : a3 = 1
      · subst ha3_1
        simp only [beq_self_eq_true, ↓reduceIte] at hok
        have hmain : D2 * p3 = S2 - Δ := by
          have h1 : S2 * (p3 + 1) = 2 * (A2 * p3) + Δ := by
            simpa [sigmaPE_one, pow_one, mul_assoc] using hsig_eq
          have h2 : (D2 + S2) * p3 = 2 * A2 * p3 := by rw [show D2 + S2 = 2 * A2 by omega]
          have h3 : D2 * p3 + Δ = S2 := by nlinarith
          omega
        have hnot_small : ¬ S2 ≤ D2 * (p2 + 2) := by
          have h1 : D2 * (p2 + 2) ≤ D2 * p3 := Nat.mul_le_mul_left D2 hp23
          have hΔ_pos : 0 < Δ := by rcases hΔ_2_22 with h | h <;> omega
          omega
        rw [if_neg hnot_small] at hok
        simp only [Bool.and_eq_true] at hok
        have hlt1 : A2 * p3 < LIMIT := by simpa [pow_one] using hn_lt
        rcases hΔ_2_22 with rfl | rfl
        · exact checkDelta1_sound hD2 hp23 hmain hlt1 hok.1
        · exact checkDelta1_sound hD2 hp23 hmain hlt1 hok.2
      · have ha3_2 : 2 ≤ a3 := by omega
        have hne1 : (a3 == 1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
        simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hok
        have hnot_small : ¬ S2 ≤ D2 * (p2 + 1) := by
          have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := p2 + 2) (by omega) hp23 a3
          have hS2_pos : 0 < S2 := by omega
          have h1 : 2 * (A2 * p3 ^ a3) * (p2 + 1) < S2 * sigmaPE p3 a3 * (p2 + 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          have h2 : S2 * sigmaPE p3 a3 * (p2 + 1) < S2 * ((p2 + 2) * p3 ^ a3) := by
            rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hr3 hS2_pos
          have h3 : 2 * A2 * (p2 + 1) * p3 ^ a3 < S2 * (p2 + 2) * p3 ^ a3 := by
            have ha : 2 * (A2 * p3 ^ a3) * (p2 + 1) = 2 * A2 * (p2 + 1) * p3 ^ a3 := by ring
            have hb : S2 * ((p2 + 2) * p3 ^ a3) = S2 * (p2 + 2) * p3 ^ a3 := by ring
            omega
          have h4 : 2 * A2 * (p2 + 1) < S2 * (p2 + 2) := Nat.lt_of_mul_lt_mul_right h3
          have h5 : (D2 + S2) * (p2 + 1) = 2 * A2 * (p2 + 1) := by rw [show D2 + S2 = 2 * A2 by omega]
          nlinarith
        rw [if_neg hnot_small] at hok
        have hmain : D2 * p3 ^ a3 + Δ = S2 * sigmaPE p3 (a3 - 1) := by
          have hsig_split : sigmaPE p3 a3 = sigmaPE p3 (a3 - 1) + p3 ^ a3 := by
            have : a3 = (a3 - 1) + 1 := by omega
            conv_lhs => rw [this, sigmaPE]
            rw [← this]
          rw [hsig_split] at hsig_eq
          have h2 : (D2 + S2) * p3 ^ a3 = 2 * A2 * p3 ^ a3 := by rw [show D2 + S2 = 2 * A2 by omega]
          nlinarith
        have hp3_eq : p3 = S2 / D2 + 1 := p3_eq_div_add_one hD2 (by omega) ha3_2 hΔ_lt hmain
        rw [← hp3_eq] at hok
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
          decide_eq_false_iff_not, beq_eq_false_iff_ne] at hok
        rcases hok with (h1 | h2) | ⟨h3, h4⟩
        · omega
        · omega
        · rcases hΔ_2_22 with rfl | rfl
          · exact h3 hmain
          · exact h4 hmain
    · exact ih (by omega) hnext

private lemma checkA2_sound
    {A1 S1 p2 p3 a2 a3 Δ fuel a2_lo : ℕ}
    (ha2_ge : a2_lo ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2))
    (hnd3_2 : ¬ 3 ∣ S1 * sigmaPE p2 a2) (hnd5_2 : ¬ 5 ∣ S1 * sigmaPE p2 a2)
    (hΔ_2_22 : Δ = 2 ∨ Δ = 22) (hΔ_lt : Δ < S1 * sigmaPE p2 a2)
    (hsig_eq : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (A1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : A1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkA2Loop A1 S1 p2 fuel a2_lo = true) :
    False := by
  have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow (by omega) ha3_pos)
  have hpow_ge : ∀ k, k ≤ a2 → A1 * p2 ^ k * (p2 + 2) ≤ A1 * p2 ^ a2 * p3 ^ a3 := fun k hk =>
    Nat.mul_le_mul (Nat.mul_le_mul_left A1 (Nat.pow_le_pow_right (by omega) hk)) hp3_ge
  induction fuel generalizing a2_lo with
  | zero =>
    simp only [checkA2Loop, decide_eq_true_eq] at hchk
    have := hpow_ge a2_lo ha2_ge; omega
  | succ fuel ih =>
    unfold checkA2Loop at hchk
    dsimp only at hchk
    have hnot_big : ¬ LIMIT ≤ A1 * p2 ^ a2_lo * (p2 + 2) := by have := hpow_ge a2_lo ha2_ge; omega
    rw [if_neg hnot_big] at hchk
    set okThis :=
      if (S1 * sigmaPE p2 a2_lo % 3 == 0 || S1 * sigmaPE p2 a2_lo % 5 == 0 ||
          decide (2 * (A1 * p2 ^ a2_lo) ≤ S1 * sigmaPE p2 a2_lo)) = true then true
      else checkA3Loop (A1 * p2 ^ a2_lo) (S1 * sigmaPE p2 a2_lo)
        (2 * (A1 * p2 ^ a2_lo) - S1 * sigmaPE p2 a2_lo) p2 9 1
    have ⟨hok, hnext⟩ : okThis = true ∧ checkA2Loop A1 S1 p2 fuel (a2_lo + 1) = true := by
      by_cases h1 : okThis = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : a2 = a2_lo
    · subst heq
      dsimp only [okThis] at hok
      have hnot3 : (S1 * sigmaPE p2 a2) % 3 ≠ 0 := fun h => hnd3_2 (Nat.dvd_of_mod_eq_zero h)
      have hnot5 : (S1 * sigmaPE p2 a2) % 5 ≠ 0 := fun h => hnd5_2 (Nat.dvd_of_mod_eq_zero h)
      have hcond : ¬ ((S1 * sigmaPE p2 a2 % 3 == 0 || S1 * sigmaPE p2 a2 % 5 == 0 ||
          decide (2 * (A1 * p2 ^ a2) ≤ S1 * sigmaPE p2 a2)) = true) := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
      rw [if_neg hcond] at hok
      exact checkA3_sound ha3_pos ha3_pos hp2_lo hp23 hdef2 hΔ_2_22 hΔ_lt hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private lemma checkA1_sound
    {M SM p1 p2 p3 a1 a2 a3 Δ fuel a1_lo : ℕ}
    (ha1_ge : a1_lo ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_lo : 107 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hdef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnd3_1 : ¬ 3 ∣ SM * sigmaPE p1 a1) (hnd5_1 : ¬ 5 ∣ SM * sigmaPE p1 a1)
    (hnd3_2 : ¬ 3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hnd5_2 : ¬ 5 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hΔ_2_22 : Δ = 2 ∨ Δ = 22) (hΔ_lt : Δ < SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkA1Loop M SM p1 fuel a1_lo = true) :
    False := by
  have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow (by omega) ha2_pos)
  have hp3_ge : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3_pos)
  have hpow_ge : ∀ k, k ≤ a1 → M * p1 ^ k * (p1 + 2) * (p1 + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := fun k hk =>
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega) hk)) hp2_ge) hp3_ge
  induction fuel generalizing a1_lo with
  | zero =>
    simp only [checkA1Loop, decide_eq_true_eq] at hchk
    have := hpow_ge a1_lo ha1_ge; omega
  | succ fuel ih =>
    unfold checkA1Loop at hchk
    dsimp only at hchk
    have hnot_big : ¬ LIMIT ≤ M * p1 ^ a1_lo * (p1 + 2) * (p1 + 4) := by have := hpow_ge a1_lo ha1_ge; omega
    rw [if_neg hnot_big] at hchk
    set okThis :=
      if (SM * sigmaPE p1 a1_lo % 3 == 0 || SM * sigmaPE p1 a1_lo % 5 == 0 ||
          decide (2 * (M * p1 ^ a1_lo) ≤ SM * sigmaPE p1 a1_lo)) = true then true
      else
        decide (2 * (SM * sigmaPE p1 a1_lo) / (2 * (M * p1 ^ a1_lo) - SM * sigmaPE p1 a1_lo) + 1 ≤ 23788) &&
          allUpTo (2 * (SM * sigmaPE p1 a1_lo) / (2 * (M * p1 ^ a1_lo) - SM * sigmaPE p1 a1_lo) + 1)
            (fun p2 => if p2 ≤ p1 then true else checkA2Loop (M * p1 ^ a1_lo) (SM * sigmaPE p1 a1_lo) p2 9 1)
            p2All24k
    have ⟨hok, hnext⟩ : okThis = true ∧ checkA1Loop M SM p1 fuel (a1_lo + 1) = true := by
      by_cases h1 : okThis = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : a1 = a1_lo
    · subst heq
      dsimp only [okThis] at hok
      have hnot3 : (SM * sigmaPE p1 a1) % 3 ≠ 0 := fun h => hnd3_1 (Nat.dvd_of_mod_eq_zero h)
      have hnot5 : (SM * sigmaPE p1 a1) % 5 ≠ 0 := fun h => hnd5_1 (Nat.dvd_of_mod_eq_zero h)
      have hcond : ¬ ((SM * sigmaPE p1 a1 % 3 == 0 || SM * sigmaPE p1 a1 % 5 == 0 ||
          decide (2 * (M * p1 ^ a1) ≤ SM * sigmaPE p1 a1)) = true) := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
      rw [if_neg hcond] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨hcap_le, hall_p2⟩
      have hΔ_pos : 0 < Δ := by rcases hΔ_2_22 with h | h <;> omega
      have hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
          SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
      have hp2_le_cap : p2 ≤ 2 * (SM * sigmaPE p1 a1) / (2 * (M * p1 ^ a1) - SM * sigmaPE p1 a1) + 1 :=
        p2_le_of_abundant (by omega) hp23 hdef1 hab
      have hnds2 : notDiv103 p2 = true := notDiv103_of_prime hp2 (by omega)
      have hmod2 : (p2 - 109) % 2 = 0 := by rcases hodd2 with ⟨k, hk⟩; omega
      have hchk_p2 := allUpTo_blocks_sound (by omega) (by omega) hmod2 hnds2 hp2_le_cap hall_p2
      have hnot_le : ¬ p2 ≤ p1 := by omega
      rw [if_neg hnot_le] at hchk_p2
      exact checkA2_sound ha2_pos ha3_pos (by omega) hp23 hdef2 hnd3_2 hnd5_2
        hΔ_2_22 hΔ_lt hsig_eq hn_lt hchk_p2
    · exact ih (by omega) hnext

private lemma mem_candsStep2Chunk {pred : ℕ → Bool} {cur k p : ℕ}
    (hlo : cur ≤ p) (hhi : p < cur + 2 * k) (hmod : (p - cur) % 2 = 0)
    (hpred : pred p = true) :
    p ∈ candsStep2Chunk pred cur k := by
  induction k generalizing cur with
  | zero => omega
  | succ k ih =>
    unfold candsStep2Chunk
    by_cases hpc : pred cur = true
    · rw [if_pos hpc]
      by_cases heq : p = cur
      · subst heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem cur (ih (by omega) (by omega) (by omega))
    · rw [if_neg hpc]
      have hne : p ≠ cur := by intro heq; subst heq; exact hpc hpred
      exact ih (by omega) (by omega) (by omega)

private lemma checkP1Chunk_sound
    {M SM start steps p1 p2 p3 a1 a2 a3 Δ : ℕ}
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_ge : start ≤ p1) (hp1_lt : p1 < start + 2 * steps) (hp1_mod : (p1 - start) % 2 = 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_lo : 107 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hdef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnd3_1 : ¬ 3 ∣ SM * sigmaPE p1 a1) (hnd5_1 : ¬ 5 ∣ SM * sigmaPE p1 a1)
    (hnd3_2 : ¬ 3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hnd5_2 : ¬ 5 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hΔ_2_22 : Δ = 2 ∨ Δ = 22) (hΔ_lt : Δ < SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkP1Chunk M SM start steps = true) :
    False := by
  have hp1_mem : p1 ∈ candsStep2Chunk notDiv103 start steps :=
    mem_candsStep2Chunk hp1_ge hp1_lt hp1_mod (notDiv103_of_prime hp1 hp1_lo)
  have h1 := List.all_eq_true.mp hchk p1 hp1_mem
  exact checkA1_sound ha1_pos ha2_pos ha3_pos hp2 hodd2 hp1_lo hp12 hp23
    hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt h1

private def M_2_1 : ℕ := 2804175
private def SM_2_1 : ℕ := 5574296
private def M_2_4 : ℕ := 3064197735225
private def SM_2_4 : ℕ := 6091757951279
private def M_6_1 : ℕ := 41055926175
private def SM_6_1 : ℕ := 81674626904
private def M_8_1 : ℕ := 4967767067175
private def SM_8_1 : ℕ := 9882630358328
private def M_10_1 : ℕ := 601099815128175
private def SM_10_1 : ℕ := 1195798273860632

private lemma shard_2_1_a : checkP1Chunk M_2_1 SM_2_1 107 30 = true := by decide +kernel
private lemma shard_2_1_b : checkP1Chunk M_2_1 SM_2_1 167 4 = true := by decide +kernel
private lemma shard_2_1_c : checkP1Chunk M_2_1 SM_2_1 175 5 = true := by decide +kernel
private lemma shard_2_1_d : checkP1Chunk M_2_1 SM_2_1 185 16 = true := by decide +kernel
private lemma shard_2_1_e : checkP1Chunk M_2_1 SM_2_1 217 177 = true := by decide +kernel

private lemma shard_6_1_a : checkP1Chunk M_6_1 SM_6_1 107 45 = true := by decide +kernel
private lemma shard_6_1_b : checkP1Chunk M_6_1 SM_6_1 197 25 = true := by decide +kernel
private lemma shard_6_1_c : checkP1Chunk M_6_1 SM_6_1 247 162 = true := by decide +kernel

private lemma shard_8_1 : checkP1Chunk M_8_1 SM_8_1 107 232 = true := by decide +kernel
private lemma shard_2_4 : checkP1Chunk M_2_4 SM_2_4 107 232 = true := by decide +kernel
private lemma shard_10_1 : checkP1Chunk M_10_1 SM_10_1 107 232 = true := by decide +kernel

private lemma partB_dispatch
    {M SM p1 p2 p3 a1 a2 a3 Δ : ℕ}
    (hSM_gt : 22 < SM)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2)
    (hp1_lo : 107 ≤ p1) (hp1_hi : p1 ≤ 570) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hdef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnd3 : ¬ 3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd5 : ¬ 5 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hΔ_2_22 : Δ = 2 ∨ Δ = 22)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hcase : (M = M_2_1 ∧ SM = SM_2_1) ∨ (M = M_2_4 ∧ SM = SM_2_4) ∨
      (M = M_6_1 ∧ SM = SM_6_1) ∨ (M = M_8_1 ∧ SM = SM_8_1) ∨ (M = M_10_1 ∧ SM = SM_10_1)) :
    False := by
  have hnd3_1 : ¬ 3 ∣ SM * sigmaPE p1 a1 := fun h =>
    hnd3 (dvd_trans h ⟨sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩)
  have hnd5_1 : ¬ 5 ∣ SM * sigmaPE p1 a1 := fun h =>
    hnd5 (dvd_trans h ⟨sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩)
  have hnd3_2 : ¬ 3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hnd3 (dvd_trans h ⟨sigmaPE p3 a3, by ring⟩)
  have hnd5_2 : ¬ 5 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hnd5 (dvd_trans h ⟨sigmaPE p3 a3, by ring⟩)
  have hΔ_lt : Δ < SM * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    have h1 : 1 ≤ sigmaPE p1 a1 := sigmaPE_pos p1 a1
    have h2 : 1 ≤ sigmaPE p2 a2 := sigmaPE_pos p2 a2
    have h3 : SM ≤ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := by
      calc SM = SM * 1 * 1 := by ring
        _ ≤ SM * sigmaPE p1 a1 * sigmaPE p2 a2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left SM h1) h2
    rcases hΔ_2_22 with h | h <;> omega
  have hodd1_mod : p1 % 2 = 1 := by rcases hodd1 with ⟨k, hk⟩; omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases h1 : p1 < 167
    · exact checkP1Chunk_sound ha1 ha2 ha3 (by omega) (by omega) (by omega) hp1 hp2 hodd2
        hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_2_1_a
    · by_cases h2 : p1 < 175
      · exact checkP1Chunk_sound ha1 ha2 ha3 (by omega) (by omega) (by omega) hp1 hp2 hodd2
          hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_2_1_b
      · by_cases h3 : p1 < 185
        · exact checkP1Chunk_sound ha1 ha2 ha3 (by omega) (by omega) (by omega) hp1 hp2 hodd2
            hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_2_1_c
        · by_cases h4 : p1 < 217
          · exact checkP1Chunk_sound ha1 ha2 ha3 (by omega) (by omega) (by omega) hp1 hp2 hodd2
              hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_2_1_d
          · exact checkP1Chunk_sound ha1 ha2 ha3 (by omega) (by omega) (by omega) hp1 hp2 hodd2
              hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_2_1_e
  · exact checkP1Chunk_sound ha1 ha2 ha3 (by omega) (by omega) (by omega) hp1 hp2 hodd2
      hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_2_4
  · by_cases h1 : p1 < 197
    · exact checkP1Chunk_sound ha1 ha2 ha3 (by omega) (by omega) (by omega) hp1 hp2 hodd2
        hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_6_1_a
    · by_cases h2 : p1 < 247
      · exact checkP1Chunk_sound ha1 ha2 ha3 (by omega) (by omega) (by omega) hp1 hp2 hodd2
          hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_6_1_b
      · exact checkP1Chunk_sound ha1 ha2 ha3 (by omega) (by omega) (by omega) hp1 hp2 hodd2
          hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_6_1_c
  · exact checkP1Chunk_sound ha1 ha2 ha3 (by omega) (by omega) (by omega) hp1 hp2 hodd2
      hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_8_1
  · exact checkP1Chunk_sound ha1 ha2 ha3 (by omega) (by omega) (by omega) hp1 hp2 hodd2
      hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_22 hΔ_lt hsig_eq hn_lt shard_10_1

/- ### Part 6: Final assembly -/

private lemma coprime_of_prime_gt {p m : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    Nat.Coprime m p :=
  (hp.coprime_iff_not_dvd.mpr hnd).symm

private lemma main_contra
    {e5 e11 e103 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he5 : 2 ≤ e5) (he11 : 1 ≤ e11) (he103 : 1 ≤ e103) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_105 : 105 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 9 * 5 ^ e5 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  have hp1_lo : 107 ≤ p1 := p1_ge_107 hp1 hodd1 hp1_105
  have h5p : Nat.Prime 5 := by norm_num
  have h11p : Nat.Prime 11 := by norm_num
  have h103p : Nat.Prime 103 := by norm_num
  have hcop5 : Nat.Coprime 9 (5 ^ e5) := (coprime_of_prime_gt h5p (by norm_num)).pow_right e5
  have hnd11 : ¬ 11 ∣ 9 * 5 ^ e5 := by
    intro hd
    rcases h11p.dvd_mul.mp hd with h1 | h2
    · have := Nat.le_of_dvd (by norm_num) h1; omega
    · have := h11p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop11 : Nat.Coprime (9 * 5 ^ e5) (11 ^ e11) := (coprime_of_prime_gt h11p hnd11).pow_right e11
  have hnd103 : ¬ 103 ∣ 9 * 5 ^ e5 * 11 ^ e11 := by
    intro hd
    rcases h103p.dvd_mul.mp hd with h1 | h11
    · rcases h103p.dvd_mul.mp h1 with h9 | h5
      · have := Nat.le_of_dvd (by norm_num) h9; omega
      · have := h103p.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h103p.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop103 : Nat.Coprime (9 * 5 ^ e5 * 11 ^ e11) (103 ^ e103) :=
    (coprime_of_prime_gt h103p hnd103).pow_right e103
  have hcop1 : Nat.Coprime (9 * 5 ^ e5 * 11 ^ e11 * 103 ^ e103) (p1 ^ a1) :=
    (coprime_of_prime_gt hp1 (not_dvd_prefix_9 hp1 hp1_lo)).pow_right a1
  have hnd_p2 : ¬ p2 ∣ 9 * 5 ^ e5 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | h2
    · exact not_dvd_prefix_9 hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop2 : Nat.Coprime (9 * 5 ^ e5 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1) (p2 ^ a2) :=
    (coprime_of_prime_gt hp2 hnd_p2).pow_right a2
  have hnd_p3 : ¬ p3 ∣ 9 * 5 ^ e5 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · exact not_dvd_prefix_9 hp3 (by omega) h1'
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop3 : Nat.Coprime (9 * 5 ^ e5 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (coprime_of_prime_gt hp3 hnd_p3).pow_right a3
  have hsig9 : ∑ d ∈ (9 : ℕ).divisors, d = 13 := by decide
  set A0 := 9 * 5 ^ e5 * 11 ^ e11 * 103 ^ e103
  set A1 := A0 * p1 ^ a1
  set A2 := A1 * p2 ^ a2
  have hsigA0 : ∑ d ∈ A0.divisors, d = 13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 103 e103 := by
    dsimp only [A0]
    rw [sum_divisors_mul_coprime hcop103, sum_divisors_mul_coprime hcop11,
      sum_divisors_mul_coprime hcop5, hsig9,
      sum_divisors_prime_pow_eq_sigmaPE h5p e5,
      sum_divisors_prime_pow_eq_sigmaPE h11p e11,
      sum_divisors_prime_pow_eq_sigmaPE h103p e103]
  have hsigA1 : ∑ d ∈ A1.divisors, d =
      13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 := by
    dsimp only [A1]
    rw [sum_divisors_mul_coprime hcop1, hsigA0, sum_divisors_prime_pow_eq_sigmaPE hp1 a1]
  have hsigA2 : ∑ d ∈ A2.divisors, d =
      13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [A2]
    rw [sum_divisors_mul_coprime hcop2, hsigA1, sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsig_eq : ∑ d ∈ n.divisors, d =
      13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hn_eq, sum_divisors_mul_coprime hcop3, hsigA2, sum_divisors_prime_pow_eq_sigmaPE hp3 a3]
  have hA0_pos : 0 < A0 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))
  have hA1_pos : 0 < A1 := Nat.mul_pos hA0_pos (Nat.pow_pos hp1.pos)
  have hA2_pos : 0 < A2 := Nat.mul_pos hA1_pos (Nat.pow_pos hp2.pos)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hA2_pos (Nat.pow_pos hp3.pos)
  have hp1_gt1 : 1 < p1 ^ a1 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha1)
  have hp2_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha2)
  have hp3_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
  have hdef0 : 13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 103 e103 < 2 * A0 := by
    have hA0_prop : A0 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; dsimp only [A2, A1, A0]; ring⟩, ?_⟩
      have hgt : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        have h12 : 1 < p1 ^ a1 * p2 ^ a2 := lt_trans hp1_gt1 (lt_mul_of_one_lt_right (by omega) hp2_gt1)
        exact lt_trans h12 (lt_mul_of_one_lt_right (by omega) hp3_gt1)
      have hmul_eq : n = A0 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; dsimp only [A2, A1, A0]; ring
      rw [hmul_eq]; exact lt_mul_of_one_lt_right hA0_pos hgt
    have h1 : ∑ d ∈ A0.properDivisors, d < A0 := hdef A0 hA0_prop
    have h2 : ∑ d ∈ A0.properDivisors, d + A0 = ∑ d ∈ A0.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A0)).symm
    rw [hsigA0] at h2; omega
  have hdef1 : 13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 < 2 * A1 := by
    have hA1_prop : A1 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; dsimp only [A2, A1]; ring⟩, ?_⟩
      have hgt : 1 < p2 ^ a2 * p3 ^ a3 := lt_trans hp2_gt1 (lt_mul_of_one_lt_right (by omega) hp3_gt1)
      have hmul_eq : n = A1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; dsimp only [A2, A1]; ring
      rw [hmul_eq]; exact lt_mul_of_one_lt_right hA1_pos hgt
    have h1 : ∑ d ∈ A1.properDivisors, d < A1 := hdef A1 hA1_prop
    have h2 : ∑ d ∈ A1.properDivisors, d + A1 = ∑ d ∈ A1.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A1)).symm
    rw [hsigA1] at h2; omega
  have hdef2 : 13 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * A2 := by
    have hA2_prop : A2 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p3 ^ a3, hn_eq⟩, ?_⟩
      rw [hn_eq]; exact lt_mul_of_one_lt_right hA2_pos hp3_gt1
    have h1 : ∑ d ∈ A2.properDivisors, d < A2 := hdef A2 hA2_prop
    have h2 : ∑ d ∈ A2.properDivisors, d + A2 = ∑ d ∈ A2.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A2)).symm
    rw [hsigA2] at h2; omega
  by_cases he11_one : e11 = 1
  · subst he11_one
    have hs11 : sigmaPE 11 1 = 12 := by decide
    have hn1 : n = 99 * 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
      rw [hn_eq]; dsimp only [A2, A1, A0]; ring
    have hsig1 : ∑ d ∈ n.divisors, d =
        156 * sigmaPE 5 e5 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [hsig_eq, hs11]; ring
    have hnd1 : ¬ p3 ∣ 99 * 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 := by
      have : 99 * 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 = A2 := by dsimp only [A2, A1, A0]; ring
      rw [this]; exact hnd_p3
    have hdefA1 : 156 * sigmaPE 5 e5 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 <
        2 * (99 * 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2) := by
      rw [hs11] at hdef2; dsimp only [A2, A1, A0] at hdef2
      have ha : 156 * sigmaPE 5 e5 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 =
          13 * sigmaPE 5 e5 * 12 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 := by ring
      have hb : 2 * (99 * 5 ^ e5 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2) =
          2 * (9 * 5 ^ e5 * 11 ^ 1 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2) := by ring
      omega
    exact regime1_contra he5 he103 ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
      hp1_lo hp12 hp23 hn1 hsig1 hn_lt hw hnd1 hdefA1
  · have he11_ge2 : 2 ≤ e11 := by omega
    have he5_eq2 : e5 = 2 := by
      by_contra hne2
      exact not_both_e5_ge3_e11_ge2 (by omega) he11_ge2 he103 hdef0
    subst he5_eq2
    have hs5 : sigmaPE 5 2 = 31 := by decide
    have hn2 : n = 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
      rw [hn_eq]; dsimp only [A2, A1, A0]; ring
    have hsig2 : ∑ d ∈ n.divisors, d =
        403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [hsig_eq, hs5]
    have hnd2 : ¬ p3 ∣ 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 := by
      have : 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 = A2 := by dsimp only [A2, A1, A0]; ring
      rw [this]; exact hnd_p3
    have hdef1' : 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 <
        2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1) := by
      rw [hs5] at hdef1; dsimp only [A1, A0] at hdef1
      have ha : 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 =
          13 * 31 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 := by ring
      have hb : 2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1) =
          2 * (9 * 5 ^ 2 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1) := by ring
      omega
    have hdef2' : 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 <
        2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2) := by
      rw [hs5] at hdef2; dsimp only [A2, A1, A0] at hdef2
      have ha : 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 =
          13 * 31 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 := by ring
      have hb : 2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2) =
          2 * (9 * 5 ^ 2 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2) := by ring
      omega
    have hab : 2 * n < ∑ d ∈ n.divisors, d := by
      have h1 : n < ∑ d ∈ n.properDivisors, d := hw.1
      have h2 : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
        (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
      omega
    have hp1_hi : p1 ≤ 570 := regime2_p1_le_570 hp12 hp23 hn2 hsig2 hab
    have hDelta_lt := regime2_delta_lt_23 he11_ge2 he103 ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2
      hp1_lo hp1_hi hp12 hp23 hn2 hsig2 hn_lt hn_pos hab hw.2 hnd2 hdef2'
    rcases regime2_delta_and_exps he11_ge2 he103 ha1 ha2 ha3 hodd1 hodd2 hodd3 hp1_lo hp12 hp23
      hn2 hsig2 hn_lt hn_pos hab hw.2 hDelta_lt with ⟨hDelta_2_22, hnd3, hnd5, he_cases⟩
    set Δ := (∑ d ∈ n.divisors, d) - 2 * n
    have hsig_eq_2n : ∑ d ∈ n.divisors, d = 2 * n + Δ := by omega
    rcases he_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hM : 225 * 11 ^ 2 * 103 ^ 1 = M_2_1 := by decide
      have hSM : 403 * sigmaPE 11 2 * sigmaPE 103 1 = SM_2_1 := by decide
      rw [hM] at hn2 hdef1' hdef2'; rw [hSM] at hsig2 hdef1' hdef2'
      rw [hsig2] at hnd3 hnd5 hsig_eq_2n; rw [hn2] at hn_lt hsig_eq_2n
      exact partB_dispatch (by norm_num [SM_2_1]) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hp1_lo hp1_hi hp12 hp23
        hdef1' hdef2' hnd3 hnd5 hDelta_2_22 hsig_eq_2n hn_lt (Or.inl ⟨rfl, rfl⟩)
    · have hM : 225 * 11 ^ 2 * 103 ^ 4 = M_2_4 := by decide
      have hSM : 403 * sigmaPE 11 2 * sigmaPE 103 4 = SM_2_4 := by decide
      rw [hM] at hn2 hdef1' hdef2'; rw [hSM] at hsig2 hdef1' hdef2'
      rw [hsig2] at hnd3 hnd5 hsig_eq_2n; rw [hn2] at hn_lt hsig_eq_2n
      exact partB_dispatch (by norm_num [SM_2_4]) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hp1_lo hp1_hi hp12 hp23
        hdef1' hdef2' hnd3 hnd5 hDelta_2_22 hsig_eq_2n hn_lt (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · have hM : 225 * 11 ^ 6 * 103 ^ 1 = M_6_1 := by decide
      have hSM : 403 * sigmaPE 11 6 * sigmaPE 103 1 = SM_6_1 := by decide
      rw [hM] at hn2 hdef1' hdef2'; rw [hSM] at hsig2 hdef1' hdef2'
      rw [hsig2] at hnd3 hnd5 hsig_eq_2n; rw [hn2] at hn_lt hsig_eq_2n
      exact partB_dispatch (by norm_num [SM_6_1]) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hp1_lo hp1_hi hp12 hp23
        hdef1' hdef2' hnd3 hnd5 hDelta_2_22 hsig_eq_2n hn_lt (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · have hM : 225 * 11 ^ 8 * 103 ^ 1 = M_8_1 := by decide
      have hSM : 403 * sigmaPE 11 8 * sigmaPE 103 1 = SM_8_1 := by decide
      rw [hM] at hn2 hdef1' hdef2'; rw [hSM] at hsig2 hdef1' hdef2'
      rw [hsig2] at hnd3 hnd5 hsig_eq_2n; rw [hn2] at hn_lt hsig_eq_2n
      exact partB_dispatch (by norm_num [SM_8_1]) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hp1_lo hp1_hi hp12 hp23
        hdef1' hdef2' hnd3 hnd5 hDelta_2_22 hsig_eq_2n hn_lt (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · have hM : 225 * 11 ^ 10 * 103 ^ 1 = M_10_1 := by decide
      have hSM : 403 * sigmaPE 11 10 * sigmaPE 103 1 = SM_10_1 := by decide
      rw [hM] at hn2 hdef1' hdef2'; rw [hSM] at hsig2 hdef1' hdef2'
      rw [hsig2] at hnd3 hnd5 hsig_eq_2n; rw [hn2] at hn_lt hsig_eq_2n
      exact partB_dispatch (by norm_num [SM_10_1]) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hp1_lo hp1_hi hp12 hp23
        hdef1' hdef2' hnd3 hnd5 hDelta_2_22 hsig_eq_2n hn_lt (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

end Erdos470Cutoff105H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H2_R1.H3 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p11, e11⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p103, e103⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  cases hxs with | cons hx3 h1 =>
  cases h1 with | cons hx5 h2 =>
  cases h2 with | cons hx11 h3 =>
  cases h3 with | cons hx103 _ =>
  rcases hx3 with ⟨_, rfl, _, h3e⟩; have h3e' : e3 = 2 := (h3e rfl).symm; subst h3e'
  rcases hx5 with ⟨_, rfl, h5e, _⟩
  rcases hx11 with ⟨_, rfl, h11e, _⟩
  rcases hx103 with ⟨_, rfl, h103e, _⟩
  dsimp only at h5e h11e h103e
  rcases ys with _ | ⟨⟨y1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y3, a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3, hodd3, ha3, _⟩
  have hn_eq : n = 9 * 5 ^ e5 * 11 ^ e11 * 103 ^ e103 * y1 ^ a1 * y2 ^ a2 * y3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  exact Erdos470Cutoff105H3.main_contra h5e h11e h103e ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
    hp1_lo hp12 hp23 hn_eq hn_lt hw hdef
