import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-!
# Cutoff-1455 Implication for `[(3,2,true),(5,2,true),(11,2,true),(67,1,false)]` + 3 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1`:
`(closes [(3,2,true),(5,2,true),(11,2,true),(67,1,false)] 1785 3 (10^21)) →`
` closes [(3,2,true),(5,2,true),(11,2,true),(67,1,false)] 1455 3 (10^21)`.

## Proof structure
1. **Antecedent split and direct size bounds:**
   - If `1785 ≤ p1`, the antecedent closes immediately. Otherwise `1455 ≤ p1 ≤ 1783`; excluding composites
     `1455 = 3 * 485` and `1457 = 31 * 47` gives `1459 ≤ p1 ≤ 1783`, `1461 ≤ p2`, `1463 ≤ p3`.
   - From `n < 10^21` alone, `p2 ≤ 613040` and `p3 ≤ 257188653` (no `p3`-bound certificate needed).
2. **Base-27225 `GoodCov` lifting to `Δ = σ(n) - 2 * n ∈ {2, 22}`:**
   - `base27225_goodCov` covers `[0, 26351]` in `(27225).divisors` (`27225 = 3^2 * 5^2 * 11^2`) outside the three gaps
     `{2, 7, 22}` via 8-element `seed8List` (`[1,3,5,9,11,15,25,33]`, `U = 79`) plus 18-element `extra18List`.
   - Four direct `goodCov_mul_prime_pow` lifts (`24 * p + 21 ≤ U`) across `67^e67`, `p1^a1`, `p2^a2`, `p3^a3` yield
     `GoodCov n.divisors U4` with `27225 * U4 = 26351 * n`.
   - Deficiency of `n / p3^a3` and `1463 ≤ p3` give `σ(n) * 1462 < 2 * 1463 * n`, forcing `Δ ≤ U4` and `isGap Δ = true`.
   - Since `27225 * 67^2 * 1459^2 * 1461^2 * 1463^2 > 10^21`, `n` is non-square, so `2 ∣ σ(n)` and `Δ ∈ {2, 22}`.
3. **Algebraic collapse `e67 = 1` and three compact kernel shards:**
   - `e67 ≥ 4` violates `n < 10^21`; `e67 = 2` gives `3 ∣ gcd(n, σ(n)) ∣ Δ` (`3 ∣ 4557`); `e67 = 3` gives
     `5 ∣ gcd(n, σ(n)) ∣ Δ` (`5 ∣ 305320`). Both contradict `Δ ∈ {2, 22}`, forcing `e67 = 1` unconditionally.
   - With fixed `M0 = 27225 * 67 = 1824075`, `S0 = 53599 * 68 = 3644732`, strict Euler bounds force `p2 ≤ 7943`.
   - Every prefix `(A, S)` with `A ∣ n` and `S ∣ σ(n)` has `Nat.gcd A S ∈ {1, 11}` (`goodGcd_of_dvd`).
   - Combined with AM-GM discriminant pruning (`4 * A1 * S1^2 < LIMIT * D1^2`) and exact `p3` determination
     (`D2 * p3 = S2 - Δ` for `a3 = 1`, `p3 = S2 / D2 + 1` for `a3 ≥ 2`), three tiny `decide +kernel` shards over the
     45 primes in `[1459, 1783]` eliminate every remaining case cleanly.

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining parent reduction blob `0fef609f138999326599bbc46357de45501b9743`.
- Adapts the `GoodCov` prime-power lifting, pure-`ℕ` `sigmaPE` / AM-GM discriminant pruning, `goodGcd` divisibility
  filtering, and binary-tree candidate list framework from `@bdolan02`'s accepted base-`73359` cutoff-45 `H1` and
  cutoff-63 `H2` closures, with fresh base-`27225` coverage and algebraic `e67 = 1` collapse.
- Proof formalization of `H1`: `@bdolan02`.
-/

namespace Erdos470Cutoff1455H1_27225_67

private def LIMIT : ℕ := 10 ^ 21
private def M0 : ℕ := 1824075
private def S0 : ℕ := 3644732

/- ### Part 1: Pure-`ℕ` `sigmaPE`, monotonicity, parity, and pseudoperfect helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE]; omega

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ k => rw [sigmaPE]; omega

private lemma sigmaPE_ge_add_mul_pow {p a : ℕ} (ha : 1 ≤ a) :
    (p + 1) * p ^ (a - 1) ≤ sigmaPE p a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  simp only [Nat.add_sub_cancel_left]
  rw [show 1 + k = k + 1 by omega, sigmaPE]
  have h1 := sigmaPE_ge_pow p k
  rw [pow_succ]
  nlinarith

private lemma sigmaPE_eq_pow_add_pred {p a : ℕ} (ha : 1 ≤ a) :
    sigmaPE p a = p ^ a + sigmaPE p (a - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  simp only [Nat.add_sub_cancel_left]
  rw [show 1 + k = k + 1 by omega, sigmaPE]
  omega

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ]
    have hprev : ∑ x ∈ Finset.range (e + 1), p ^ x = ∑ d ∈ (p ^ e).divisors, d := by
      rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [hprev, ih, sigmaPE]

private lemma sum_divisors_mul_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  simpa [ArithmeticFunction.sigma_one_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop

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

private lemma sigmaPE_ratio_lt_of_ge {p c : ℕ} (hc : 1 < c) (hpc : c ≤ p) (e : ℕ) :
    sigmaPE p e * (c - 1) < c * p ^ e := by
  have hp1 : 1 < p := by omega
  have h1 := sigmaPE_mul_pred_lt hp1 e
  have h2 : c * (sigmaPE p e * (p - 1)) < c * p ^ (e + 1) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have hle : p * (c - 1) ≤ c * (p - 1) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ c)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ p)
    simp only [Nat.add_sub_cancel_left]
    nlinarith
  have h3 : p * (sigmaPE p e * (c - 1)) ≤ c * (sigmaPE p e * (p - 1)) := by
    have ha : p * (sigmaPE p e * (c - 1)) = sigmaPE p e * (p * (c - 1)) := by ring
    have hb : c * (sigmaPE p e * (p - 1)) = sigmaPE p e * (c * (p - 1)) := by ring
    rw [ha, hb]; exact Nat.mul_le_mul_left _ hle
  have h4 : p * (sigmaPE p e * (c - 1)) < p * (c * p ^ e) := by
    have : c * p ^ (e + 1) = p * (c * p ^ e) := by rw [pow_succ]; ring
    omega
  exact Nat.lt_of_mul_lt_mul_left h4

private lemma two_dvd_sigmaPE_of_odd {p e : ℕ} (hp : Odd p) (he : Odd e) :
    2 ∣ sigmaPE p e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    have h1 : sigmaPE p (2 * 0 + 1) = 1 + p := by simp [sigmaPE]
    rw [h1]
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

private lemma base_le_pow {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma mul_two_le_sq_add_sq (x y : ℕ) : 2 * x * y ≤ x * x + y * y := by
  rcases le_total x y with h | h <;> nlinarith

private lemma abundant_iff_sum_divisors {n : ℕ} (_hn : 0 < n) (hab : n.Abundant) :
    2 * n < ∑ d ∈ n.divisors, d := by
  have h1 : n < ∑ d ∈ n.properDivisors, d := hab
  have hsplit := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

private lemma deficient_iff_sum_divisors {d : ℕ} (_hd : 0 < d) (hdef : d.Deficient) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have h1 : ∑ x ∈ d.properDivisors, x < d := hdef
  have hsplit := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  omega

private lemma pseudoperfect_of_sub_eq {n : ℕ} {S : Finset ℕ} (hn : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (hS : S ⊆ n.properDivisors)
    (hsum : ∑ d ∈ S, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ S, Finset.sdiff_subset, ?_⟩
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have hdisj : ∑ d ∈ n.properDivisors \ S, d + ∑ d ∈ S, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hS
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

/- ### Part 2: Subset-sum coverage `GoodCov` from `27225 = 3^2 * 5^2 * 11^2` and prime-power lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 7 || s == 22

private lemma isGap_false_of_ge23 {s : ℕ} (hs : 23 ≤ s) : isGap s = false := by
  simp only [isGap, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

private def isGapDelta (s : ℕ) : Bool :=
  s == 2 || s == 22

private lemma isGapDelta_of_isGap_even {s : ℕ} (hgap : isGap s = true) (heven : s % 2 = 0) :
    isGapDelta s = true := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq]
  omega

private lemma le_22_of_isGapDelta {s : ℕ} (h : isGapDelta s = true) : s ≤ 22 := by
  simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at h
  omega

private def GoodCov (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ s ≤ U, isGap s = false → HasSum D s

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
    simp only [canMake] at h
    split_ifs at h with hle
    · rw [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rcases ih hds_nd h1 with ⟨S, hSsub, hSsum⟩
        have hd_notS : d ∉ S := fun hm => hd_not (List.mem_toFinset.mp (hSsub hm))
        refine ⟨insert d S, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact List.mem_toFinset.mpr (List.mem_cons_self ..)
          · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hSsub hxS)))
        · rw [Finset.sum_insert hd_notS, hSsum]; omega
      · rcases ih hds_nd h2 with ⟨S, hSsub, hSsum⟩
        refine ⟨S, fun x hx => List.mem_toFinset.mpr
          (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hSsub hx))), hSsum⟩
    · rcases ih hds_nd h with ⟨S, hSsub, hSsum⟩
      refine ⟨S, fun x hx => List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hSsub hx))), hSsum⟩

private def seed8List : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33]

private def extra18List : List ℕ :=
  [45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075]

private lemma seed8_goodCov : GoodCov seed8List.toFinset 79 := by
  have hchk : (List.range 80).all
      (fun s => isGap s || canMake seed8List s) = true := by
    decide +kernel
  have hnd : seed8List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 80 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hU : 79 ≤ U) (hd_not : d ∉ D) (hd_le : d ≤ U - 22) :
    GoodCov (insert d D) (U + d) := by
  intro s hs hgap
  by_cases hsU : s ≤ U
  · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · have ht_lo : 23 ≤ s - d := by omega
    have ht_hi : s - d ≤ U := by omega
    rcases hcov (s - d) ht_hi (isGap_false_of_ge23 ht_lo) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 22) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hU : 79 ≤ U) (hnd : ds.Nodup)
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
    have hcov1 : GoodCov (insert d D) (U + d) := goodCov_insert hcov hU hd_notD hd_le
    have hdisj1 : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxD
      · exact hd_not_rest hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxD
    have hih := ih hcov1 (by omega) hrest_nd hdisj1 hrest_chk
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp
    rw [hunion] at hih
    simpa [List.sum_cons, Nat.add_assoc] using hih

private lemma base27225_goodCov : GoodCov (27225 : ℕ).divisors 26351 := by
  have hchk : checkInsertChain 79 extra18List = true := by decide
  have hnd : extra18List.Nodup := by decide
  have hdisj : ∀ d ∈ extra18List, d ∉ seed8List.toFinset := by decide
  have hsum : 79 + extra18List.sum = 26351 := by decide
  have hcov := goodCov_chain seed8_goodCov (le_refl 79) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed8List.toFinset ∪ extra18List.toFinset ⊆ (27225 : ℕ).divisors := by
    have hall : (seed8List ++ extra18List).all (fun d => decide (27225 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed8List ++ extra18List := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hs hgap
  rcases hcov s hs hgap with ⟨S, hSsub, hSsum⟩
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

private lemma goodCov_mul_prime_pow {m U p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U) (hstep : 24 * p + 21 ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have hppos : 0 < p := hp.pos
    have hM0_sub : m.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
    have hMe_sub : (m * p ^ e).divisors.image (p * ·) ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdvd : d ∣ m * p ^ e := Nat.dvd_of_mem_divisors hd
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (e + 1) = p * (m * p ^ e) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p hdvd
    have hdisj : Disjoint m.divisors ((m * p ^ e).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hs hgap
    by_cases hsU : s ≤ U
    · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hM0_sub, hSsum⟩
    · set t := 23 + (s - 23) % p
      have hmod_lt : (s - 23) % p < p := Nat.mod_lt _ hppos
      have ht1 : 23 ≤ t := by omega
      have ht2 : t ≤ U := by omega
      have hsub_ge : 23 * p ≤ s - t := by omega
      have hq_lo : 23 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have h1 : (s - t) % p = 0 := by
          have : s - t = (s - 23) - (s - 23) % p := by omega
          rw [this]
          have hdiv := Nat.div_add_mod (s - 23) p
          have : (s - 23) - (s - 23) % p = p * ((s - 23) / p) := by omega
          rw [this, Nat.mul_mod_right]
        have h2 := Nat.div_add_mod (s - t) p
        omega
      have htSum := hcov t ht2 (isGap_false_of_ge23 ht1)
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge23 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

/- ### Part 3: Size bounds, `Δ ∈ {2, 22}`, `e67 = 1` collapse, and `p2 ≤ 7943` -/

private lemma p1_ge_1459 {p1 : ℕ} (hp1 : p1.Prime) (hodd1 : Odd p1) (hlo : 1455 ≤ p1) :
    1459 ≤ p1 := by
  have hne1455 : p1 ≠ 1455 := by
    intro h; rw [h] at hp1
    rcases hp1.eq_one_or_self_of_dvd 3 ⟨485, by norm_num⟩ with h1 | h2 <;> omega
  have hne1457 : p1 ≠ 1457 := by
    intro h; rw [h] at hp1
    rcases hp1.eq_one_or_self_of_dvd 31 ⟨47, by norm_num⟩ with h1 | h2 <;> omega
  rcases hodd1 with ⟨k, hk⟩
  omega

private lemma not_dvd_27225 {p : ℕ} (hp : p.Prime) (hgt : 12 ≤ p) : ¬ p ∣ 27225 := by
  intro hd
  have h27 : (27225 : ℕ) = 3 ^ 2 * (5 ^ 2 * 11 ^ 2) := by norm_num
  rw [h27] at hd
  rcases hp.dvd_mul.mp hd with h9 | h3025
  · have := hp.dvd_of_dvd_pow h9; have := Nat.le_of_dvd (by norm_num) this; omega
  · rcases hp.dvd_mul.mp h3025 with h25 | h121
    · have := hp.dvd_of_dvd_pow h25; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp.dvd_of_dvd_pow h121; have := Nat.le_of_dvd (by norm_num) this; omega

private lemma delta_le_of_mul_1462_27225 {S n U : ℕ}
    (hmul : S * 1462 < 2 * 1463 * n) (hU : 27225 * U = 26351 * n) :
    S - 2 * n ≤ U := by
  by_cases hle : 2 * n ≤ S
  · have hdiff : (S - 2 * n) * 1462 < 2 * n := by
      have hsub : (S - 2 * n) * 1462 + 2 * n * 1462 = S * 1462 := by
        rw [← add_mul, Nat.sub_add_cancel hle]
      linarith
    have hmulU : 27225 * (1462 * (S - 2 * n)) < 27225 * (1462 * U) := by
      have h1 : 27225 * (1462 * (S - 2 * n)) < 27225 * (2 * n) := by nlinarith
      have h2 : 27225 * (2 * n) ≤ 1462 * (26351 * n) := by nlinarith
      have h3 : 1462 * (26351 * n) = 27225 * (1462 * U) := by linarith
      omega
    have hlt : 1462 * (S - 2 * n) < 1462 * U := Nat.lt_of_mul_lt_mul_left hmulU
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
  · have : S - 2 * n = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
    rw [this]; exact Nat.zero_le U

private lemma two_dvd_sigma_of_lt_limit
    {e67 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he67 : 1 ≤ e67) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 1459 ≤ p1) (hp2_lo : 1461 ≤ p2) (hp3_lo : 1463 ≤ p3)
    (hn_eq : n = 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) :
    2 ∣ ∑ d ∈ n.divisors, d := by
  have h67o : Odd 67 := ⟨33, by norm_num⟩
  rw [hsig_eq]
  by_cases ho67 : Odd e67
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (two_dvd_sigmaPE_of_odd h67o ho67) _) _) _) _
  by_cases hoa1 : Odd a1
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (two_dvd_sigmaPE_of_odd hodd1 hoa1) _) _) _
  by_cases hoa2 : Odd a2
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (two_dvd_sigmaPE_of_odd hodd2 hoa2) _) _
  by_cases hoa3 : Odd a3
  · exact dvd_mul_of_dvd_right (two_dvd_sigmaPE_of_odd hodd3 hoa3) _
  exfalso
  have hev : ∀ {x : ℕ}, ¬ Odd x → x % 2 = 0 := by
    intro x hx; by_contra h; exact hx ⟨x / 2, by omega⟩
  have h67_ge : 2 ≤ e67 := by have := hev ho67; omega
  have ha1_ge : 2 ≤ a1 := by have := hev hoa1; omega
  have ha2_ge : 2 ≤ a2 := by have := hev hoa2; omega
  have ha3_ge : 2 ≤ a3 := by have := hev hoa3; omega
  have hp67_sq : 4489 ≤ 67 ^ e67 := le_trans (by norm_num : 4489 ≤ 67 ^ 2) (Nat.pow_le_pow_right (by norm_num) h67_ge)
  have hpa1_sq : 1459 ^ 2 ≤ p1 ^ a1 :=
    le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right (by omega) ha1_ge)
  have hpa2_sq : 1461 ^ 2 ≤ p2 ^ a2 :=
    le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right (by omega) ha2_ge)
  have hpa3_sq : 1463 ^ 2 ≤ p3 ^ a3 :=
    le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right (by omega) ha3_ge)
  have hmul : 27225 * 4489 * 1459 ^ 2 * 1461 ^ 2 * 1463 ^ 2 ≤ n := by
    rw [hn_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27225 hp67_sq) hpa1_sq) hpa2_sq) hpa3_sq
  have hbig : LIMIT ≤ 27225 * 4489 * 1459 ^ 2 * 1461 ^ 2 * 1463 ^ 2 := by norm_num [LIMIT]
  omega

private lemma delta_in_two_gaps
    {e67 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he67 : 1 ≤ e67) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 1459 ≤ p1) (hp1_hi : p1 ≤ 1783) (hp2_lo : 1461 ≤ p2) (hp3_lo : 1463 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hn_pos : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) (hnp : ¬ n.Pseudoperfect)
    (hdefA : 53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2)) :
    isGapDelta ((∑ d ∈ n.divisors, d) - 2 * n) = true := by
  have h67p : Nat.Prime 67 := by norm_num
  have hpow67 : 67 ≤ 67 ^ e67 := base_le_pow (by omega) he67
  have hpow1 : 1459 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have hpow2 : 1461 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (by omega) ha2)
  have hpow2_self : p2 ≤ p2 ^ a2 := base_le_pow (by omega) ha2
  have hpow3_self : p3 ≤ p3 ^ a3 := base_le_pow (by omega) ha3
  have hp2_size : p2 ≤ 613040 := by
    by_contra hgt
    have h1 : 613040 ≤ p2 ^ a2 := le_trans (by omega) hpow2_self
    have h2 : 613040 ≤ p3 ^ a3 := le_trans (by omega) hpow3_self
    have hmul : 27225 * 67 * 1459 * 613040 * 613040 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27225 hpow67) hpow1) h1) h2
    have hbig : LIMIT ≤ 27225 * 67 * 1459 * 613040 * 613040 := by norm_num [LIMIT]
    omega
  have hp3_size : p3 ≤ 257188653 := by
    by_contra hgt
    have h1 : 257188654 ≤ p3 ^ a3 := le_trans (by omega) hpow3_self
    have hmul : 27225 * 67 * 1459 * 1461 * 257188654 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27225 hpow67) hpow1) hpow2) h1
    have hbig : LIMIT ≤ 27225 * 67 * 1459 * 1461 * 257188654 := by norm_num [LIMIT]
    omega
  -- Lift 1: 67^e67
  have hc1 := goodCov_mul_prime_pow (by norm_num) h67p (not_dvd_27225 h67p (by norm_num))
    base27225_goodCov (by norm_num) e67
  have hU1_ge : 26351 * 67 ≤ 26351 * 67 ^ e67 := Nat.mul_le_mul_left 26351 hpow67
  have hm1_pos : 0 < 27225 * 67 ^ e67 := by positivity
  have hnd_pref : ∀ {q : ℕ}, q.Prime → 1459 ≤ q → ¬ q ∣ 27225 * 67 ^ e67 := by
    intro q hq hqlo hd
    rcases hq.dvd_mul.mp hd with h1 | h67
    · exact not_dvd_27225 hq (by omega) h1
    · have := hq.dvd_of_dvd_pow h67; have := Nat.le_of_dvd (by norm_num) this; omega
  -- Lift 2: p1^a1
  have hc2 := goodCov_mul_prime_pow hm1_pos hp1 (hnd_pref hp1 hp1_lo) hc1 (by omega) a1
  have hU2_ge : 26351 * 67 * 1459 ≤ 26351 * 67 ^ e67 * p1 ^ a1 := Nat.mul_le_mul hU1_ge hpow1
  have hm2_pos : 0 < 27225 * 67 ^ e67 * p1 ^ a1 := Nat.mul_pos hm1_pos (Nat.pow_pos hp1.pos)
  -- Lift 3: p2^a2
  have hnd_p2 : ¬ p2 ∣ 27225 * 67 ^ e67 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | hp1d
    · exact hnd_pref hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
  have hc3 := goodCov_mul_prime_pow hm2_pos hp2 hnd_p2 hc2 (by omega) a2
  have hU3_ge : 26351 * 67 * 1459 * 1461 ≤ 26351 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_le_mul hU2_ge hpow2
  have hm3_pos : 0 < 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_pos hm2_pos (Nat.pow_pos hp2.pos)
  -- Lift 4: p3^a3
  have hnd_p3 : ¬ p3 ∣ 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | hp2d
    · rcases hp3.dvd_mul.mp h1 with h2 | hp1d
      · exact hnd_pref hp3 (by omega) h2
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow hp2d; have := Nat.le_of_dvd (by omega) this; omega
  have hc4 := goodCov_mul_prime_pow hm3_pos hp3 hnd_p3 hc3 (by omega) a3
  set U4 := 26351 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hU4_eq : 27225 * U4 = 26351 * n := by
    rw [hn_eq]; dsimp only [U4]; ring
  have hcov_n : GoodCov n.divisors U4 := by simpa [hn_eq] using hc4
  have hmul_1462 : (∑ d ∈ n.divisors, d) * 1462 < 2 * 1463 * n := by
    have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 1463) (by omega) hp3_lo a3
    have hlhs : (∑ d ∈ n.divisors, d) * 1462 =
        (53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2) * (sigmaPE p3 a3 * 1462) := by
      rw [hsig_eq]; ring
    have hrhs : 2 * 1463 * n =
        (2 * (27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2)) * (1463 * p3 ^ a3) := by
      rw [hn_eq]; ring
    rw [hlhs, hrhs]; exact Nat.mul_lt_mul'' hdefA hr3
  have hDelta_le : (∑ d ∈ n.divisors, d) - 2 * n ≤ U4 := delta_le_of_mul_1462_27225 hmul_1462 hU4_eq
  have hDelta_lt_n : (∑ d ∈ n.divisors, d) - 2 * n < n := by omega
  have hgap : isGap ((∑ d ∈ n.divisors, d) - 2 * n) = true := by
    by_contra hnot
    have hfalse : isGap ((∑ d ∈ n.divisors, d) - 2 * n) = false := by
      cases h : isGap ((∑ d ∈ n.divisors, d) - 2 * n)
      · rfl
      · exact absurd h hnot
    rcases hcov_n _ hDelta_le hfalse with ⟨S, hSsub, hSsum⟩
    exact hnp (pseudoperfect_of_sub_eq hn_pos hab
      (subset_properDivisors_of_sum_lt hSsub (hSsum.trans_lt hDelta_lt_n)) hSsum)
  have h2_sig : 2 ∣ ∑ d ∈ n.divisors, d :=
    two_dvd_sigma_of_lt_limit he67 ha1 ha2 ha3 hodd1 hodd2 hodd3
      hp1_lo hp2_lo hp3_lo hn_eq hsig_eq hn_lt
  have hmod2 : ((∑ d ∈ n.divisors, d) - 2 * n) % 2 = 0 := by
    rcases h2_sig with ⟨k, hk⟩; omega
  exact isGapDelta_of_isGap_even hgap hmod2

private lemma e67_eq_one
    {e67 a1 a2 a3 p1 p2 p3 n Δ : ℕ}
    (he67 : 1 ≤ e67) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1_lo : 1459 ≤ p1) (hp2_lo : 1461 ≤ p2) (hp3_lo : 1463 ≤ p3)
    (hn_eq : n = 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hgap : isGapDelta Δ = true)
    (hsigΔ : 53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * n + Δ) :
    e67 = 1 := by
  have he67_le3 : e67 ≤ 3 := by
    by_contra hgt
    have h4 : 67 ^ 4 ≤ 67 ^ e67 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 1459 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
    have h2 : 1461 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (by omega) ha2)
    have h3 : 1463 ≤ p3 ^ a3 := le_trans hp3_lo (base_le_pow (by omega) ha3)
    have hmul : 27225 * 67 ^ 4 * 1459 * 1461 * 1463 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27225 h4) h1) h2) h3
    have hbig : LIMIT ≤ 27225 * 67 ^ 4 * 1459 * 1461 * 1463 := by norm_num [LIMIT]
    omega
  have hΔ_cases : Δ = 2 ∨ Δ = 22 := by
    simpa [isGapDelta, Bool.or_eq_true, beq_iff_eq] using hgap
  have hne2 : e67 ≠ 2 := by
    intro h2; subst h2
    have h3n : 3 ∣ n := ⟨9075 * 67 ^ 2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; ring⟩
    have h3s : 3 ∣ sigmaPE 67 2 := by decide
    have h3T : 3 ∣ 2 * n + Δ := by
      rw [← hsigΔ]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h3s _) _) _) _
    rcases h3n with ⟨a, ha⟩; rcases h3T with ⟨b, hb⟩
    rcases hΔ_cases with rfl | rfl <;> omega
  have hne3 : e67 ≠ 3 := by
    intro h3; subst h3
    have h5n : 5 ∣ n := ⟨5445 * 67 ^ 3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; ring⟩
    have h5s : 5 ∣ sigmaPE 67 3 := by decide
    have h5T : 5 ∣ 2 * n + Δ := by
      rw [← hsigΔ]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h5s _) _) _) _
    rcases h5n with ⟨a, ha⟩; rcases h5T with ⟨b, hb⟩
    rcases hΔ_cases with rfl | rfl <;> omega
  omega

private lemma p2_le_7943
    {a1 a2 a3 p1 p2 p3 n : ℕ}
    (hodd2 : Odd p2) (hp1_lo : 1459 ≤ p1) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d = S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p2 ≤ 7943 := by
  by_contra hgt
  have hp2_ge : 7945 ≤ p2 := by rcases hodd2 with ⟨k, hk⟩; omega
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 1459) (by omega) hp1_lo a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 7945) (by omega) hp2_ge a2
  have hrp3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 7947) (by omega) (by omega) a3
  have hm := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hrp1 hrp2) hrp3
  have hS0 : 0 < S0 := by norm_num [S0]
  have hm' := Nat.mul_lt_mul_of_pos_left hm hS0
  set D := 1458 * 7944 * 7946
  have hlhs : (∑ d ∈ n.divisors, d) * D =
      S0 * ((sigmaPE p1 a1 * 1458) * (sigmaPE p2 a2 * 7944) * (sigmaPE p3 a3 * 7946)) := by
    rw [hsig_eq]; dsimp only [D]; ring
  have hrhs : S0 * ((1459 * p1 ^ a1) * (7945 * p2 ^ a2) * (7947 * p3 ^ a3)) * M0 =
      (S0 * 1459 * 7945 * 7947) * n := by
    rw [hn_eq]; ring
  have hlt1 : (∑ d ∈ n.divisors, d) * D * M0 < (S0 * 1459 * 7945 * 7947) * n := by
    rw [hlhs, ← hrhs]
    exact Nat.mul_lt_mul_of_pos_right hm' (by norm_num [M0])
  have hconst : S0 * 1459 * 7945 * 7947 ≤ 2 * D * M0 := by norm_num [S0, M0, D]
  have hle2 : (S0 * 1459 * 7945 * 7947) * n ≤ 2 * n * D * M0 := by
    have := Nat.mul_le_mul_right n hconst; linarith
  have hgt_ab : 2 * n * D * M0 < (∑ d ∈ n.divisors, d) * D * M0 :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hab (by norm_num [D])) (by norm_num [M0])
  omega

/- ### Part 4: GCD pruning, AM-GM pruning, binary-tree candidate lists, and three compact shards -/

private def smallPrimes89 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def notDiv89 (p : ℕ) : Bool :=
  smallPrimes89.all (fun q => p % q != 0)

private lemma notDiv89_of_prime {p : ℕ} (hp : p.Prime) (hlo : 1459 ≤ p) :
    notDiv89 p = true := by
  unfold notDiv89
  rw [List.all_eq_true]
  intro q hq
  have hq_bounds : 2 ≤ q ∧ q ≤ 89 := by
    have hall : smallPrimes89.all (fun x => decide (2 ≤ x ∧ x ≤ 89)) = true := by decide
    have h1 := List.all_eq_true.mp hall q hq
    simpa [decide_eq_true_eq] using h1
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private def candsStep2Tree (pred : ℕ → Bool) (cur : ℕ) : ℕ → List ℕ
  | 0 => if pred cur then [cur] else []
  | d + 1 => candsStep2Tree pred cur d ++ candsStep2Tree pred (cur + 2 * 2 ^ d) d

private lemma mem_candsStep2Tree {pred : ℕ → Bool} {cur d p : ℕ}
    (hlo : cur ≤ p) (hhi : p < cur + 2 * 2 ^ d) (hmod : (p - cur) % 2 = 0)
    (hpred : pred p = true) :
    p ∈ candsStep2Tree pred cur d := by
  induction d generalizing cur with
  | zero =>
    have heq : p = cur := by omega
    subst heq; simp [candsStep2Tree, hpred]
  | succ d ih =>
    unfold candsStep2Tree
    rw [List.mem_append]
    by_cases hlt : p < cur + 2 * 2 ^ d
    · left; exact ih hlo hlt hmod
    · right
      have hpow : 2 * 2 ^ (d + 1) = 2 * 2 ^ d + 2 * 2 ^ d := by rw [pow_succ]; ring
      have hmod' : (p - (cur + 2 * 2 ^ d)) % 2 = 0 := by
        rcases Nat.exists_eq_add_of_le (by omega : cur + 2 * 2 ^ d ≤ p) with ⟨r, hr⟩
        have hsub1 : p - cur = 2 * 2 ^ d + r := by omega
        have hsub2 : p - (cur + 2 * 2 ^ d) = r := by omega
        rw [hsub1] at hmod; rw [hsub2]
        omega
      exact ih (by omega) (by omega) hmod'

private def p1Chunk1 : List ℕ := candsStep2Tree (fun x => decide (x ≤ 1565) && notDiv89 x) 1459 6
private def p1Chunk2 : List ℕ := candsStep2Tree (fun x => decide (x ≤ 1673) && notDiv89 x) 1567 6
private def p1Chunk3 : List ℕ := candsStep2Tree (fun x => decide (x ≤ 1783) && notDiv89 x) 1675 6
private def p2List : List ℕ := candsStep2Tree (fun x => decide (x ≤ 7943) && notDiv89 x) 1461 12

private def goodGcd (A S : ℕ) : Bool :=
  let g := Nat.gcd A S
  g == 1 || g == 11

private lemma goodGcd_of_dvd
    {A S n T Δ : ℕ}
    (hAn : A ∣ n) (hST : S ∣ T) (hodd : Odd n)
    (hT : T = 2 * n + Δ) (hgap : isGapDelta Δ = true) :
    goodGcd A S = true := by
  set g := Nat.gcd A S
  have hgA : g ∣ A := Nat.gcd_dvd_left A S
  have hgS : g ∣ S := Nat.gcd_dvd_right A S
  have hgn : g ∣ n := dvd_trans hgA hAn
  have hgT : g ∣ T := dvd_trans hgS hST
  have hg2n : g ∣ 2 * n := dvd_mul_of_dvd_right hgn 2
  have hgΔ : g ∣ Δ := by
    rcases hgT with ⟨a, ha⟩
    rcases hg2n with ⟨b, hb⟩
    exact ⟨a - b, by rw [Nat.mul_sub_left_distrib]; omega⟩
  have hodd_g : g % 2 = 1 := by
    by_contra h
    have h2g : 2 ∣ g := ⟨g / 2, by omega⟩
    rcases dvd_trans h2g hgn with ⟨k, hk⟩
    rcases hodd with ⟨m, hm⟩
    omega
  have hΔ_pos : 0 < Δ := by
    simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap; omega
  have hle : g ≤ 22 := le_trans (Nat.le_of_dvd hΔ_pos hgΔ) (le_22_of_isGapDelta hgap)
  have hmod : Δ % g = 0 := Nat.mod_eq_zero_of_dvd hgΔ
  have hchk : (List.range 23).all (fun x =>
      (List.range 23).all (fun y =>
        !(isGapDelta y && (x % 2 == 1) && (y % x == 0)) || (x == 1 || x == 11))) = true := by
    decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk g (List.mem_range.mpr (by omega)))
    Δ (List.mem_range.mpr (by have := le_22_of_isGapDelta hgap; omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne] at h1
  unfold goodGcd
  rcases h1 with ((h1a | h1b) | h1c) | hres
  · rw [hgap] at h1a; cases h1a
  · omega
  · omega
  · simp only [Bool.or_eq_true]; exact hres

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
      simp only [Nat.add_sub_cancel_left]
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

private lemma s2_gt_d2_mul_succ_of_abundant
    {A2 S2 p2 p3 a3 : ℕ} (hp2 : 1 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S2 < 2 * A2)
    (hab : 2 * (A2 * p3 ^ a3) < S2 * sigmaPE p3 a3) :
    (2 * A2 - S2) * (p2 + 1) < S2 := by
  have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := p2 + 2) (by omega) hp23 a3
  have hS2_pos : 0 < S2 := by
    rcases Nat.eq_zero_or_pos S2 with h0 | hpos
    · rw [h0, zero_mul] at hab; exact (Nat.not_lt_zero _ hab).elim
    · exact hpos
  have h1 : 2 * (A2 * p3 ^ a3) * (p2 + 1) < S2 * sigmaPE p3 a3 * (p2 + 1) :=
    Nat.mul_lt_mul_of_pos_right hab (by omega)
  have h2 : S2 * sigmaPE p3 a3 * (p2 + 1) < S2 * ((p2 + 2) * p3 ^ a3) := by
    rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hr3 hS2_pos
  have h3 : (2 * A2 * (p2 + 1)) * p3 ^ a3 < (S2 * (p2 + 2)) * p3 ^ a3 := by
    have ha : 2 * (A2 * p3 ^ a3) * (p2 + 1) = (2 * A2 * (p2 + 1)) * p3 ^ a3 := by ring
    have hb : S2 * ((p2 + 2) * p3 ^ a3) = (S2 * (p2 + 2)) * p3 ^ a3 := by ring
    omega
  have h4 : 2 * A2 * (p2 + 1) < S2 * (p2 + 2) := Nat.lt_of_mul_lt_mul_right h3
  have hsplit : 2 * A2 = (2 * A2 - S2) + S2 := by omega
  nlinarith

private lemma a2_size_bound_of_delta_le22
    {A2 S2 p3 a3 Δ : ℕ}
    (ha3 : 1 ≤ a3) (hdef2 : S2 < 2 * A2) (hΔ : Δ ≤ 22)
    (hsig : S2 * sigmaPE p3 a3 = 2 * (A2 * p3 ^ a3) + Δ)
    (hlt : A2 * p3 ^ a3 < LIMIT) :
    A2 * (S2 - 22) < LIMIT * (2 * A2 - S2) := by
  set D2 := 2 * A2 - S2
  have hD2 : 0 < D2 := by omega
  have hsp : sigmaPE p3 a3 = p3 ^ a3 + sigmaPE p3 (a3 - 1) := sigmaPE_eq_pow_add_pred ha3
  have hpos : 1 ≤ sigmaPE p3 (a3 - 1) := sigmaPE_pos p3 (a3 - 1)
  have hD2p : S2 - 22 ≤ D2 * p3 ^ a3 := by
    rw [hsp, mul_add] at hsig
    have hmul1 : S2 ≤ S2 * sigmaPE p3 (a3 - 1) := Nat.le_mul_of_pos_right S2 hpos
    have hsplit : 2 * (A2 * p3 ^ a3) = D2 * p3 ^ a3 + S2 * p3 ^ a3 := by
      have : 2 * A2 = D2 + S2 := by omega
      nlinarith
    omega
  have h1 : A2 * (S2 - 22) ≤ D2 * (A2 * p3 ^ a3) := by
    calc A2 * (S2 - 22) ≤ A2 * (D2 * p3 ^ a3) := Nat.mul_le_mul_left A2 hD2p
      _ = D2 * (A2 * p3 ^ a3) := by ring
  have h2 : D2 * (A2 * p3 ^ a3) < D2 * LIMIT := Nat.mul_lt_mul_of_pos_left hlt hD2
  have h3 : D2 * LIMIT = LIMIT * D2 := by ring
  omega

private lemma p2_quad_of_a2_bound
    {A1 S1 p2 a2 : ℕ}
    (hp2 : 1 ≤ p2) (ha2 : 1 ≤ a2) (hS1 : 22 < S1) (hdef1 : S1 < 2 * A1)
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2))
    (hb : A1 * p2 ^ a2 * (S1 * sigmaPE p2 a2 - 22) <
      LIMIT * (2 * (A1 * p2 ^ a2) - S1 * sigmaPE p2 a2)) :
    A1 * S1 * p2 * p2 + LIMIT * S1 < LIMIT * (2 * A1 - S1) * p2 := by
  set D1 := 2 * A1 - S1
  set P := p2 ^ (a2 - 1)
  have hP_pos : 1 ≤ P := Nat.one_le_pow (a2 - 1) p2 hp2
  have hpow : p2 ^ a2 = p2 * P := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha2
    dsimp only [P]
    simp only [Nat.add_sub_cancel_left]
    rw [show 1 + k = k + 1 by omega, pow_succ]; ring
  have hsig : (p2 + 1) * P ≤ sigmaPE p2 a2 := sigmaPE_ge_add_mul_pow ha2
  have hS2_ge : S1 * p2 * P + S1 * P ≤ S1 * sigmaPE p2 a2 := by
    have := Nat.mul_le_mul_left S1 hsig
    linarith
  have hS2_sub : S1 * p2 * P ≤ S1 * sigmaPE p2 a2 - 22 := by
    have : 22 ≤ S1 * P := by nlinarith
    omega
  have hD2_le : (2 * (A1 * p2 ^ a2) - S1 * sigmaPE p2 a2) + S1 * P ≤ D1 * p2 * P := by
    have hsplit : 2 * A1 = D1 + S1 := by omega
    rw [hpow] at hdef2 ⊢
    have h2A : 2 * (A1 * (p2 * P)) = D1 * p2 * P + S1 * p2 * P := by nlinarith
    omega
  have hlhs : A1 * S1 * p2 * p2 * P ≤ A1 * p2 ^ a2 * (S1 * sigmaPE p2 a2 - 22) := by
    have h1 : A1 * S1 * p2 * p2 * P ≤ A1 * (p2 * P) * (S1 * p2 * P) := by
      have : A1 * (p2 * P) * (S1 * p2 * P) = (A1 * S1 * p2 * p2 * P) * P := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ hP_pos
    have h2 : A1 * (p2 * P) * (S1 * p2 * P) ≤ A1 * (p2 * P) * (S1 * sigmaPE p2 a2 - 22) :=
      Nat.mul_le_mul_left _ hS2_sub
    rw [hpow]; exact le_trans h1 h2
  have hrhs : LIMIT * (2 * (A1 * p2 ^ a2) - S1 * sigmaPE p2 a2) + LIMIT * S1 * P ≤
      LIMIT * D1 * p2 * P := by
    have := Nat.mul_le_mul_left LIMIT hD2_le
    linarith
  have hcomb : (A1 * S1 * p2 * p2 + LIMIT * S1) * P < (LIMIT * D1 * p2) * P := by
    linarith
  exact Nat.lt_of_mul_lt_mul_right hcomb

private lemma amgm_of_p2_quad
    {A1 S1 D1 p2 : ℕ} (hA1 : 0 < A1) (hS1 : 0 < S1)
    (hquad : A1 * S1 * p2 * p2 + LIMIT * S1 < LIMIT * D1 * p2) :
    4 * A1 * S1 * S1 < LIMIT * D1 * D1 := by
  have hpos : 0 < 4 * A1 * S1 := by positivity
  have h1 : (4 * A1 * S1) * (A1 * S1 * p2 * p2 + LIMIT * S1) <
      (4 * A1 * S1) * (LIMIT * D1 * p2) := Nat.mul_lt_mul_of_pos_left hquad hpos
  have hsq := mul_two_le_sq_add_sq (2 * A1 * S1 * p2) (LIMIT * D1)
  have h2 : (4 * A1 * S1 * S1) * LIMIT < (LIMIT * D1 * D1) * LIMIT := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right h2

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

private def checkDeltaOne (A2 S2 D2 p2 delta : ℕ) : Bool :=
  if (S2 - delta) % D2 != 0 then true
  else
    let p3 := (S2 - delta) / D2
    !(p2 < p3 && A2 * p3 < LIMIT)

private def checkDelta2 (A2 S2 D2 p2 : ℕ) : Bool :=
  checkDeltaOne A2 S2 D2 p2 2 && checkDeltaOne A2 S2 D2 p2 22

private def checkA3Loop (A2 S2 D2 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a3 => decide (LIMIT ≤ A2 * (p2 + 2) ^ a3)
  | fuel + 1, a3 =>
    if LIMIT ≤ A2 * (p2 + 2) ^ a3 then true
    else
      let okThis :=
        if a3 == 1 then
          if S2 ≤ D2 * (p2 + 2) then true
          else checkDelta2 A2 S2 D2 p2
        else
          if S2 ≤ D2 * (p2 + 1) then true
          else
            let p3 := S2 / D2 + 1
            let pa := p3 ^ a3
            let rhs := S2 * sigmaPE p3 (a3 - 1)
            let lhs := D2 * pa
            !(p2 < p3 && A2 * pa < LIMIT && lhs < rhs && isGapDelta (rhs - lhs))
      if okThis then checkA3Loop A2 S2 D2 p2 fuel (a3 + 1) else false

private def checkA2Loop (A1 S1 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a2 => decide (LIMIT ≤ A1 * p2 ^ a2 * (p2 + 2))
  | fuel + 1, a2 =>
    let A2 := A1 * p2 ^ a2
    if LIMIT ≤ A2 * (p2 + 2) then true
    else
      let S2 := S1 * sigmaPE p2 a2
      let okThis :=
        if !goodGcd A2 S2 || 2 * A2 ≤ S2 then true
        else
          let D2 := 2 * A2 - S2
          if S2 ≤ D2 * (p2 + 1) || LIMIT * D2 ≤ A2 * (S2 - 22) then true
          else checkA3Loop A2 S2 D2 p2 3 1
      if okThis then checkA2Loop A1 S1 p2 fuel (a2 + 1) else false

private def checkA1Loop (p1 : ℕ) : ℕ → ℕ → Bool
  | 0, a1 => decide (LIMIT ≤ M0 * p1 ^ a1 * (p1 + 2) * (p1 + 4))
  | fuel + 1, a1 =>
    let A1 := M0 * p1 ^ a1
    if LIMIT ≤ A1 * (p1 + 2) * (p1 + 4) then true
    else
      let S1 := S0 * sigmaPE p1 a1
      let okThis :=
        if !goodGcd A1 S1 || 2 * A1 ≤ S1 then true
        else
          let D1 := 2 * A1 - S1
          if LIMIT * D1 * D1 ≤ 4 * A1 * S1 * S1 then true
          else
            let p2_hi := 2 * S1 / D1 + 1
            p2List.all (fun p2 =>
              if p2 ≤ p1 || p2_hi < p2 then true else checkA2Loop A1 S1 p2 3 1)
      if okThis then checkA1Loop p1 fuel (a1 + 1) else false

private lemma shard_1 : p1Chunk1.all (fun p1 => checkA1Loop p1 3 1) = true := by decide +kernel
private lemma shard_2 : p1Chunk2.all (fun p1 => checkA1Loop p1 3 1) = true := by decide +kernel
private lemma shard_3 : p1Chunk3.all (fun p1 => checkA1Loop p1 3 1) = true := by decide +kernel

private lemma checkDeltaOne_sound
    {A2 S2 D2 p2 p3 delta : ℕ}
    (hD2 : 0 < D2) (hp23 : p2 + 2 ≤ p3)
    (hmain : D2 * p3 = S2 - delta) (hlt : A2 * p3 < LIMIT)
    (hchk : checkDeltaOne A2 S2 D2 p2 delta = true) :
    False := by
  unfold checkDeltaOne at hchk
  have hmod0 : (S2 - delta) % D2 = 0 := by rw [← hmain, mul_comm, Nat.mul_mod_left]
  have hnot_mod : ¬ ((S2 - delta) % D2 != 0) = true := by simp [hmod0]
  rw [if_neg hnot_mod] at hchk
  have hdiv : (S2 - delta) / D2 = p3 := by rw [← hmain, Nat.mul_div_right p3 hD2]
  rw [hdiv] at hchk
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
  rcases hchk with h1 | h2 <;> omega

private lemma checkDelta2_sound
    {A2 S2 D2 p2 p3 Δ : ℕ}
    (hD2 : 0 < D2) (hp23 : p2 + 2 ≤ p3)
    (hgap : isGapDelta Δ = true)
    (hmain : D2 * p3 = S2 - Δ) (hlt : A2 * p3 < LIMIT)
    (hchk : checkDelta2 A2 S2 D2 p2 = true) :
    False := by
  simp only [checkDelta2, Bool.and_eq_true] at hchk
  simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with rfl | rfl
  · exact checkDeltaOne_sound hD2 hp23 hmain hlt hchk.1
  · exact checkDeltaOne_sound hD2 hp23 hmain hlt hchk.2

private lemma checkA3_sound
    {A2 S2 p2 p3 a3 Δ fuel a3_lo : ℕ}
    (ha3_ge : a3_lo ≤ a3) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S2 < 2 * A2) (h22_lt : 22 < S2)
    (hgap : isGapDelta Δ = true)
    (hsig_eq : S2 * sigmaPE p3 a3 = 2 * (A2 * p3 ^ a3) + Δ)
    (hn_lt : A2 * p3 ^ a3 < LIMIT)
    (hchk : checkA3Loop A2 S2 (2 * A2 - S2) p2 fuel a3_lo = true) :
    False := by
  set D2 := 2 * A2 - S2
  have hD2 : 0 < D2 := by omega
  have hΔ_le : Δ ≤ 22 := le_22_of_isGapDelta hgap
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
        else checkDelta2 A2 S2 D2 p2
      else
        if S2 ≤ D2 * (p2 + 1) then true
        else
          !(decide (p2 < S2 / D2 + 1) && decide (A2 * (S2 / D2 + 1) ^ a3_lo < LIMIT) &&
            decide (D2 * (S2 / D2 + 1) ^ a3_lo < S2 * sigmaPE (S2 / D2 + 1) (a3_lo - 1)) &&
            isGapDelta (S2 * sigmaPE (S2 / D2 + 1) (a3_lo - 1) - D2 * (S2 / D2 + 1) ^ a3_lo))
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
        have hsig1 : sigmaPE p3 1 = 1 + p3 := by simp [sigmaPE]
        rw [hsig1, pow_one] at hsig_eq
        rw [pow_one] at hn_lt
        have hmain : D2 * p3 = S2 - Δ := by
          have hadd : D2 * p3 + Δ = S2 := by
            have : 2 * A2 = D2 + S2 := by omega
            nlinarith
          omega
        have hS2_gt : ¬ S2 ≤ D2 * (p2 + 2) := by
          have hmul : D2 * (p2 + 2) ≤ D2 * p3 := Nat.mul_le_mul_left D2 hp23
          have hΔ_pos : 0 < Δ := by
            simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap; omega
          omega
        rw [if_neg hS2_gt] at hok
        exact checkDelta2_sound hD2 hp23 hgap hmain hn_lt hok
      · have hne1 : (a3 == 1) = false := by simp [ha3_1]
        rw [hne1] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        have ha3_ge2 : 2 ≤ a3 := by omega
        have hdecomp : D2 * p3 ^ a3 + Δ = S2 * sigmaPE p3 (a3 - 1) := by
          have hsp := sigmaPE_eq_pow_add_pred (p := p3) ha3_pos
          rw [hsp, mul_add] at hsig_eq
          have hsplit : 2 * (A2 * p3 ^ a3) = D2 * p3 ^ a3 + S2 * p3 ^ a3 := by
            have : 2 * A2 = D2 + S2 := by omega
            nlinarith
          omega
        have hp3_eq : p3 = S2 / D2 + 1 := p3_eq_div_add_one hD2 (by omega) ha3_ge2 (by omega) hdecomp
        have hS2_gt : ¬ S2 ≤ D2 * (p2 + 1) := by
          have hsig_lt : sigmaPE p3 (a3 - 1) * (p3 - 1) < p3 ^ a3 := by
            have : (a3 - 1) + 1 = a3 := by omega
            simpa [this] using sigmaPE_mul_pred_lt (by omega : 1 < p3) (a3 - 1)
          have hS2_pos : 0 < S2 := by omega
          have hmul1 : D2 * p3 ^ a3 * (p3 - 1) ≤ S2 * sigmaPE p3 (a3 - 1) * (p3 - 1) := by
            rw [← hdecomp]; exact Nat.mul_le_mul_right _ (by omega)
          have hmul2' : S2 * sigmaPE p3 (a3 - 1) * (p3 - 1) < S2 * p3 ^ a3 := by
            rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hsig_lt hS2_pos
          have hmul3' : D2 * (p3 - 1) * p3 ^ a3 < S2 * p3 ^ a3 := by
            have : D2 * (p3 - 1) * p3 ^ a3 = D2 * p3 ^ a3 * (p3 - 1) := by ring
            rw [this]; exact lt_of_le_of_lt hmul1 hmul2'
          have hlt_d : D2 * (p3 - 1) < S2 := Nat.lt_of_mul_lt_mul_right hmul3'
          have hle_d : D2 * (p2 + 1) ≤ D2 * (p3 - 1) := Nat.mul_le_mul_left D2 (by omega)
          omega
        rw [if_neg hS2_gt] at hok
        rw [← hp3_eq] at hok
        have hΔ_pos : 0 < Δ := by
          simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap; omega
        have hlt_lhs : D2 * p3 ^ a3 < S2 * sigmaPE p3 (a3 - 1) := by omega
        have hsub_eq : S2 * sigmaPE p3 (a3 - 1) - D2 * p3 ^ a3 = Δ := by omega
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, hsub_eq] at hok
        rcases hok with ((h1 | h2) | h3) | h4
        · omega
        · omega
        · omega
        · rw [hgap] at h4; cases h4
    · exact ih (by omega) hnext

private lemma checkA2_sound
    {A1 S1 p2 p3 a2 a3 Δ fuel a2_lo : ℕ}
    (ha2_ge : a2_lo ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hgcd2 : goodGcd (A1 * p2 ^ a2) (S1 * sigmaPE p2 a2) = true)
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2))
    (h22_lt : 22 < S1 * sigmaPE p2 a2)
    (hgap : isGapDelta Δ = true)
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
    set A2' := A1 * p2 ^ a2_lo
    set S2' := S1 * sigmaPE p2 a2_lo
    set D2' := 2 * A2' - S2'
    set okThis :=
      if (!goodGcd A2' S2' || decide (2 * A2' ≤ S2')) = true then true
      else if (decide (S2' ≤ D2' * (p2 + 1)) || decide (LIMIT * D2' ≤ A2' * (S2' - 22))) = true then true
      else checkA3Loop A2' S2' D2' p2 3 1
    have ⟨hok, hnext⟩ : okThis = true ∧ checkA2Loop A1 S1 p2 fuel (a2_lo + 1) = true := by
      by_cases h1 : okThis = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : a2 = a2_lo
    · subst heq
      dsimp only [okThis, A2', S2', D2'] at hok
      have hcond1 : ¬ (!goodGcd (A1 * p2 ^ a2) (S1 * sigmaPE p2 a2) ||
          decide (2 * (A1 * p2 ^ a2) ≤ S1 * sigmaPE p2 a2)) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hgcd2]
        rintro (h | h)
        · cases h
        · omega
      rw [if_neg hcond1] at hok
      have hΔ_pos : 0 < Δ := by
        simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap; omega
      have hab : 2 * (A1 * p2 ^ a2 * p3 ^ a3) < S1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
      have hs2_gt := s2_gt_d2_mul_succ_of_abundant (by omega) hp23 hdef2 hab
      have hb := a2_size_bound_of_delta_le22 ha3_pos hdef2 (le_22_of_isGapDelta hgap) hsig_eq hn_lt
      have hcond2 : ¬ (decide (S1 * sigmaPE p2 a2 ≤ (2 * (A1 * p2 ^ a2) - S1 * sigmaPE p2 a2) * (p2 + 1)) ||
          decide (LIMIT * (2 * (A1 * p2 ^ a2) - S1 * sigmaPE p2 a2) ≤
            A1 * p2 ^ a2 * (S1 * sigmaPE p2 a2 - 22))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [if_neg hcond2] at hok
      exact checkA3_sound ha3_pos ha3_pos hp2_lo hp23 hdef2 h22_lt hgap hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private lemma checkA1_sound
    {p1 p2 p3 a1 a2 a3 Δ fuel a1_lo : ℕ}
    (ha1_ge : a1_lo ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_lo : 1459 ≤ p1) (hp2_lo : 1461 ≤ p2) (hp2_hi : p2 ≤ 7943) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hgcd1 : goodGcd (M0 * p1 ^ a1) (S0 * sigmaPE p1 a1) = true)
    (hgcd2 : goodGcd (M0 * p1 ^ a1 * p2 ^ a2) (S0 * sigmaPE p1 a1 * sigmaPE p2 a2) = true)
    (hdef1 : S0 * sigmaPE p1 a1 < 2 * (M0 * p1 ^ a1))
    (hdef2 : S0 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M0 * p1 ^ a1 * p2 ^ a2))
    (hgap : isGapDelta Δ = true)
    (hsig_eq : S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkA1Loop p1 fuel a1_lo = true) :
    False := by
  have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow (by omega) ha2_pos)
  have hp3_ge : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3_pos)
  have hpow_ge : ∀ k, k ≤ a1 → M0 * p1 ^ k * (p1 + 2) * (p1 + 4) ≤ M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := fun k hk =>
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M0 (Nat.pow_le_pow_right (by omega) hk)) hp2_ge) hp3_ge
  induction fuel generalizing a1_lo with
  | zero =>
    simp only [checkA1Loop, decide_eq_true_eq] at hchk
    have := hpow_ge a1_lo ha1_ge; omega
  | succ fuel ih =>
    unfold checkA1Loop at hchk
    dsimp only at hchk
    have hnot_big : ¬ LIMIT ≤ M0 * p1 ^ a1_lo * (p1 + 2) * (p1 + 4) := by have := hpow_ge a1_lo ha1_ge; omega
    rw [if_neg hnot_big] at hchk
    set A1' := M0 * p1 ^ a1_lo
    set S1' := S0 * sigmaPE p1 a1_lo
    set D1' := 2 * A1' - S1'
    set okThis :=
      if (!goodGcd A1' S1' || decide (2 * A1' ≤ S1')) = true then true
      else if LIMIT * D1' * D1' ≤ 4 * A1' * S1' * S1' then true
      else
        p2List.all (fun p2 =>
          if (decide (p2 ≤ p1) || decide (2 * S1' / D1' + 1 < p2)) = true then true
          else checkA2Loop A1' S1' p2 3 1)
    have ⟨hok, hnext⟩ : okThis = true ∧ checkA1Loop p1 fuel (a1_lo + 1) = true := by
      by_cases h1 : okThis = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : a1 = a1_lo
    · subst heq
      dsimp only [okThis, A1', S1', D1'] at hok
      set A1 := M0 * p1 ^ a1
      set S1 := S0 * sigmaPE p1 a1
      set D1 := 2 * A1 - S1
      have hcond1 : ¬ (!goodGcd A1 S1 || decide (2 * A1 ≤ S1)) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hgcd1]
        rintro (h | h)
        · cases h
        · omega
      rw [if_neg hcond1] at hok
      have hS1_gt22 : 22 < S1 := by
        have := sigmaPE_pos p1 a1
        have : S0 ≤ S1 := Nat.le_mul_of_pos_right S0 this
        have : 22 < S0 := by norm_num [S0]
        omega
      have hA1_pos : 0 < A1 := Nat.mul_pos (by norm_num [M0]) (Nat.pow_pos (by omega))
      have hb2 := a2_size_bound_of_delta_le22 ha3_pos hdef2 (le_22_of_isGapDelta hgap) hsig_eq hn_lt
      have hquad := p2_quad_of_a2_bound (by omega) ha2_pos hS1_gt22 hdef1 hdef2 hb2
      have hamgm := amgm_of_p2_quad hA1_pos (by omega) hquad
      have hcond2 : ¬ LIMIT * D1 * D1 ≤ 4 * A1 * S1 * S1 := Nat.not_le_of_gt hamgm
      rw [if_neg hcond2] at hok
      have hΔ_pos : 0 < Δ := by
        simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap; omega
      have hab : 2 * (A1 * p2 ^ a2 * p3 ^ a3) < S1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
      have hp2_hi1 : p2 ≤ 2 * S1 / D1 + 1 := p2_le_of_abundant (by omega) hp23 hdef1 hab
      have hmod2 : (p2 - 1461) % 2 = 0 := by rcases hodd2 with ⟨k, hk⟩; omega
      have hpred2 : (decide (p2 ≤ 7943) && notDiv89 p2) = true := by
        simp [hp2_hi, notDiv89_of_prime hp2 (by omega)]
      have hp2_mem : p2 ∈ p2List :=
        mem_candsStep2Tree hp2_lo (by norm_num; omega) hmod2 hpred2
      have hchk2 := List.all_eq_true.mp hok p2 hp2_mem
      have hnot_skip : ¬ (decide (p2 ≤ p1) || decide (2 * S1 / D1 + 1 < p2)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [if_neg hnot_skip] at hchk2
      have hS2_gt22 : 22 < S1 * sigmaPE p2 a2 := by
        have := sigmaPE_pos p2 a2
        have : S1 ≤ S1 * sigmaPE p2 a2 := Nat.le_mul_of_pos_right S1 this
        omega
      exact checkA2_sound ha2_pos ha3_pos (by omega) hp23 hgcd2 hdef2 hS2_gt22 hgap hsig_eq hn_lt hchk2
    · exact ih (by omega) hnext

/- ### Part 5: Master theorem assembly -/

private lemma coprime_of_prime_gt {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    Nat.Coprime m p :=
  (hp.coprime_iff_not_dvd.mpr hnd).symm

private lemma main_contra
    {e67 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he67 : 1 ≤ e67) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hcut : 1455 ≤ p1) (hp1_lt : p1 < 1785) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 27225 * 67 ^ e67 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  have hp1_lo : 1459 ≤ p1 := p1_ge_1459 hp1 hodd1 hcut
  have hp1_hi : p1 ≤ 1783 := by rcases hodd1 with ⟨k, hk⟩; omega
  have hp2_lo : 1461 ≤ p2 := by omega
  have hp3_lo : 1463 ≤ p3 := by omega
  have h67p : Nat.Prime 67 := by norm_num
  have hcop67 : Nat.Coprime 27225 (67 ^ e67) :=
    (coprime_of_prime_gt h67p (not_dvd_27225 h67p (by norm_num))).pow_right e67
  set A0 := 27225 * 67 ^ e67
  have hnd_pref : ∀ {q : ℕ}, q.Prime → 1459 ≤ q → ¬ q ∣ A0 := by
    intro q hq hqlo hd
    rcases hq.dvd_mul.mp hd with h1 | h67
    · exact not_dvd_27225 hq (by omega) h1
    · have := hq.dvd_of_dvd_pow h67; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop1 : Nat.Coprime A0 (p1 ^ a1) :=
    (coprime_of_prime_gt hp1 (hnd_pref hp1 hp1_lo)).pow_right a1
  have hnd2 : ¬ p2 ∣ A0 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | h2
    · exact hnd_pref hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop2 : Nat.Coprime (A0 * p1 ^ a1) (p2 ^ a2) :=
    (coprime_of_prime_gt hp2 hnd2).pow_right a2
  have hnd3 : ¬ p3 ∣ A0 * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | h3
    · rcases hp3.dvd_mul.mp h1 with h2 | h1'
      · exact hnd_pref hp3 (by omega) h2
      · have := hp3.dvd_of_dvd_pow h1'; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by omega) this; omega
  have hcop3t : Nat.Coprime (A0 * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (coprime_of_prime_gt hp3 hnd3).pow_right a3
  have hsig27225 : ∑ d ∈ (27225 : ℕ).divisors, d = 53599 := by
    rw [show (27225 : ℕ) = 3 ^ 2 * 5 ^ 2 * 11 ^ 2 by norm_num,
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3 ^ 2 * 5 ^ 2) (11 ^ 2)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3 ^ 2) (5 ^ 2)),
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2]
    decide
  have hsig0 : ∑ d ∈ A0.divisors, d = 53599 * sigmaPE 67 e67 := by
    dsimp only [A0]
    rw [sum_divisors_mul_coprime hcop67, hsig27225, sum_divisors_prime_pow_eq_sigmaPE h67p e67]
  have hsig1 : ∑ d ∈ (A0 * p1 ^ a1).divisors, d = 53599 * sigmaPE 67 e67 * sigmaPE p1 a1 := by
    rw [sum_divisors_mul_coprime hcop1, hsig0, sum_divisors_prime_pow_eq_sigmaPE hp1 a1]
  have hsig2 : ∑ d ∈ (A0 * p1 ^ a1 * p2 ^ a2).divisors, d =
      53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    rw [sum_divisors_mul_coprime hcop2, hsig1, sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsig_eq : ∑ d ∈ n.divisors, d =
      53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hn_eq, sum_divisors_mul_coprime hcop3t, hsig2, sum_divisors_prime_pow_eq_sigmaPE hp3 a3]
  have hA0_pos : 0 < A0 := by positivity
  have hp2_pow_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha2)
  have hp3_pow_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
  have hn_pos : 0 < n := by rw [hn_eq]; positivity
  have hA1_pos : 0 < A0 * p1 ^ a1 := by positivity
  have hA1_mem : A0 * p1 ^ a1 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; ring⟩, ?_⟩
    have hgt : 1 < p2 ^ a2 * p3 ^ a3 :=
      lt_of_lt_of_le hp2_pow_gt1 (Nat.le_mul_of_pos_right _ (by omega))
    have hn1 : n = A0 * p1 ^ a1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
    rw [hn1]
    calc A0 * p1 ^ a1 = A0 * p1 ^ a1 * 1 := (mul_one _).symm
      _ < A0 * p1 ^ a1 * (p2 ^ a2 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_left hgt hA1_pos
  have hdef1 : 53599 * sigmaPE 67 e67 * sigmaPE p1 a1 < 2 * (A0 * p1 ^ a1) := by
    have := deficient_iff_sum_divisors hA1_pos (hdef (A0 * p1 ^ a1) hA1_mem)
    rw [hsig1] at this; exact this
  have hA2_pos : 0 < A0 * p1 ^ a1 * p2 ^ a2 := by positivity
  have hA2_mem : A0 * p1 ^ a1 * p2 ^ a2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p3 ^ a3, hn_eq⟩, ?_⟩
    rw [hn_eq]
    calc A0 * p1 ^ a1 * p2 ^ a2 = A0 * p1 ^ a1 * p2 ^ a2 * 1 := (mul_one _).symm
      _ < A0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_lt_mul_of_pos_left hp3_pow_gt1 hA2_pos
  have hdef2 : 53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (A0 * p1 ^ a1 * p2 ^ a2) := by
    have := deficient_iff_sum_divisors hA2_pos (hdef (A0 * p1 ^ a1 * p2 ^ a2) hA2_mem)
    rw [hsig2] at this; exact this
  have hab : 2 * n < ∑ d ∈ n.divisors, d := abundant_iff_sum_divisors hn_pos hw.1
  have hgap : isGapDelta ((∑ d ∈ n.divisors, d) - 2 * n) = true :=
    delta_in_two_gaps he67 ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
      hp1_lo hp1_hi hp2_lo hp3_lo hp12 hp23 hn_eq hsig_eq hn_lt hn_pos hab hw.2 hdef2
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hsigΔ : 53599 * sigmaPE 67 e67 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * n + Δ := by
    rw [← hsig_eq]; omega
  have he67_1 : e67 = 1 :=
    e67_eq_one he67 ha1 ha2 ha3 hp1_lo hp2_lo hp3_lo hn_eq hn_lt hgap hsigΔ
  subst he67_1
  have hA0_eq : A0 = M0 := by dsimp only [A0, M0]; norm_num
  have hS0_eq : 53599 * sigmaPE 67 1 = S0 := by dsimp only [S0]; decide
  have hn_eq' : n = M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by rw [hn_eq]; dsimp only [M0]; ring
  have hsig_eq' : ∑ d ∈ n.divisors, d = S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hsig_eq, hS0_eq]
  have hsigΔ' : S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ := by
    rw [← hsig_eq', ← hn_eq']; omega
  have hdef1' : S0 * sigmaPE p1 a1 < 2 * (M0 * p1 ^ a1) := by
    rwa [hS0_eq, hA0_eq] at hdef1
  have hdef2' : S0 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M0 * p1 ^ a1 * p2 ^ a2) := by
    rwa [hS0_eq, hA0_eq] at hdef2
  have hn_lt' : M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT := by rwa [← hn_eq']
  have hp2_hi : p2 ≤ 7943 := p2_le_7943 hodd2 hp1_lo hp23 hn_eq' hsig_eq' hab
  have hodd_n : Odd n := by
    rw [hn_eq']
    have hM0o : Odd M0 := ⟨912037, by norm_num [M0]⟩
    exact ((hM0o.mul hodd1.pow).mul hodd2.pow).mul hodd3.pow
  have hsigΔ_n : S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * n + Δ := by
    rw [← hn_eq'] at hsigΔ'; exact hsigΔ'
  have hdvd1 : S0 * sigmaPE p1 a1 ∣ S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
    ⟨sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hgcd1 : goodGcd (M0 * p1 ^ a1) (S0 * sigmaPE p1 a1) = true :=
    goodGcd_of_dvd ⟨p2 ^ a2 * p3 ^ a3, by rw [hn_eq']; ring⟩ hdvd1 hodd_n hsigΔ_n hgap
  have hgcd2 : goodGcd (M0 * p1 ^ a1 * p2 ^ a2) (S0 * sigmaPE p1 a1 * sigmaPE p2 a2) = true :=
    goodGcd_of_dvd ⟨p3 ^ a3, hn_eq'⟩ ⟨sigmaPE p3 a3, rfl⟩ hodd_n hsigΔ_n hgap
  have hchkA1 : checkA1Loop p1 3 1 = true := by
    have hnd89 : notDiv89 p1 = true := notDiv89_of_prime hp1 hp1_lo
    by_cases h1 : p1 ≤ 1565
    · have hmod : (p1 - 1459) % 2 = 0 := by rcases hodd1 with ⟨k, hk⟩; omega
      have hmem : p1 ∈ p1Chunk1 :=
        mem_candsStep2Tree hp1_lo (by norm_num; omega) hmod (by simp [h1, hnd89])
      exact List.all_eq_true.mp shard_1 p1 hmem
    · by_cases h2 : p1 ≤ 1673
      · have hmod : (p1 - 1567) % 2 = 0 := by rcases hodd1 with ⟨k, hk⟩; omega
        have hmem : p1 ∈ p1Chunk2 :=
          mem_candsStep2Tree (by rcases hodd1 with ⟨k, hk⟩; omega) (by norm_num; omega) hmod (by simp [h2, hnd89])
        exact List.all_eq_true.mp shard_2 p1 hmem
      · have hmod : (p1 - 1675) % 2 = 0 := by rcases hodd1 with ⟨k, hk⟩; omega
        have hmem : p1 ∈ p1Chunk3 :=
          mem_candsStep2Tree (by rcases hodd1 with ⟨k, hk⟩; omega) (by norm_num; omega) hmod (by simp [hp1_hi, hnd89])
        exact List.all_eq_true.mp shard_3 p1 hmem
  exact checkA1_sound ha1 ha2 ha3 hp2 hodd2 hp1_lo hp2_lo hp2_hi hp12 hp23
    hgcd1 hgcd2 hdef1' hdef2' hgap hsigΔ' hn_lt' hchkA1

end Erdos470Cutoff1455H1_27225_67

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1785 xs ys ⟨hxs, hys, hlen⟩ hpair n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p11, e11⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p67, e67⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases ys with _ | ⟨⟨y1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y3, a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  by_cases hge : 1785 ≤ y1
  · refine h1785 [(p3, e3), (p5, e5), (p11, e11), (p67, e67)] [(y1, a1), (y2, a2), (y3, a3)]
      ⟨hxs, ?_, hlen⟩ hpair hn_lt hw hdef
    simp only [List.foldr] at hys ⊢
    exact ⟨hge, hys.2⟩
  · cases hxs with | cons hx3 h1 =>
    cases h1 with | cons hx5 h2 =>
    cases h2 with | cons hx11 h3 =>
    cases h3 with | cons hx67 _ =>
    rcases hx3 with ⟨_, rfl, _, h3eq⟩
    rcases hx5 with ⟨_, rfl, _, h5eq⟩
    rcases hx11 with ⟨_, rfl, _, h11eq⟩
    rcases hx67 with ⟨_, rfl, h67e, _⟩
    dsimp only at h3eq h5eq h11eq h67e
    have he3 : 2 = e3 := h3eq rfl
    have he5 : 2 = e5 := h5eq rfl
    have he11 : 2 = e11 := h11eq rfl
    subst he3; subst he5; subst he11
    simp only [List.foldr] at hys
    rcases hys with ⟨hp1_lo, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3, hodd3, ha3, _⟩
    have hn_eq : n = 27225 * 67 ^ e67 * y1 ^ a1 * y2 ^ a2 * y3 ^ a3 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      ring
    exact Erdos470Cutoff1455H1_27225_67.main_contra h67e ha1 ha2 ha3
      hp1 hp2 hp3 hodd1 hodd2 hodd3 hp1_lo (by omega) hp12 hp23 hn_eq hn_lt hw hdef
