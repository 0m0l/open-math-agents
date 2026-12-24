import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Cutoff-45 Closure for `[(3,3,false),(11,1,false),(13,1,false),(19,1,false),(31,1,false)]` + 3 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1`:
`closes [(3,3,false),(11,1,false),(13,1,false),(19,1,false),(31,1,false)] 45 3 (10 ^ 21)`.

## Proof structure
1. **Universal tail bounds (`p1_ge_47`, `p2_ge_53`, `p3_ge_59`, `p1_le_115`, `p2_le_503`, `p3_le_235566276`):**
   - `45, 49, 51, 55, 57` are composite and tail primes are odd, giving `47 ≤ p1`, `53 ≤ p2`, `59 ≤ p3`.
   - Monotone `sigmaPE` ratio upper bounds over all exponents yield `p1 ≤ 115` and `p2 ≤ 503` unconditionally.
   - If `235566277 ≤ p3`, then `n < 10^21` forces `A2 < 4245090021290`; a compact kernel certificate (`shard_p3_bound`,
     with abundancy guards `p1 ≤ 3 * S0 / D0 + 1` and `p2 ≤ 2 * S1 / D1 + 1`) certifies `S2 * 235566277 ≤ 2 * A2 * 235566276`
     for every surviving deficient `A2`, contradicting abundance of `n`. Hence `p3 ≤ 235566276`.
2. **Base-73359 `GoodCov` lifting to `Δ = σ(n) - 2 * n ∈ {2, 6, 8, 18}`:**
   - `base73359_goodCov` covers `[0, 61022]` in `(73359).divisors` (`73359 = 3^3 * 11 * 13 * 19`) outside `{2, 5, 6, 7, 8, 18}`.
   - Residue-table lifting across `3^(e3 - 3)`, `11^(e11 - 1)`, `13^(e13 - 1)`, `19^(e19 - 1)`, followed by
     `goodCov_mul_prime_pow` (`20 * p + 17 ≤ U`) across `31^e31`, `p1^a1`, `p2^a2`, `p3^a3`, yields
     `GoodCov n.divisors U8` with `73359 * U8 = 61022 * n`.
   - Deficiency of `n / p3^a3` and `59 ≤ p3` give `σ(n) * 58 < 2 * 59 * n`, hence `Δ ≤ U8` and `isGap Δ = true`.
   - Since `(3^2 * 11 * 13 * 19 * 31 * 47 * 53 * 59)^2 > 10^21`, `n` is non-square, so `2 ∣ σ(n)` and `Δ ∈ {2, 6, 8, 18}`.
3. **GCD pruning (`goodGcd`), AM-GM discriminant pruning, and four balanced kernel shards:**
   - Every prefix `(A, S)` with `A ∣ n` and `S ∣ σ(n)` has `Nat.gcd A S ∈ {1, 3, 9}` (`goodGcd_of_dvd`).
   - Combined with AM-GM discriminant pruning (`4 * A1 * S1^2 < LIMIT * D1^2`) and exact `p3` determination
     (`D2 * p3 = S2 - Δ` for `a3 = 1`, `p3 = S2 / D2 + 1` for `a3 ≥ 2`), four balanced `decide +kernel` shards
     (`shard_main_3`, `shard_main_456`, `shard_main_7`, `shard_main_ge8`) close all remaining cases cleanly.

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining parent reduction blob `800ac0b0ec2f815de7379a3eaf9530220cef9ca5`.
- Adapts `@bdolan02`'s accepted base-`73359` cutoff-63 `H2` closure (`29` replaced by `31`, cutoff lowered to `45`,
  recomputed tail bounds and balanced `e3` sharding, zero unmerged imports).
- Proof formalization of `H1`: `@bdolan02`.
-/

namespace Erdos470Cutoff45H1_27_11_13_19_31

private def LIMIT : ℕ := 10 ^ 21
private def A2_CAP : ℕ := 4245090021290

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

/- ### Part 2: Subset-sum coverage `GoodCov` from `73359 = 3^3 * 11 * 13 * 19` and lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 5 || s == 6 || s == 7 || s == 8 || s == 18

private lemma isGap_false_of_ge19 {s : ℕ} (hs : 19 ≤ s) : isGap s = false := by
  simp only [isGap, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

private def isGapDelta (s : ℕ) : Bool :=
  s == 2 || s == 6 || s == 8 || s == 18

private lemma isGapDelta_of_isGap_even {s : ℕ} (hgap : isGap s = true) (heven : s % 2 = 0) :
    isGapDelta s = true := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq]
  omega

private lemma le_18_of_isGapDelta {s : ℕ} (h : isGapDelta s = true) : s ≤ 18 := by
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

private def seed8List : List ℕ := [1, 3, 9, 11, 13, 19, 27, 33]

private def extra23List : List ℕ :=
  [39, 57, 99, 117, 143, 171, 209, 247, 297, 351, 429, 513, 627, 741,
   1287, 1881, 2223, 2717, 3861, 5643, 6669, 8151, 24453]

private lemma seed8_goodCov : GoodCov seed8List.toFinset 97 := by
  have hchk : (List.range 98).all
      (fun s => isGap s || canMake seed8List s) = true := by
    decide +kernel
  have hnd : seed8List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 98 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hU : 97 ≤ U) (hd_not : d ∉ D) (hd_le : d ≤ U - 18) :
    GoodCov (insert d D) (U + d) := by
  intro s hs hgap
  by_cases hsU : s ≤ U
  · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · have ht_lo : 19 ≤ s - d := by omega
    have ht_hi : s - d ≤ U := by omega
    rcases hcov (s - d) ht_hi (isGap_false_of_ge19 ht_lo) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 18) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hU : 97 ≤ U) (hnd : ds.Nodup)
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

private lemma base73359_goodCov : GoodCov (73359 : ℕ).divisors 61022 := by
  have hchk : checkInsertChain 97 extra23List = true := by decide
  have hnd : extra23List.Nodup := by decide
  have hdisj : ∀ d ∈ extra23List, d ∉ seed8List.toFinset := by decide
  have hsum : 97 + extra23List.sum = 61022 := by decide
  have hcov := goodCov_chain seed8_goodCov (le_refl 97) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed8List.toFinset ∪ extra23List.toFinset ⊆ (73359 : ℕ).divisors := by
    have hall : (seed8List ++ extra23List).all (fun d => decide (73359 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed8List ++ extra23List := by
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
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U) (hstep : 20 * p + 17 ≤ U) (e : ℕ) :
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
    · set t := 19 + (s - 19) % p
      have hmod_lt : (s - 19) % p < p := Nat.mod_lt _ hppos
      have ht1 : 19 ≤ t := by omega
      have ht2 : t ≤ U := by omega
      have hsub_ge : 19 * p ≤ s - t := by omega
      have hq_lo : 19 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have h1 : (s - t) % p = 0 := by
          have : s - t = (s - 19) - (s - 19) % p := by omega
          rw [this]
          have hdiv := Nat.div_add_mod (s - 19) p
          have : (s - 19) - (s - 19) % p = p * ((s - 19) / p) := by omega
          rw [this, Nat.mul_mod_right]
        have h2 := Nat.div_add_mod (s - t) p
        omega
      have htSum := hcov t ht2 (isGap_false_of_ge19 ht1)
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge19 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

private lemma goodCov_mul_res_pow {m r U p B : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hr_dvd : r ∣ m) (hnd : ¬ p ∣ r)
    (hres : ∀ j < p, ∃ s ≤ B, s % p = j ∧ HasSum r.divisors s)
    (hcov : GoodCov m.divisors U) (hstep : 19 * p + B ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have hppos : 0 < p := hp.pos
    have hM0_sub : m.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
    have hR_sub : r.divisors ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_left (dvd_trans (Nat.dvd_of_mem_divisors hx) hr_dvd) _, by positivity⟩
    have hMe_sub : (m * p ^ e).divisors.image (p * ·) ⊆ (m * p ^ (e + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdvd : d ∣ m * p ^ e := Nat.dvd_of_mem_divisors hd
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show m * p ^ (e + 1) = p * (m * p ^ e) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p hdvd
    have hdisj : Disjoint r.divisors ((m * p ^ e).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hs hgap
    by_cases hsU : s ≤ U
    · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hM0_sub, hSsum⟩
    · rcases hres (s % p) (Nat.mod_lt s hppos) with ⟨t, htB, htmod, htSum⟩
      have hsub_ge : 19 * p ≤ s - t := by omega
      have hq_lo : 19 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have hts : t ≤ s := by omega
        have hdvd : p ∣ s - t := (Nat.modEq_iff_dvd' hts).mp htmod
        rcases hdvd with ⟨k, hk⟩
        have hk' : (s - t) / p = k := by rw [hk, Nat.mul_div_right k hppos]
        rw [hk', ← hk]; omega
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge19 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hR_sub hMe_sub), hSsum⟩

private def isNodupB : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (fun y => y != x) && isNodupB xs

private lemma isNodupB_sound {l : List ℕ} (h : isNodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [isNodupB, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h.2⟩
    have h1 := List.all_eq_true.mp h.1 x hm
    simp at h1

private lemma sum_toFinset_eq_list_sum {l : List ℕ} (hnd : l.Nodup) :
    ∑ d ∈ l.toFinset, d = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1),
      ih hnd.2, List.sum_cons]

private def checkResTable (r p B : ℕ) (tbl : List (List ℕ)) : Bool :=
  (List.range p).all (fun j =>
    let l := tbl.getD j []
    isNodupB l &&
    l.all (fun d => decide (r % d = 0 ∧ d ≠ 0)) &&
    decide (l.sum ≤ B) &&
    decide (l.sum % p = j))

private lemma resCover_of_table {r p B : ℕ} (hr : r ≠ 0) {tbl : List (List ℕ)}
    (hchk : checkResTable r p B tbl = true) :
    ∀ j < p, ∃ s ≤ B, s % p = j ∧ HasSum r.divisors s := by
  intro j hj
  have hmem : j ∈ List.range p := List.mem_range.mpr hj
  have h1 := List.all_eq_true.mp hchk j hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with ⟨⟨⟨hndB, hall⟩, hle⟩, hmod⟩
  set l := tbl.getD j []
  have hnd : l.Nodup := isNodupB_sound hndB
  refine ⟨l.sum, hle, hmod, l.toFinset, ?_, sum_toFinset_eq_list_sum hnd⟩
  intro d hd
  have hd_l : d ∈ l := List.mem_toFinset.mp hd
  have h2 := List.all_eq_true.mp hall d hd_l
  simp only [decide_eq_true_eq] at h2
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h2.1, hr⟩

private def res3Tbl : List (List ℕ) :=
  [[], [1], [11]]

private def res11Tbl : List (List ℕ) :=
  [[], [1], [1, 3, 9], [3], [1, 3], [3, 13], [1, 3, 13], [1, 9, 19], [19], [9], [1, 9]]

private def res13Tbl : List (List ℕ) :=
  [[], [1], [1, 3, 11], [3], [1, 3], [3, 9, 19], [19], [9, 11], [1, 9, 11], [9], [1, 9], [11], [3, 9]]

private def res19Tbl : List (List ℕ) :=
  [[], [1], [1, 9, 11], [3], [1, 3], [1, 3, 9, 11], [3, 9, 13], [1, 3, 9, 13], [3, 11, 13], [9],
   [1, 9], [11], [3, 9], [1, 3, 9], [3, 11], [1, 3, 11], [3, 13], [1, 3, 13], [1, 3, 9, 11, 13]]

private lemma res3_cover :
    ∀ j < 3, ∃ s ≤ 11, s % 3 = j ∧ HasSum (2717 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 2717 3 11 res3Tbl = true)

private lemma res11_cover :
    ∀ j < 11, ∃ s ≤ 29, s % 11 = j ∧ HasSum (6669 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 6669 11 29 res11Tbl = true)

private lemma res13_cover :
    ∀ j < 13, ∃ s ≤ 31, s % 13 = j ∧ HasSum (5643 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 5643 13 31 res13Tbl = true)

private lemma res19_cover :
    ∀ j < 19, ∃ s ≤ 37, s % 19 = j ∧ HasSum (3861 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 3861 19 37 res19Tbl = true)

/- ### Part 3: Universal bounds `47 ≤ p1 ≤ 115`, `53 ≤ p2 ≤ 503`, `59 ≤ p3 ≤ 235566276`, and `Δ ∈ {2, 6, 8, 18}` -/

private lemma p1_ge_47 {p1 : ℕ} (hp1 : p1.Prime) (hodd1 : Odd p1) (hlo : 45 ≤ p1) :
    47 ≤ p1 := by
  have hne45 : p1 ≠ 45 := by
    intro h; rw [h] at hp1
    rcases hp1.eq_one_or_self_of_dvd 3 ⟨15, by norm_num⟩ with h1 | h2 <;> omega
  rcases hodd1 with ⟨k, hk⟩
  omega

private lemma p2_ge_53 {p1 p2 : ℕ} (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2)
    (hp2 : p2.Prime) (hodd2 : Odd p2) : 53 ≤ p2 := by
  have hne49 : p2 ≠ 49 := by
    intro h; rw [h] at hp2
    rcases hp2.eq_one_or_self_of_dvd 7 ⟨7, by norm_num⟩ with h1 | h2 <;> omega
  have hne51 : p2 ≠ 51 := by
    intro h; rw [h] at hp2
    rcases hp2.eq_one_or_self_of_dvd 3 ⟨17, by norm_num⟩ with h1 | h2 <;> omega
  rcases hodd2 with ⟨k, hk⟩
  omega

private lemma p3_ge_59 {p2 p3 : ℕ} (hp2_lo : 53 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp3 : p3.Prime) (hodd3 : Odd p3) : 59 ≤ p3 := by
  have hne55 : p3 ≠ 55 := by
    intro h; rw [h] at hp3
    rcases hp3.eq_one_or_self_of_dvd 5 ⟨11, by norm_num⟩ with h1 | h2 <;> omega
  have hne57 : p3 ≠ 57 := by
    intro h; rw [h] at hp3
    rcases hp3.eq_one_or_self_of_dvd 3 ⟨19, by norm_num⟩ with h1 | h2 <;> omega
  rcases hodd3 with ⟨k, hk⟩
  omega

private lemma p1_le_115
    {e3 e11 e13 e19 e31 a1 a2 a3 p1 p2 p3 n : ℕ}
    (hodd1 : Odd p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p1 ≤ 115 := by
  by_contra hgt
  have hp1_ge : 117 ≤ p1 := by rcases hodd1 with ⟨k, hk⟩; omega
  have hr3 := sigmaPE_ratio_lt_of_ge (p := 3) (c := 3) (by omega) (le_refl 3) e3
  have hr11 := sigmaPE_ratio_lt_of_ge (p := 11) (c := 11) (by omega) (le_refl 11) e11
  have hr13 := sigmaPE_ratio_lt_of_ge (p := 13) (c := 13) (by omega) (le_refl 13) e13
  have hr19 := sigmaPE_ratio_lt_of_ge (p := 19) (c := 19) (by omega) (le_refl 19) e19
  have hr31 := sigmaPE_ratio_lt_of_ge (p := 31) (c := 31) (by omega) (le_refl 31) e31
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 117) (by omega) hp1_ge a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 119) (by omega) (by omega) a2
  have hrp3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 121) (by omega) (by omega) a3
  have hm := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
    (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hr3 hr11) hr13) hr19) hr31) hrp1) hrp2) hrp3
  set D := 2 * 10 * 12 * 18 * 30 * 116 * 118 * 120
  have hlhs : (∑ d ∈ n.divisors, d) * D =
      (sigmaPE 3 e3 * 2) * (sigmaPE 11 e11 * 10) * (sigmaPE 13 e13 * 12) * (sigmaPE 19 e19 * 18) *
      (sigmaPE 31 e31 * 30) * (sigmaPE p1 a1 * 116) * (sigmaPE p2 a2 * 118) * (sigmaPE p3 a3 * 120) := by
    rw [hsig_eq]; dsimp only [D]; ring
  have hrhs : (3 * 3 ^ e3) * (11 * 11 ^ e11) * (13 * 13 ^ e13) * (19 * 19 ^ e19) *
      (31 * 31 ^ e31) * (117 * p1 ^ a1) * (119 * p2 ^ a2) * (121 * p3 ^ a3) =
      (3 * 11 * 13 * 19 * 31 * 117 * 119 * 121) * n := by
    rw [hn_eq]; ring
  have hlt1 : (∑ d ∈ n.divisors, d) * D < (3 * 11 * 13 * 19 * 31 * 117 * 119 * 121) * n := by
    rw [hlhs, ← hrhs]; exact hm
  have hconst : 3 * 11 * 13 * 19 * 31 * 117 * 119 * 121 ≤ 2 * D := by norm_num [D]
  have hle2 : (3 * 11 * 13 * 19 * 31 * 117 * 119 * 121) * n ≤ 2 * n * D := by
    have := Nat.mul_le_mul_right n hconst; linarith
  have hgt_ab : 2 * n * D < (∑ d ∈ n.divisors, d) * D :=
    Nat.mul_lt_mul_of_pos_right hab (by norm_num [D])
  omega

private lemma p2_le_503
    {e3 e11 e13 e19 e31 a1 a2 a3 p1 p2 p3 n : ℕ}
    (hodd2 : Odd p2) (hp1_lo : 47 ≤ p1) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p2 ≤ 503 := by
  by_contra hgt
  have hp2_ge : 505 ≤ p2 := by rcases hodd2 with ⟨k, hk⟩; omega
  have hr3 := sigmaPE_ratio_lt_of_ge (p := 3) (c := 3) (by omega) (le_refl 3) e3
  have hr11 := sigmaPE_ratio_lt_of_ge (p := 11) (c := 11) (by omega) (le_refl 11) e11
  have hr13 := sigmaPE_ratio_lt_of_ge (p := 13) (c := 13) (by omega) (le_refl 13) e13
  have hr19 := sigmaPE_ratio_lt_of_ge (p := 19) (c := 19) (by omega) (le_refl 19) e19
  have hr31 := sigmaPE_ratio_lt_of_ge (p := 31) (c := 31) (by omega) (le_refl 31) e31
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 47) (by omega) hp1_lo a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 505) (by omega) hp2_ge a2
  have hrp3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 507) (by omega) (by omega) a3
  have hm := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
    (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hr3 hr11) hr13) hr19) hr31) hrp1) hrp2) hrp3
  set D := 2 * 10 * 12 * 18 * 30 * 46 * 504 * 506
  have hlhs : (∑ d ∈ n.divisors, d) * D =
      (sigmaPE 3 e3 * 2) * (sigmaPE 11 e11 * 10) * (sigmaPE 13 e13 * 12) * (sigmaPE 19 e19 * 18) *
      (sigmaPE 31 e31 * 30) * (sigmaPE p1 a1 * 46) * (sigmaPE p2 a2 * 504) * (sigmaPE p3 a3 * 506) := by
    rw [hsig_eq]; dsimp only [D]; ring
  have hrhs : (3 * 3 ^ e3) * (11 * 11 ^ e11) * (13 * 13 ^ e13) * (19 * 19 ^ e19) *
      (31 * 31 ^ e31) * (47 * p1 ^ a1) * (505 * p2 ^ a2) * (507 * p3 ^ a3) =
      (3 * 11 * 13 * 19 * 31 * 47 * 505 * 507) * n := by
    rw [hn_eq]; ring
  have hlt1 : (∑ d ∈ n.divisors, d) * D < (3 * 11 * 13 * 19 * 31 * 47 * 505 * 507) * n := by
    rw [hlhs, ← hrhs]; exact hm
  have hconst : 3 * 11 * 13 * 19 * 31 * 47 * 505 * 507 ≤ 2 * D := by norm_num [D]
  have hle2 : (3 * 11 * 13 * 19 * 31 * 47 * 505 * 507) * n ≤ 2 * n * D := by
    have := Nat.mul_le_mul_right n hconst; linarith
  have hgt_ab : 2 * n * D < (∑ d ∈ n.divisors, d) * D :=
    Nat.mul_lt_mul_of_pos_right hab (by norm_num [D])
  omega

private def smallPrimes43 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def notDiv43 (p : ℕ) : Bool :=
  smallPrimes43.all (fun q => p % q != 0)

private lemma notDiv43_of_prime {p : ℕ} (hp : p.Prime) (hlo : 47 ≤ p) :
    notDiv43 p = true := by
  unfold notDiv43
  rw [List.all_eq_true]
  intro q hq
  have hq_bounds : 2 ≤ q ∧ q ≤ 43 := by
    have hall : smallPrimes43.all (fun x => decide (2 ≤ x ∧ x ≤ 43)) = true := by decide
    have h1 := List.all_eq_true.mp hall q hq
    simpa [decide_eq_true_eq] using h1
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private def candsStep2Chunk (pred : ℕ → Bool) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | cur, k + 1 =>
    if pred cur then cur :: candsStep2Chunk pred (cur + 2) k
    else candsStep2Chunk pred (cur + 2) k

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

private def p1List : List ℕ := candsStep2Chunk notDiv43 47 35
private def p2List : List ℕ := candsStep2Chunk notDiv43 53 226

private def checkExpCap (cap p minRest : ℕ) (cont : ℕ → ℕ → Bool) (M S : ℕ) : ℕ → ℕ → Bool
  | 0, e => decide (cap ≤ M * p ^ e * minRest)
  | fuel + 1, e =>
    let Me := M * p ^ e
    if cap ≤ Me * minRest then true
    else
      if cont Me (S * sigmaPE p e) then checkExpCap cap p minRest cont M S fuel (e + 1)
      else false

private lemma checkExpCap_sound
    {cap p minRest M S e rest fuel e_lo : ℕ} {cont : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) (he_ge : e_lo ≤ e) (hrest : minRest ≤ rest)
    (hlt : M * p ^ e * rest < cap)
    (hchk : checkExpCap cap p minRest cont M S fuel e_lo = true) :
    cont (M * p ^ e) (S * sigmaPE p e) = true := by
  have hpow_ge : ∀ k, k ≤ e → M * p ^ k * minRest ≤ M * p ^ e * rest := fun k hk =>
    Nat.mul_le_mul (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hp hk)) hrest
  induction fuel generalizing e_lo with
  | zero =>
    simp only [checkExpCap, decide_eq_true_eq] at hchk
    have := hpow_ge e_lo he_ge; omega
  | succ fuel ih =>
    unfold checkExpCap at hchk
    dsimp only at hchk
    have hnot_big : ¬ cap ≤ M * p ^ e_lo * minRest := by have := hpow_ge e_lo he_ge; omega
    rw [if_neg hnot_big] at hchk
    have ⟨hok, hnext⟩ : cont (M * p ^ e_lo) (S * sigmaPE p e_lo) = true ∧
        checkExpCap cap p minRest cont M S fuel (e_lo + 1) = true := by
      by_cases h1 : cont (M * p ^ e_lo) (S * sigmaPE p e_lo) = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : e = e_lo
    · subst heq; exact hok
    · exact ih (by omega) hnext

private lemma p1_le_of_abundant
    {M0 S0 p1 p2 p3 a1 a2 a3 : ℕ}
    (hp1_lo : 2 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef0 : S0 < 2 * M0)
    (hab : 2 * (M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 ≤ 3 * S0 / (2 * M0 - S0) + 1 := by
  set D0 := 2 * M0 - S0
  have hD0_pos : 0 < D0 := by omega
  have hr1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := p1) (by omega) (le_refl p1) a1
  have hr2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := p1 + 2) (by omega) hp12 a2
  have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := p1 + 4) (by omega) (by omega) a3
  have hm := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hr1 hr2) hr3
  have hS0_pos : 0 < S0 := by
    by_contra h0
    have : S0 = 0 := by omega
    rw [this] at hab; simp at hab
  set F := (p1 - 1) * (p1 + 1) * (p1 + 3)
  have hF_pos : 0 < F := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h1 : 2 * (M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * F <
      S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * F :=
    Nat.mul_lt_mul_of_pos_right hab hF_pos
  have h2 : S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * F <
      S0 * (p1 * p1 ^ a1 * ((p1 + 2) * p2 ^ a2) * ((p1 + 4) * p3 ^ a3)) := by
    have hlhs : S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * F =
        S0 * (sigmaPE p1 a1 * (p1 - 1) * (sigmaPE p2 a2 * (p1 + 1)) * (sigmaPE p3 a3 * (p1 + 3))) := by
      dsimp only [F]; ring
    rw [hlhs]
    exact Nat.mul_lt_mul_of_pos_left hm hS0_pos
  have h3 : 2 * M0 * F * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      S0 * (p1 * (p1 + 2) * (p1 + 4)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    have ha : 2 * (M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * F =
        2 * M0 * F * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
    have hb : S0 * (p1 * p1 ^ a1 * ((p1 + 2) * p2 ^ a2) * ((p1 + 4) * p3 ^ a3)) =
        S0 * (p1 * (p1 + 2) * (p1 + 4)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
    omega
  have h4 : 2 * M0 * F < S0 * (p1 * (p1 + 2) * (p1 + 4)) :=
    Nat.lt_of_mul_lt_mul_right h3
  have h5 : D0 * (p1 - 1) * ((p1 + 1) * (p1 + 3)) < 3 * S0 * ((p1 + 1) * (p1 + 3)) := by
    have hsplit : 2 * M0 = D0 + S0 := by omega
    have hdiff : p1 * (p1 + 2) * (p1 + 4) ≤ F + 3 * ((p1 + 1) * (p1 + 3)) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ p1)
      dsimp only [F]
      simp only [Nat.add_sub_cancel_left]
      nlinarith
    have hF_eq : F = (p1 - 1) * ((p1 + 1) * (p1 + 3)) := by dsimp only [F]; ring
    rw [hsplit] at h4
    nlinarith
  have h6 : D0 * (p1 - 1) < 3 * S0 := Nat.lt_of_mul_lt_mul_right h5
  have hdm : D0 * (3 * S0 / D0) + (3 * S0) % D0 = 3 * S0 := Nat.div_add_mod (3 * S0) D0
  have hrm : (3 * S0) % D0 < D0 := Nat.mod_lt (3 * S0) hD0_pos
  by_contra hgt
  have hmul : D0 * (3 * S0 / D0 + 1) ≤ D0 * (p1 - 1) := Nat.mul_le_mul_left D0 (by omega)
  have hmul' : D0 * (3 * S0 / D0 + 1) = D0 * (3 * S0 / D0) + D0 := by ring
  omega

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

private def checkP3B_A2 (A1 S1 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a2 => decide (A2_CAP ≤ A1 * p2 ^ a2)
  | fuel + 1, a2 =>
    let A2 := A1 * p2 ^ a2
    if A2_CAP ≤ A2 then true
    else
      let S2 := S1 * sigmaPE p2 a2
      let ok := decide (2 * A2 ≤ S2) || decide (S2 * 235566277 ≤ 2 * A2 * 235566276)
      if ok then checkP3B_A2 A1 S1 p2 fuel (a2 + 1) else false

private def checkP3B_A1 (M0 S0 p1 : ℕ) : ℕ → ℕ → Bool
  | 0, a1 => decide (A2_CAP ≤ M0 * p1 ^ a1 * (p1 + 2))
  | fuel + 1, a1 =>
    let A1 := M0 * p1 ^ a1
    if A2_CAP ≤ A1 * (p1 + 2) then true
    else
      let S1 := S0 * sigmaPE p1 a1
      let ok :=
        if 2 * A1 ≤ S1 then true
        else
          let p2_hi := 2 * S1 / (2 * A1 - S1) + 1
          p2List.all (fun p2 =>
            if p2 ≤ p1 || p2_hi < p2 then true else checkP3B_A2 A1 S1 p2 5 1)
      if ok then checkP3B_A1 M0 S0 p1 fuel (a1 + 1) else false

private def checkP3B_P1 (M0 S0 : ℕ) : Bool :=
  if 2 * M0 ≤ S0 then true
  else
    let p1_hi := 3 * S0 / (2 * M0 - S0) + 1
    p1List.all (fun p1 => if p1_hi < p1 then true else checkP3B_A1 M0 S0 p1 5 1)

private def checkP3B_31 (M S : ℕ) : Bool := checkExpCap A2_CAP 31 (47 * 53) checkP3B_P1 M S 6 1
private def checkP3B_19 (M S : ℕ) : Bool := checkExpCap A2_CAP 19 (31 * 47 * 53) checkP3B_31 M S 6 1
private def checkP3B_13 (M S : ℕ) : Bool := checkExpCap A2_CAP 13 (19 * 31 * 47 * 53) checkP3B_19 M S 6 1
private def checkP3B_11 (M S : ℕ) : Bool := checkExpCap A2_CAP 11 (13 * 19 * 31 * 47 * 53) checkP3B_13 M S 6 1
private def checkP3B_All : Bool := checkExpCap A2_CAP 3 (11 * 13 * 19 * 31 * 47 * 53) checkP3B_11 1 1 11 3

private lemma shard_p3_bound : checkP3B_All = true := by decide +kernel

private lemma checkP3B_A2_sound
    {A1 S1 p2 a2 fuel a2_lo : ℕ}
    (hp2 : 1 ≤ p2) (ha2_ge : a2_lo ≤ a2)
    (hlt : A1 * p2 ^ a2 < A2_CAP)
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2))
    (hchk : checkP3B_A2 A1 S1 p2 fuel a2_lo = true) :
    S1 * sigmaPE p2 a2 * 235566277 ≤ 2 * (A1 * p2 ^ a2) * 235566276 := by
  have hpow_ge : ∀ k, k ≤ a2 → A1 * p2 ^ k ≤ A1 * p2 ^ a2 := fun k hk =>
    Nat.mul_le_mul_left A1 (Nat.pow_le_pow_right hp2 hk)
  induction fuel generalizing a2_lo with
  | zero =>
    simp only [checkP3B_A2, decide_eq_true_eq] at hchk
    have := hpow_ge a2_lo ha2_ge; omega
  | succ fuel ih =>
    unfold checkP3B_A2 at hchk
    dsimp only at hchk
    have hnot_big : ¬ A2_CAP ≤ A1 * p2 ^ a2_lo := by have := hpow_ge a2_lo ha2_ge; omega
    rw [if_neg hnot_big] at hchk
    set ok := decide (2 * (A1 * p2 ^ a2_lo) ≤ S1 * sigmaPE p2 a2_lo) ||
      decide (S1 * sigmaPE p2 a2_lo * 235566277 ≤ 2 * (A1 * p2 ^ a2_lo) * 235566276)
    have ⟨hok, hnext⟩ : ok = true ∧ checkP3B_A2 A1 S1 p2 fuel (a2_lo + 1) = true := by
      by_cases h1 : ok = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : a2 = a2_lo
    · subst heq
      dsimp only [ok] at hok
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
      rcases hok with h1 | h2
      · omega
      · exact h2
    · exact ih (by omega) hnext

private lemma checkP3B_A1_sound
    {M0 S0 p1 p2 p3 a1 a2 a3 fuel a1_lo : ℕ}
    (ha1_ge : a1_lo ≤ a1) (ha2_pos : 1 ≤ a2)
    (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_lo : 47 ≤ p1) (hp2_lo : 53 ≤ p2) (hp2_hi : p2 ≤ 503) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hlt : M0 * p1 ^ a1 * p2 ^ a2 < A2_CAP)
    (hdef1 : S0 * sigmaPE p1 a1 < 2 * (M0 * p1 ^ a1))
    (hdef2 : S0 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M0 * p1 ^ a1 * p2 ^ a2))
    (hab : 2 * (M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hchk : checkP3B_A1 M0 S0 p1 fuel a1_lo = true) :
    S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * 235566277 ≤ 2 * (M0 * p1 ^ a1 * p2 ^ a2) * 235566276 := by
  have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow (by omega) ha2_pos)
  have hpow_ge : ∀ k, k ≤ a1 → M0 * p1 ^ k * (p1 + 2) ≤ M0 * p1 ^ a1 * p2 ^ a2 := fun k hk =>
    Nat.mul_le_mul (Nat.mul_le_mul_left M0 (Nat.pow_le_pow_right (by omega) hk)) hp2_ge
  induction fuel generalizing a1_lo with
  | zero =>
    simp only [checkP3B_A1, decide_eq_true_eq] at hchk
    have := hpow_ge a1_lo ha1_ge; omega
  | succ fuel ih =>
    unfold checkP3B_A1 at hchk
    dsimp only at hchk
    have hnot_big : ¬ A2_CAP ≤ M0 * p1 ^ a1_lo * (p1 + 2) := by have := hpow_ge a1_lo ha1_ge; omega
    rw [if_neg hnot_big] at hchk
    set A1' := M0 * p1 ^ a1_lo
    set S1' := S0 * sigmaPE p1 a1_lo
    set ok :=
      if 2 * A1' ≤ S1' then true
      else
        let p2_hi := 2 * S1' / (2 * A1' - S1') + 1
        p2List.all (fun p2 =>
          if (decide (p2 ≤ p1) || decide (p2_hi < p2)) = true then true
          else checkP3B_A2 A1' S1' p2 5 1)
    have ⟨hok, hnext⟩ : ok = true ∧ checkP3B_A1 M0 S0 p1 fuel (a1_lo + 1) = true := by
      by_cases h1 : ok = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : a1 = a1_lo
    · subst heq
      dsimp only [ok, A1', S1'] at hok
      have hnot_ab1 : ¬ 2 * (M0 * p1 ^ a1) ≤ S0 * sigmaPE p1 a1 := by omega
      rw [if_neg hnot_ab1] at hok
      have hp2_hi1 : p2 ≤ 2 * (S0 * sigmaPE p1 a1) / (2 * (M0 * p1 ^ a1) - S0 * sigmaPE p1 a1) + 1 :=
        p2_le_of_abundant (by omega) hp23 hdef1 hab
      have hmod2 : (p2 - 53) % 2 = 0 := by rcases hodd2 with ⟨k, hk⟩; omega
      have hp2_mem : p2 ∈ p2List :=
        mem_candsStep2Chunk hp2_lo (by omega) hmod2 (notDiv43_of_prime hp2 (by omega))
      have hchk2 := List.all_eq_true.mp hok p2 hp2_mem
      have hnot_skip : ¬ (decide (p2 ≤ p1) ||
          decide (2 * (S0 * sigmaPE p1 a1) / (2 * (M0 * p1 ^ a1) - S0 * sigmaPE p1 a1) + 1 < p2)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [if_neg hnot_skip] at hchk2
      exact checkP3B_A2_sound (by omega) ha2_pos hlt hdef2 hchk2
    · exact ih (by omega) hnext

private lemma p3_le_235566276
    {e3 e11 e13 e19 e31 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he31 : 1 ≤ e31)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2)
    (hp1_lo : 47 ≤ p1) (hp1_hi : p1 ≤ 115) (hp2_lo : 53 ≤ p2) (hp2_hi : p2 ≤ 503)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hdef0 : sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 <
      2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31))
    (hdef1 : sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 <
      2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1))
    (hdef2 : sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2))
    (hab : 2 * n <
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 ≤ 235566276 := by
  by_contra hgt
  set A2 := 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2
  set S2 := sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
    sigmaPE p1 a1 * sigmaPE p2 a2
  have hp3_ge : 235566277 ≤ p3 := by omega
  have hp3_pow : 235566277 ≤ p3 ^ a3 := le_trans hp3_ge (base_le_pow (by omega) ha3)
  have hA2_lt : A2 < A2_CAP := by
    have hmul : A2 * 235566277 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul_left A2 hp3_pow
    have hcap : LIMIT ≤ A2_CAP * 235566277 := by norm_num [LIMIT, A2_CAP]
    have : A2 * 235566277 < A2_CAP * 235566277 := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have h11 : 11 ≤ 11 ^ e11 := base_le_pow (by omega) he11
  have h13 : 13 ≤ 13 ^ e13 := base_le_pow (by omega) he13
  have h19 : 19 ≤ 19 ^ e19 := base_le_pow (by omega) he19
  have h31 : 31 ≤ 31 ^ e31 := base_le_pow (by omega) he31
  have h1 : 47 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have h2 : 53 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (by omega) ha2)
  have hr31 : 47 * 53 ≤ p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul h1 h2
  have hr19 : 31 * 47 * 53 ≤ 31 ^ e31 * (p1 ^ a1 * p2 ^ a2) := by
    rw [show 31 * 47 * 53 = 31 * (47 * 53) by ring]; exact Nat.mul_le_mul h31 hr31
  have hr13 : 19 * 31 * 47 * 53 ≤ 19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2)) := by
    rw [show 19 * 31 * 47 * 53 = 19 * (31 * 47 * 53) by ring]; exact Nat.mul_le_mul h19 hr19
  have hr11 : 13 * 19 * 31 * 47 * 53 ≤ 13 ^ e13 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2))) := by
    rw [show 13 * 19 * 31 * 47 * 53 = 13 * (19 * 31 * 47 * 53) by ring]; exact Nat.mul_le_mul h13 hr13
  have hr3 : 11 * 13 * 19 * 31 * 47 * 53 ≤
      11 ^ e11 * (13 ^ e13 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2)))) := by
    rw [show 11 * 13 * 19 * 31 * 47 * 53 = 11 * (13 * 19 * 31 * 47 * 53) by ring]
    exact Nat.mul_le_mul h11 hr11
  have hlt3 : 1 * 3 ^ e3 * (11 ^ e11 * (13 ^ e13 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2))))) < A2_CAP := by
    have : 1 * 3 ^ e3 * (11 ^ e11 * (13 ^ e13 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2))))) = A2 := by
      dsimp only [A2]; ring
    omega
  have hc11 := checkExpCap_sound (by norm_num) he3 hr3 hlt3 shard_p3_bound
  have hlt11 : 1 * 3 ^ e3 * 11 ^ e11 * (13 ^ e13 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2)))) < A2_CAP := by
    have : 1 * 3 ^ e3 * 11 ^ e11 * (13 ^ e13 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2)))) = A2 := by
      dsimp only [A2]; ring
    omega
  have hc13 := checkExpCap_sound (by norm_num) he11 hr11 hlt11 hc11
  have hlt13 : 1 * 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2))) < A2_CAP := by
    have : 1 * 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2))) = A2 := by
      dsimp only [A2]; ring
    omega
  have hc19 := checkExpCap_sound (by norm_num) he13 hr13 hlt13 hc13
  have hlt19 : 1 * 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2)) < A2_CAP := by
    have : 1 * 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2)) = A2 := by
      dsimp only [A2]; ring
    omega
  have hc31 := checkExpCap_sound (by norm_num) he19 hr19 hlt19 hc19
  have hlt31 : 1 * 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * (p1 ^ a1 * p2 ^ a2) < A2_CAP := by
    have : 1 * 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * (p1 ^ a1 * p2 ^ a2) = A2 := by
      dsimp only [A2]; ring
    omega
  have hcP1 := checkExpCap_sound (by norm_num) he31 hr31 hlt31 hc31
  simp only [one_mul] at hcP1
  unfold checkP3B_P1 at hcP1
  dsimp only at hcP1
  have hnot_ab0 : ¬ 2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31) ≤
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 := by omega
  rw [if_neg hnot_ab0] at hcP1
  have hab' : 2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rwa [← hn_eq]
  have hp1_hi1 : p1 ≤ 3 * (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31) /
      (2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31) -
        sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31) + 1 :=
    p1_le_of_abundant (by omega) hp12 hp23 hdef0 hab'
  have hmod1 : (p1 - 47) % 2 = 0 := by rcases hodd1 with ⟨k, hk⟩; omega
  have hp1_mem : p1 ∈ p1List :=
    mem_candsStep2Chunk hp1_lo (by omega) hmod1 (notDiv43_of_prime hp1 hp1_lo)
  have hcA1 := List.all_eq_true.mp hcP1 p1 hp1_mem
  have hnot_skip1 : ¬ 3 * (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31) /
      (2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31) -
        sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31) + 1 < p1 := by
    omega
  rw [if_neg hnot_skip1] at hcA1
  have hS2_le : S2 * 235566277 ≤ 2 * A2 * 235566276 :=
    checkP3B_A1_sound ha1 ha2 hp2 hodd2 hp1_lo hp2_lo hp2_hi hp12 hp23 hA2_lt hdef1 hdef2 hab' hcA1
  have hr3_lt := sigmaPE_ratio_lt_of_ge (p := p3) (c := 235566277) (by norm_num) hp3_ge a3
  have hS2_pos : 0 < S2 := by
    have := sigmaPE_pos 3 e3; have := sigmaPE_pos 11 e11; have := sigmaPE_pos 13 e13
    have := sigmaPE_pos 19 e19; have := sigmaPE_pos 31 e31
    have := sigmaPE_pos p1 a1; have := sigmaPE_pos p2 a2
    dsimp only [S2]; positivity
  have h1' : 2 * (A2 * p3 ^ a3) * 235566276 < S2 * sigmaPE p3 a3 * 235566276 := by
    rw [hn_eq] at hab
    exact Nat.mul_lt_mul_of_pos_right hab (by norm_num)
  have h2' : S2 * sigmaPE p3 a3 * 235566276 < S2 * (235566277 * p3 ^ a3) := by
    rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hr3_lt hS2_pos
  have h3' : (2 * A2 * 235566276) * p3 ^ a3 < (S2 * 235566277) * p3 ^ a3 := by
    have ha : 2 * (A2 * p3 ^ a3) * 235566276 = (2 * A2 * 235566276) * p3 ^ a3 := by ring
    have hb : S2 * (235566277 * p3 ^ a3) = (S2 * 235566277) * p3 ^ a3 := by ring
    omega
  have h4' : 2 * A2 * 235566276 < S2 * 235566277 := Nat.lt_of_mul_lt_mul_right h3'
  omega

private lemma not_dvd_73359 {p : ℕ} (hp : p.Prime) (hgt : 20 ≤ p) : ¬ p ∣ 73359 := by
  intro hd
  rcases hp.dvd_mul.mp (show p ∣ 3 ^ 3 * 2717 by simpa using hd) with h27 | h2717
  · have := hp.dvd_of_dvd_pow h27; have := Nat.le_of_dvd (by norm_num) this; omega
  · rcases hp.dvd_mul.mp (show p ∣ 11 * 247 by simpa using h2717) with h11 | h247
    · have := Nat.le_of_dvd (by norm_num) h11; omega
    · rcases hp.dvd_mul.mp (show p ∣ 13 * 19 by simpa using h247) with h13 | h19
      · have := Nat.le_of_dvd (by norm_num) h13; omega
      · have := Nat.le_of_dvd (by norm_num) h19; omega

private lemma delta_le_of_mul_58_73359 {S n U : ℕ}
    (hmul : S * 58 < 2 * 59 * n) (hU : 73359 * U = 61022 * n) :
    S - 2 * n ≤ U := by
  have hdiff : (S - 2 * n) * 58 < 2 * n := by omega
  have hmulU : 73359 * (58 * (S - 2 * n)) < 73359 * (58 * U) := by
    have h1 : 73359 * (58 * (S - 2 * n)) < 73359 * (2 * n) := by nlinarith
    have h2 : 73359 * (2 * n) ≤ 58 * (61022 * n) := by nlinarith
    have h3 : 58 * (61022 * n) = 73359 * (58 * U) := by linarith
    omega
  have hlt : 58 * (S - 2 * n) < 58 * U := Nat.lt_of_mul_lt_mul_left hmulU
  omega

private lemma two_dvd_sigma_of_lt_limit
    {e3 e11 e13 e19 e31 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he31 : 1 ≤ e31)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 47 ≤ p1) (hp2_lo : 53 ≤ p2) (hp3_lo : 59 ≤ p3)
    (hn_eq : n = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) :
    2 ∣ ∑ d ∈ n.divisors, d := by
  have h3o : Odd 3 := ⟨1, by norm_num⟩
  have h11o : Odd 11 := ⟨5, by norm_num⟩
  have h13o : Odd 13 := ⟨6, by norm_num⟩
  have h19o : Odd 19 := ⟨9, by norm_num⟩
  have h31o : Odd 31 := ⟨15, by norm_num⟩
  rw [hsig_eq]
  by_cases ho3 : Odd e3
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (two_dvd_sigmaPE_of_odd h3o ho3) _) _) _) _) _) _) _
  by_cases ho11 : Odd e11
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (two_dvd_sigmaPE_of_odd h11o ho11) _) _) _) _) _) _) _
  by_cases ho13 : Odd e13
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (two_dvd_sigmaPE_of_odd h13o ho13) _) _) _) _) _) _
  by_cases ho19 : Odd e19
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (two_dvd_sigmaPE_of_odd h19o ho19) _) _) _) _) _
  by_cases ho31 : Odd e31
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (two_dvd_sigmaPE_of_odd h31o ho31) _) _) _) _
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
  have h3_ge : 4 ≤ e3 := by have := hev ho3; omega
  have h11_ge : 2 ≤ e11 := by have := hev ho11; omega
  have h13_ge : 2 ≤ e13 := by have := hev ho13; omega
  have h19_ge : 2 ≤ e19 := by have := hev ho19; omega
  have h31_ge : 2 ≤ e31 := by have := hev ho31; omega
  have ha1_ge : 2 ≤ a1 := by have := hev hoa1; omega
  have ha2_ge : 2 ≤ a2 := by have := hev hoa2; omega
  have ha3_ge : 2 ≤ a3 := by have := hev hoa3; omega
  have hp3_sq : 81 ≤ 3 ^ e3 := le_trans (by norm_num : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_right (by norm_num) h3_ge)
  have hp11_sq : 121 ≤ 11 ^ e11 := le_trans (by norm_num : 121 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by norm_num) h11_ge)
  have hp13_sq : 169 ≤ 13 ^ e13 := le_trans (by norm_num : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_right (by norm_num) h13_ge)
  have hp19_sq : 361 ≤ 19 ^ e19 := le_trans (by norm_num : 361 ≤ 19 ^ 2) (Nat.pow_le_pow_right (by norm_num) h19_ge)
  have hp31_sq : 961 ≤ 31 ^ e31 := le_trans (by norm_num : 961 ≤ 31 ^ 2) (Nat.pow_le_pow_right (by norm_num) h31_ge)
  have hpa1_sq : 2209 ≤ p1 ^ a1 :=
    le_trans (by norm_num : 2209 ≤ 47 ^ 2)
      (le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right (by omega) ha1_ge))
  have hpa2_sq : 2809 ≤ p2 ^ a2 :=
    le_trans (by norm_num : 2809 ≤ 53 ^ 2)
      (le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right (by omega) ha2_ge))
  have hpa3_sq : 3481 ≤ p3 ^ a3 :=
    le_trans (by norm_num : 3481 ≤ 59 ^ 2)
      (le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right (by omega) ha3_ge))
  have hmul : 81 * 121 * 169 * 361 * 961 * 2209 * 2809 * 3481 ≤ n := by
    rw [hn_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul hp3_sq hp11_sq) hp13_sq) hp19_sq) hp31_sq) hpa1_sq) hpa2_sq) hpa3_sq
  have hbig : LIMIT ≤ 81 * 121 * 169 * 361 * 961 * 2209 * 2809 * 3481 := by norm_num [LIMIT]
  omega

private lemma delta_in_four_gaps
    {e3 e11 e13 e19 e31 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he31 : 1 ≤ e31)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 47 ≤ p1) (hp1_hi : p1 ≤ 115) (hp2_lo : 53 ≤ p2) (hp2_hi : p2 ≤ 503)
    (hp3_lo : 59 ≤ p3) (hp3_hi : p3 ≤ 235566276)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hn_pos : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) (hnp : ¬ n.Pseudoperfect)
    (hdefA : sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2)) :
    isGapDelta ((∑ d ∈ n.divisors, d) - 2 * n) = true := by
  set k3 := e3 - 3
  set k11 := e11 - 1
  set k13 := e13 - 1
  set k19 := e19 - 1
  have hk_eq : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 =
      73359 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 := by
    have h3 : e3 = 3 + k3 := by omega
    have h11 : e11 = 1 + k11 := by omega
    have h13 : e13 = 1 + k13 := by omega
    have h19 : e19 = 1 + k19 := by omega
    rw [h3, h11, h13, h19, pow_add, pow_add, pow_add, pow_add]; ring
  have h3p : Nat.Prime 3 := by norm_num
  have h11p : Nat.Prime 11 := by norm_num
  have h13p : Nat.Prime 13 := by norm_num
  have h19p : Nat.Prime 19 := by norm_num
  have h31p : Nat.Prime 31 := by norm_num
  have hpow31 : 31 ≤ 31 ^ e31 := base_le_pow (by omega) he31
  have hpow1 : 47 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have hpow2 : 53 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (by omega) ha2)
  have hn_eq' : n = 73359 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 * 31 ^ e31 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_eq, hk_eq]
  -- Lift 1..4: 3^k3, 11^k11, 13^k13, 19^k19
  have hc1 := goodCov_mul_res_pow (by norm_num) h3p (by norm_num : 2717 ∣ 73359)
    (by norm_num : ¬ 3 ∣ 2717) res3_cover base73359_goodCov (by norm_num) k3
  have hU1_ge : 61022 ≤ 61022 * 3 ^ k3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
  have hm1_pos : 0 < 73359 * 3 ^ k3 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  have hc2 := goodCov_mul_res_pow hm1_pos h11p (dvd_mul_of_dvd_left (by norm_num : 6669 ∣ 73359) _)
    (by norm_num : ¬ 11 ∣ 6669) res11_cover hc1 (by omega) k11
  have hU2_ge : 61022 ≤ 61022 * 3 ^ k3 * 11 ^ k11 :=
    le_trans hU1_ge (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))
  have hm2_pos : 0 < 73359 * 3 ^ k3 * 11 ^ k11 := Nat.mul_pos hm1_pos (Nat.pow_pos (by norm_num))
  have hc3 := goodCov_mul_res_pow hm2_pos h13p
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num : 5643 ∣ 73359) _) _)
    (by norm_num : ¬ 13 ∣ 5643) res13_cover hc2 (by omega) k13
  have hU3_ge : 61022 ≤ 61022 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 :=
    le_trans hU2_ge (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))
  have hm3_pos : 0 < 73359 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 :=
    Nat.mul_pos hm2_pos (Nat.pow_pos (by norm_num))
  have hc4 := goodCov_mul_res_pow hm3_pos h19p
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num : 3861 ∣ 73359) _) _) _)
    (by norm_num : ¬ 19 ∣ 3861) res19_cover hc3 (by omega) k19
  have hU4_ge : 61022 ≤ 61022 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 :=
    le_trans hU3_ge (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))
  -- Lift 5: 31^e31
  have hm4_pos : 0 < 73359 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 :=
    Nat.mul_pos hm3_pos (Nat.pow_pos (by norm_num))
  have hnd_base : ∀ {q : ℕ}, q.Prime → 20 ≤ q →
      ¬ q ∣ 73359 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 := by
    intro q hq hqlo hd
    rcases hq.dvd_mul.mp hd with h1 | h19
    · rcases hq.dvd_mul.mp h1 with h2 | h13
      · rcases hq.dvd_mul.mp h2 with h3 | h11
        · rcases hq.dvd_mul.mp h3 with h73359 | h3d
          · exact not_dvd_73359 hq hqlo h73359
          · have := hq.dvd_of_dvd_pow h3d; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hq.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hq.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hq.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc5 := goodCov_mul_prime_pow hm4_pos h31p (hnd_base h31p (by norm_num)) hc4 (by omega) e31
  have hU5_ge : 61022 * 31 ≤ 61022 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 * 31 ^ e31 :=
    Nat.mul_le_mul hU4_ge hpow31
  have hnd_pref : ∀ {q : ℕ}, q.Prime → 47 ≤ q →
      ¬ q ∣ 73359 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 * 31 ^ e31 := by
    intro q hq hqlo hd
    rcases hq.dvd_mul.mp hd with h1 | h31
    · exact hnd_base hq (by omega) h1
    · have := hq.dvd_of_dvd_pow h31; have := Nat.le_of_dvd (by norm_num) this; omega
  -- Lift 6: p1^a1
  have hm5_pos : 0 < 73359 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 * 31 ^ e31 :=
    Nat.mul_pos hm4_pos (Nat.pow_pos (by norm_num))
  have hc6 := goodCov_mul_prime_pow hm5_pos hp1 (hnd_pref hp1 hp1_lo) hc5 (by omega) a1
  have hU6_ge : 61022 * 31 * 47 ≤
      61022 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 * 31 ^ e31 * p1 ^ a1 :=
    Nat.mul_le_mul hU5_ge hpow1
  -- Lift 7: p2^a2
  have hm6_pos : 0 < 73359 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 * 31 ^ e31 * p1 ^ a1 :=
    Nat.mul_pos hm5_pos (Nat.pow_pos hp1.pos)
  have hnd_p2 : ¬ p2 ∣ 73359 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 * 31 ^ e31 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | hp1d
    · exact hnd_pref hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
  have hc7 := goodCov_mul_prime_pow hm6_pos hp2 hnd_p2 hc6 (by omega) a2
  have hU7_ge : 61022 * 31 * 47 * 53 ≤
      61022 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_le_mul hU6_ge hpow2
  -- Lift 8: p3^a3
  have hm7_pos : 0 < 73359 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_pos hm6_pos (Nat.pow_pos hp2.pos)
  have hnd_p3 : ¬ p3 ∣ 73359 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | hp2d
    · rcases hp3.dvd_mul.mp h1 with h2 | hp1d
      · exact hnd_pref hp3 (by omega) h2
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow hp2d; have := Nat.le_of_dvd (by omega) this; omega
  have hc8 := goodCov_mul_prime_pow hm7_pos hp3 hnd_p3 hc7 (by omega) a3
  set U8 := 61022 * 3 ^ k3 * 11 ^ k11 * 13 ^ k13 * 19 ^ k19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hU8_eq : 73359 * U8 = 61022 * n := by
    rw [hn_eq']; dsimp only [U8]; ring
  have hcov_n : GoodCov n.divisors U8 := by simpa [hn_eq'] using hc8
  have hmul_58 : (∑ d ∈ n.divisors, d) * 58 < 2 * 59 * n := by
    have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 59) (by omega) hp3_lo a3
    have hlhs : (∑ d ∈ n.divisors, d) * 58 =
        (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
          sigmaPE p1 a1 * sigmaPE p2 a2) * (sigmaPE p3 a3 * 58) := by
      rw [hsig_eq]; ring
    have hrhs : 2 * 59 * n =
        (2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2)) *
          (59 * p3 ^ a3) := by
      rw [hn_eq]; ring
    rw [hlhs, hrhs]; exact Nat.mul_lt_mul'' hdefA hr3
  have hDelta_le : (∑ d ∈ n.divisors, d) - 2 * n ≤ U8 := delta_le_of_mul_58_73359 hmul_58 hU8_eq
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
    two_dvd_sigma_of_lt_limit he3 he11 he13 he19 he31 ha1 ha2 ha3 hodd1 hodd2 hodd3
      hp1_lo hp2_lo hp3_lo hn_eq hsig_eq hn_lt
  have hmod2 : ((∑ d ∈ n.divisors, d) - 2 * n) % 2 = 0 := by
    rcases h2_sig with ⟨k, hk⟩; omega
  exact isGapDelta_of_isGap_even hgap hmod2

/- ### Part 4: GCD pruning, AM-GM pruning, and balanced kernel shards -/

private def goodGcd (A S : ℕ) : Bool :=
  let g := Nat.gcd A S
  g == 1 || g == 3 || g == 9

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
  have hle : g ≤ 18 := le_trans (Nat.le_of_dvd hΔ_pos hgΔ) (le_18_of_isGapDelta hgap)
  have hmod : Δ % g = 0 := Nat.mod_eq_zero_of_dvd hgΔ
  have hchk : (List.range 19).all (fun x =>
      (List.range 19).all (fun y =>
        !(isGapDelta y && (x % 2 == 1) && (y % x == 0)) || (x == 1 || x == 3 || x == 9))) = true := by
    decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk g (List.mem_range.mpr (by omega)))
    Δ (List.mem_range.mpr (by have := le_18_of_isGapDelta hgap; omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne] at h1
  unfold goodGcd
  rcases h1 with ((h1a | h1b) | h1c) | hres
  · rw [hgap] at h1a; cases h1a
  · omega
  · omega
  · simp only [Bool.or_eq_true]; exact hres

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

private lemma a2_size_bound_of_delta_le18
    {A2 S2 p3 a3 Δ : ℕ}
    (ha3 : 1 ≤ a3) (hdef2 : S2 < 2 * A2) (hΔ : Δ ≤ 18)
    (hsig : S2 * sigmaPE p3 a3 = 2 * (A2 * p3 ^ a3) + Δ)
    (hlt : A2 * p3 ^ a3 < LIMIT) :
    A2 * (S2 - 18) < LIMIT * (2 * A2 - S2) := by
  set D2 := 2 * A2 - S2
  have hD2 : 0 < D2 := by omega
  have hsp : sigmaPE p3 a3 = p3 ^ a3 + sigmaPE p3 (a3 - 1) := sigmaPE_eq_pow_add_pred ha3
  have hpos : 1 ≤ sigmaPE p3 (a3 - 1) := sigmaPE_pos p3 (a3 - 1)
  have hD2p : S2 - 18 ≤ D2 * p3 ^ a3 := by
    rw [hsp, mul_add] at hsig
    have hmul1 : S2 ≤ S2 * sigmaPE p3 (a3 - 1) := Nat.le_mul_of_pos_right S2 hpos
    have hsplit : 2 * (A2 * p3 ^ a3) = D2 * p3 ^ a3 + S2 * p3 ^ a3 := by
      have : 2 * A2 = D2 + S2 := by omega
      nlinarith
    omega
  have h1 : A2 * (S2 - 18) ≤ D2 * (A2 * p3 ^ a3) := by
    calc A2 * (S2 - 18) ≤ A2 * (D2 * p3 ^ a3) := Nat.mul_le_mul_left A2 hD2p
      _ = D2 * (A2 * p3 ^ a3) := by ring
  have h2 : D2 * (A2 * p3 ^ a3) < D2 * LIMIT := Nat.mul_lt_mul_of_pos_left hlt hD2
  have h3 : D2 * LIMIT = LIMIT * D2 := by ring
  omega

private lemma p2_quad_of_a2_bound
    {A1 S1 p2 a2 : ℕ}
    (hp2 : 1 ≤ p2) (ha2 : 1 ≤ a2) (hS1 : 18 < S1) (hdef1 : S1 < 2 * A1)
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2))
    (hb : A1 * p2 ^ a2 * (S1 * sigmaPE p2 a2 - 18) <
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
  have hS2_sub : S1 * p2 * P ≤ S1 * sigmaPE p2 a2 - 18 := by
    have : 18 ≤ S1 * P := by nlinarith
    omega
  have hD2_le : (2 * (A1 * p2 ^ a2) - S1 * sigmaPE p2 a2) + S1 * P ≤ D1 * p2 * P := by
    have hsplit : 2 * A1 = D1 + S1 := by omega
    rw [hpow] at hdef2 ⊢
    have h2A : 2 * (A1 * (p2 * P)) = D1 * p2 * P + S1 * p2 * P := by nlinarith
    omega
  have hlhs : A1 * S1 * p2 * p2 * P ≤ A1 * p2 ^ a2 * (S1 * sigmaPE p2 a2 - 18) := by
    have h1 : A1 * S1 * p2 * p2 * P ≤ A1 * (p2 * P) * (S1 * p2 * P) := by
      have : A1 * (p2 * P) * (S1 * p2 * P) = (A1 * S1 * p2 * p2 * P) * P := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ hP_pos
    have h2 : A1 * (p2 * P) * (S1 * p2 * P) ≤ A1 * (p2 * P) * (S1 * sigmaPE p2 a2 - 18) :=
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

private def checkDelta4 (A2 S2 D2 p2 : ℕ) : Bool :=
  checkDeltaOne A2 S2 D2 p2 2 &&
  checkDeltaOne A2 S2 D2 p2 6 &&
  checkDeltaOne A2 S2 D2 p2 8 &&
  checkDeltaOne A2 S2 D2 p2 18

private def checkA3Loop (A2 S2 D2 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a3 => decide (LIMIT ≤ A2 * (p2 + 2) ^ a3)
  | fuel + 1, a3 =>
    if LIMIT ≤ A2 * (p2 + 2) ^ a3 then true
    else
      let okThis :=
        if a3 == 1 then
          if S2 ≤ D2 * (p2 + 2) then true
          else checkDelta4 A2 S2 D2 p2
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
          if S2 ≤ D2 * (p2 + 1) || LIMIT * D2 ≤ A2 * (S2 - 18) then true
          else checkA3Loop A2 S2 D2 p2 8 1
      if okThis then checkA2Loop A1 S1 p2 fuel (a2 + 1) else false

private def checkA1Loop (M0 S0 p1 : ℕ) : ℕ → ℕ → Bool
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
              if p2 ≤ p1 || p2_hi < p2 then true else checkA2Loop A1 S1 p2 8 1)
      if okThis then checkA1Loop M0 S0 p1 fuel (a1 + 1) else false

private def checkP1All (M0 S0 : ℕ) : Bool :=
  if !goodGcd M0 S0 || 2 * M0 ≤ S0 then true
  else
    let D0 := 2 * M0 - S0
    let p1_hi := 3 * S0 / D0 + 1
    p1List.all (fun p1 => if p1_hi < p1 then true else checkA1Loop M0 S0 p1 8 1)

private def checkE31 (M S : ℕ) : Bool := checkExpCap LIMIT 31 (47 * 53 * 59) checkP1All M S 8 1
private def checkE19 (M S : ℕ) : Bool := checkExpCap LIMIT 19 (31 * 47 * 53 * 59) checkE31 M S 9 1
private def checkE13 (M S : ℕ) : Bool := checkExpCap LIMIT 13 (19 * 31 * 47 * 53 * 59) checkE19 M S 10 1
private def checkE11 (M S : ℕ) : Bool := checkExpCap LIMIT 11 (13 * 19 * 31 * 47 * 53 * 59) checkE13 M S 11 1

private lemma shard_main_3 : checkE11 (3 ^ 3) (sigmaPE 3 3) = true := by decide +kernel
private lemma shard_main_456 :
    (checkE11 (3 ^ 4) (sigmaPE 3 4) &&
     checkE11 (3 ^ 5) (sigmaPE 3 5) &&
     checkE11 (3 ^ 6) (sigmaPE 3 6)) = true := by decide +kernel
private lemma shard_main_7 : checkE11 (3 ^ 7) (sigmaPE 3 7) = true := by decide +kernel
private lemma shard_main_ge8 :
    checkExpCap LIMIT 3 (11 * 13 * 19 * 31 * 47 * 53 * 59) checkE11 1 1 17 8 = true := by decide +kernel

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

private lemma checkDelta4_sound
    {A2 S2 D2 p2 p3 Δ : ℕ}
    (hD2 : 0 < D2) (hp23 : p2 + 2 ≤ p3)
    (hgap : isGapDelta Δ = true)
    (hmain : D2 * p3 = S2 - Δ) (hlt : A2 * p3 < LIMIT)
    (hchk : checkDelta4 A2 S2 D2 p2 = true) :
    False := by
  simp only [checkDelta4, Bool.and_eq_true] at hchk
  simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with ((rfl | rfl) | rfl) | rfl
  · exact checkDeltaOne_sound hD2 hp23 hmain hlt hchk.1.1.1
  · exact checkDeltaOne_sound hD2 hp23 hmain hlt hchk.1.1.2
  · exact checkDeltaOne_sound hD2 hp23 hmain hlt hchk.1.2
  · exact checkDeltaOne_sound hD2 hp23 hmain hlt hchk.2

private lemma checkA3_sound
    {A2 S2 p2 p3 a3 Δ fuel a3_lo : ℕ}
    (ha3_ge : a3_lo ≤ a3) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S2 < 2 * A2) (h18_lt : 18 < S2)
    (hgap : isGapDelta Δ = true)
    (hsig_eq : S2 * sigmaPE p3 a3 = 2 * (A2 * p3 ^ a3) + Δ)
    (hn_lt : A2 * p3 ^ a3 < LIMIT)
    (hchk : checkA3Loop A2 S2 (2 * A2 - S2) p2 fuel a3_lo = true) :
    False := by
  set D2 := 2 * A2 - S2
  have hD2 : 0 < D2 := by omega
  have hΔ_le : Δ ≤ 18 := le_18_of_isGapDelta hgap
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
        else checkDelta4 A2 S2 D2 p2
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
        exact checkDelta4_sound hD2 hp23 hgap hmain hn_lt hok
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
    (h18_lt : 18 < S1 * sigmaPE p2 a2)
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
      else if (decide (S2' ≤ D2' * (p2 + 1)) || decide (LIMIT * D2' ≤ A2' * (S2' - 18))) = true then true
      else checkA3Loop A2' S2' D2' p2 8 1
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
      have hb := a2_size_bound_of_delta_le18 ha3_pos hdef2 (le_18_of_isGapDelta hgap) hsig_eq hn_lt
      have hcond2 : ¬ (decide (S1 * sigmaPE p2 a2 ≤ (2 * (A1 * p2 ^ a2) - S1 * sigmaPE p2 a2) * (p2 + 1)) ||
          decide (LIMIT * (2 * (A1 * p2 ^ a2) - S1 * sigmaPE p2 a2) ≤
            A1 * p2 ^ a2 * (S1 * sigmaPE p2 a2 - 18))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [if_neg hcond2] at hok
      exact checkA3_sound ha3_pos ha3_pos hp2_lo hp23 hdef2 h18_lt hgap hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private lemma checkA1_sound
    {M0 S0 p1 p2 p3 a1 a2 a3 Δ fuel a1_lo : ℕ}
    (ha1_ge : a1_lo ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_lo : 47 ≤ p1) (hp2_lo : 53 ≤ p2) (hp2_hi : p2 ≤ 503) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hM0_pos : 0 < M0) (h18_lt : 18 < S0)
    (hgcd1 : goodGcd (M0 * p1 ^ a1) (S0 * sigmaPE p1 a1) = true)
    (hgcd2 : goodGcd (M0 * p1 ^ a1 * p2 ^ a2) (S0 * sigmaPE p1 a1 * sigmaPE p2 a2) = true)
    (hdef1 : S0 * sigmaPE p1 a1 < 2 * (M0 * p1 ^ a1))
    (hdef2 : S0 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M0 * p1 ^ a1 * p2 ^ a2))
    (hgap : isGapDelta Δ = true)
    (hsig_eq : S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkA1Loop M0 S0 p1 fuel a1_lo = true) :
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
          else checkA2Loop A1' S1' p2 8 1)
    have ⟨hok, hnext⟩ : okThis = true ∧ checkA1Loop M0 S0 p1 fuel (a1_lo + 1) = true := by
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
      have hS1_gt18 : 18 < S1 := by
        have := sigmaPE_pos p1 a1
        have : S0 ≤ S1 := Nat.le_mul_of_pos_right S0 this
        omega
      have hA1_pos : 0 < A1 := Nat.mul_pos hM0_pos (Nat.pow_pos (by omega))
      have hb2 := a2_size_bound_of_delta_le18 ha3_pos hdef2 (le_18_of_isGapDelta hgap) hsig_eq hn_lt
      have hquad := p2_quad_of_a2_bound (by omega) ha2_pos hS1_gt18 hdef1 hdef2 hb2
      have hamgm := amgm_of_p2_quad hA1_pos (by omega) hquad
      have hcond2 : ¬ LIMIT * D1 * D1 ≤ 4 * A1 * S1 * S1 := Nat.not_le_of_gt hamgm
      rw [if_neg hcond2] at hok
      have hΔ_pos : 0 < Δ := by
        simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap; omega
      have hab : 2 * (A1 * p2 ^ a2 * p3 ^ a3) < S1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
      have hp2_hi1 : p2 ≤ 2 * S1 / D1 + 1 := p2_le_of_abundant (by omega) hp23 hdef1 hab
      have hmod2 : (p2 - 53) % 2 = 0 := by rcases hodd2 with ⟨k, hk⟩; omega
      have hp2_mem : p2 ∈ p2List :=
        mem_candsStep2Chunk hp2_lo (by omega) hmod2 (notDiv43_of_prime hp2 (by omega))
      have hchk2 := List.all_eq_true.mp hok p2 hp2_mem
      have hnot_skip : ¬ (decide (p2 ≤ p1) || decide (2 * S1 / D1 + 1 < p2)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [if_neg hnot_skip] at hchk2
      have hS2_gt18 : 18 < S1 * sigmaPE p2 a2 := by
        have := sigmaPE_pos p2 a2
        have : S1 ≤ S1 * sigmaPE p2 a2 := Nat.le_mul_of_pos_right S1 this
        omega
      exact checkA2_sound ha2_pos ha3_pos (by omega) hp23 hgcd2 hdef2 hS2_gt18 hgap hsig_eq hn_lt hchk2
    · exact ih (by omega) hnext

private lemma check_all_sound
    {e3 e11 e13 e19 e31 a1 a2 a3 p1 p2 p3 n Δ : ℕ}
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he31 : 1 ≤ e31)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2)
    (hp1_lo : 47 ≤ p1) (hp1_hi : p1 ≤ 115) (hp2_lo : 53 ≤ p2) (hp2_hi : p2 ≤ 503)
    (hp3_lo : 59 ≤ p3) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hgcd0 : goodGcd (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31)
      (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31) = true)
    (hgcd1 : goodGcd (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1)
      (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1) = true)
    (hgcd2 : goodGcd (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2)
      (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2) = true)
    (hdef0 : sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 <
      2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31))
    (hdef1 : sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 <
      2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1))
    (hdef2 : sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2))
    (hgap : isGapDelta Δ = true)
    (hsigΔ : sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * n + Δ) :
    False := by
  have h11 : 11 ≤ 11 ^ e11 := base_le_pow (by omega) he11
  have h13 : 13 ≤ 13 ^ e13 := base_le_pow (by omega) he13
  have h19 : 19 ≤ 19 ^ e19 := base_le_pow (by omega) he19
  have h31 : 31 ≤ 31 ^ e31 := base_le_pow (by omega) he31
  have h1 : 47 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have h2 : 53 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (by omega) ha2)
  have h3 : 59 ≤ p3 ^ a3 := le_trans hp3_lo (base_le_pow (by omega) ha3)
  have hr31 : 47 * 53 * 59 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hr19 : 31 * 47 * 53 * 59 ≤ 31 ^ e31 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    rw [show 31 * 47 * 53 * 59 = 31 * (47 * 53 * 59) by ring]; exact Nat.mul_le_mul h31 hr31
  have hr13 : 19 * 31 * 47 * 53 * 59 ≤ 19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by
    rw [show 19 * 31 * 47 * 53 * 59 = 19 * (31 * 47 * 53 * 59) by ring]; exact Nat.mul_le_mul h19 hr19
  have hr11 : 13 * 19 * 31 * 47 * 53 * 59 ≤
      13 ^ e13 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))) := by
    rw [show 13 * 19 * 31 * 47 * 53 * 59 = 13 * (19 * 31 * 47 * 53 * 59) by ring]
    exact Nat.mul_le_mul h13 hr13
  have hr3 : 11 * 13 * 19 * 31 * 47 * 53 * 59 ≤
      11 ^ e11 * (13 ^ e13 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))) := by
    rw [show 11 * 13 * 19 * 31 * 47 * 53 * 59 = 11 * (13 * 19 * 31 * 47 * 53 * 59) by ring]
    exact Nat.mul_le_mul h11 hr11
  have hlt3 : 1 * 3 ^ e3 * (11 ^ e11 * (13 ^ e13 * (19 ^ e19 * (31 ^ e31 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))))) < LIMIT := by
    have : 1 * 3 ^ e3 * (11 ^ e11 * (13 ^ e13 * (19 ^ e19 * (31 ^ e31 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))))) = n := by rw [hn_eq]; ring
    omega
  have hc11 : checkE11 (3 ^ e3) (sigmaPE 3 e3) = true := by
    by_cases h3 : e3 = 3
    · subst h3; exact shard_main_3
    · by_cases h4 : e3 = 4
      · subst h4; exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp shard_main_456).1).1
      · by_cases h5 : e3 = 5
        · subst h5; exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp shard_main_456).1).2
        · by_cases h6 : e3 = 6
          · subst h6; exact ((Bool.and_eq_true _ _).mp shard_main_456).2
          · by_cases h7 : e3 = 7
            · subst h7; exact shard_main_7
            · have h8 : 8 ≤ e3 := by omega
              simpa [one_mul] using checkExpCap_sound (by norm_num) h8 hr3 hlt3 shard_main_ge8
  have hlt11 : 3 ^ e3 * 11 ^ e11 * (13 ^ e13 * (19 ^ e19 * (31 ^ e31 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))) < LIMIT := by
    have : 3 ^ e3 * 11 ^ e11 * (13 ^ e13 * (19 ^ e19 * (31 ^ e31 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))) = n := by rw [hn_eq]; ring
    omega
  have hc13 := checkExpCap_sound (by norm_num) he11 hr11 hlt11 hc11
  have hlt13 : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * (19 ^ e19 * (31 ^ e31 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))) < LIMIT := by
    have : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * (19 ^ e19 * (31 ^ e31 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))) = n := by rw [hn_eq]; ring
    omega
  have hc19 := checkExpCap_sound (by norm_num) he13 hr13 hlt13 hc13
  have hlt19 : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * (31 ^ e31 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) < LIMIT := by
    have : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * (31 ^ e31 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) = n := by rw [hn_eq]; ring
    omega
  have hc31 := checkExpCap_sound (by norm_num) he19 hr19 hlt19 hc19
  have hlt31 : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < LIMIT := by
    have : 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) = n := by rw [hn_eq]; ring
    omega
  have hchkP1 := checkExpCap_sound (by norm_num) he31 hr31 hlt31 hc31
  set M0 := 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31
  set S0 := sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31
  set D0 := 2 * M0 - S0
  unfold checkP1All at hchkP1
  dsimp only at hchkP1
  have hcond0 : ¬ (!goodGcd M0 S0 || decide (2 * M0 ≤ S0)) = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hgcd0]
    rintro (h | h)
    · cases h
    · omega
  rw [if_neg hcond0] at hchkP1
  have hΔ_pos : 0 < Δ := by
    simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap; omega
  rw [hn_eq] at hsigΔ hn_lt
  have hab : 2 * (M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
  have hp1_hi1 : p1 ≤ 3 * S0 / D0 + 1 := p1_le_of_abundant (by omega) hp12 hp23 hdef0 hab
  have hmod1 : (p1 - 47) % 2 = 0 := by rcases hodd1 with ⟨k, hk⟩; omega
  have hp1_mem : p1 ∈ p1List :=
    mem_candsStep2Chunk hp1_lo (by omega) hmod1 (notDiv43_of_prime hp1 hp1_lo)
  have hchkA1 := List.all_eq_true.mp hchkP1 p1 hp1_mem
  have hnot_skip : ¬ 3 * S0 / D0 + 1 < p1 := by omega
  rw [if_neg hnot_skip] at hchkA1
  have hM0_pos : 0 < M0 := by positivity
  have hS0_gt18 : 18 < S0 := by
    have hs3 : 27 ≤ sigmaPE 3 e3 := le_trans (by norm_num : 27 ≤ 3 ^ 3)
      (le_trans (Nat.pow_le_pow_right (by norm_num) he3) (sigmaPE_ge_pow 3 e3))
    have hp11 := sigmaPE_pos 11 e11
    have hp13 := sigmaPE_pos 13 e13
    have hp19 := sigmaPE_pos 19 e19
    have hp31 := sigmaPE_pos 31 e31
    have hm : 27 * 1 * 1 * 1 * 1 ≤ S0 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hs3 hp11) hp13) hp19) hp31
    omega
  exact checkA1_sound ha1 ha2 ha3 hp2 hodd2 hp1_lo hp2_lo hp2_hi hp12 hp23 hM0_pos hS0_gt18
    hgcd1 hgcd2 hdef1 hdef2 hgap hsigΔ hn_lt hchkA1

/- ### Part 5: Master theorem assembly -/

private lemma coprime_of_prime_gt {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    Nat.Coprime m p :=
  (hp.coprime_iff_not_dvd.mpr hnd).symm

private lemma main_contra
    {e3 e11 e13 e19 e31 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he31 : 1 ≤ e31)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hcut : 45 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  have hp1_lo : 47 ≤ p1 := p1_ge_47 hp1 hodd1 hcut
  have hp2_lo : 53 ≤ p2 := p2_ge_53 hp1_lo hp12 hp2 hodd2
  have hp3_lo : 59 ≤ p3 := p3_ge_59 hp2_lo hp23 hp3 hodd3
  have h3p : Nat.Prime 3 := by norm_num
  have h11p : Nat.Prime 11 := by norm_num
  have h13p : Nat.Prime 13 := by norm_num
  have h19p : Nat.Prime 19 := by norm_num
  have h31p : Nat.Prime 31 := by norm_num
  have hnd11 : ¬ 11 ∣ 3 ^ e3 := by
    intro hd; have := h11p.dvd_of_dvd_pow hd; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop11 : Nat.Coprime (3 ^ e3) (11 ^ e11) :=
    (coprime_of_prime_gt h11p hnd11).pow_right e11
  have hnd13 : ¬ 13 ∣ 3 ^ e3 * 11 ^ e11 := by
    intro hd
    rcases h13p.dvd_mul.mp hd with h3 | h11
    · have := h13p.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h13p.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop13 : Nat.Coprime (3 ^ e3 * 11 ^ e11) (13 ^ e13) :=
    (coprime_of_prime_gt h13p hnd13).pow_right e13
  have hnd19 : ¬ 19 ∣ 3 ^ e3 * 11 ^ e11 * 13 ^ e13 := by
    intro hd
    rcases h19p.dvd_mul.mp hd with h1 | h13
    · rcases h19p.dvd_mul.mp h1 with h3 | h11
      · have := h19p.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h19p.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h19p.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop19 : Nat.Coprime (3 ^ e3 * 11 ^ e11 * 13 ^ e13) (19 ^ e19) :=
    (coprime_of_prime_gt h19p hnd19).pow_right e19
  have hnd31 : ¬ 31 ∣ 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 := by
    intro hd
    rcases h31p.dvd_mul.mp hd with h1 | h19
    · rcases h31p.dvd_mul.mp h1 with h2 | h13
      · rcases h31p.dvd_mul.mp h2 with h3 | h11
        · have := h31p.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := h31p.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h31p.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h31p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop31 : Nat.Coprime (3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19) (31 ^ e31) :=
    (coprime_of_prime_gt h31p hnd31).pow_right e31
  set A0 := 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31
  have hnd_pref : ∀ {q : ℕ}, q.Prime → 47 ≤ q → ¬ q ∣ A0 := by
    intro q hq hqlo hd
    rcases hq.dvd_mul.mp hd with h1 | h31
    · rcases hq.dvd_mul.mp h1 with h2 | h19
      · rcases hq.dvd_mul.mp h2 with h3 | h13
        · rcases hq.dvd_mul.mp h3 with h4 | h11
          · have := hq.dvd_of_dvd_pow h4; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := hq.dvd_of_dvd_pow h11; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hq.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hq.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hq.dvd_of_dvd_pow h31; have := Nat.le_of_dvd (by norm_num) this; omega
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
  have hsig0 : ∑ d ∈ A0.divisors, d =
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 := by
    dsimp only [A0]
    rw [sum_divisors_mul_coprime hcop31, sum_divisors_mul_coprime hcop19,
      sum_divisors_mul_coprime hcop13, sum_divisors_mul_coprime hcop11,
      sum_divisors_prime_pow_eq_sigmaPE h3p e3,
      sum_divisors_prime_pow_eq_sigmaPE h11p e11,
      sum_divisors_prime_pow_eq_sigmaPE h13p e13,
      sum_divisors_prime_pow_eq_sigmaPE h19p e19,
      sum_divisors_prime_pow_eq_sigmaPE h31p e31]
  have hsig1 : ∑ d ∈ (A0 * p1 ^ a1).divisors, d =
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
      sigmaPE p1 a1 := by
    rw [sum_divisors_mul_coprime hcop1, hsig0, sum_divisors_prime_pow_eq_sigmaPE hp1 a1]
  have hsig2 : ∑ d ∈ (A0 * p1 ^ a1 * p2 ^ a2).divisors, d =
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 := by
    rw [sum_divisors_mul_coprime hcop2, hsig1, sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hn_eq, sum_divisors_mul_coprime hcop3t, hsig2, sum_divisors_prime_pow_eq_sigmaPE hp3 a3]
  have hA0_pos : 0 < A0 := by positivity
  have hp1_pow_gt1 : 1 < p1 ^ a1 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha1)
  have hp2_pow_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha2)
  have hp3_pow_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
  have hn_pos : 0 < n := by rw [hn_eq]; positivity
  have hA0_mem : A0 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; ring⟩, ?_⟩
    have hgt : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      lt_of_lt_of_le (lt_of_lt_of_le hp1_pow_gt1 (Nat.le_mul_of_pos_right _ (by omega)))
        (Nat.le_mul_of_pos_right _ (by omega))
    have hn0 : n = A0 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
    rw [hn0]
    calc A0 = A0 * 1 := (mul_one A0).symm
      _ < A0 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_left hgt hA0_pos
  have hdef0 : sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 <
      2 * A0 := by
    have := deficient_iff_sum_divisors hA0_pos (hdef A0 hA0_mem)
    rw [hsig0] at this; exact this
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
  have hdef1 : sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
      sigmaPE p1 a1 < 2 * (A0 * p1 ^ a1) := by
    have := deficient_iff_sum_divisors hA1_pos (hdef (A0 * p1 ^ a1) hA1_mem)
    rw [hsig1] at this; exact this
  have hA2_pos : 0 < A0 * p1 ^ a1 * p2 ^ a2 := by positivity
  have hA2_mem : A0 * p1 ^ a1 * p2 ^ a2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p3 ^ a3, hn_eq⟩, ?_⟩
    rw [hn_eq]
    calc A0 * p1 ^ a1 * p2 ^ a2 = A0 * p1 ^ a1 * p2 ^ a2 * 1 := (mul_one _).symm
      _ < A0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_lt_mul_of_pos_left hp3_pow_gt1 hA2_pos
  have hdef2 : sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (A0 * p1 ^ a1 * p2 ^ a2) := by
    have := deficient_iff_sum_divisors hA2_pos (hdef (A0 * p1 ^ a1 * p2 ^ a2) hA2_mem)
    rw [hsig2] at this; exact this
  have hab : 2 * n < ∑ d ∈ n.divisors, d := abundant_iff_sum_divisors hn_pos hw.1
  have hp1_hi : p1 ≤ 115 := p1_le_115 hodd1 hp12 hp23 hn_eq hsig_eq hab
  have hp2_hi : p2 ≤ 503 := p2_le_503 hodd2 hp1_lo hp23 hn_eq hsig_eq hab
  have hab_s : 2 * n <
      sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rwa [← hsig_eq]
  have hp3_hi : p3 ≤ 235566276 :=
    p3_le_235566276 he3 he11 he13 he19 he31 ha1 ha2 ha3 hp1 hp2 hodd1 hodd2
      hp1_lo hp1_hi hp2_lo hp2_hi hp12 hp23 hn_eq hn_lt hdef0 hdef1 hdef2 hab_s
  have hgap : isGapDelta ((∑ d ∈ n.divisors, d) - 2 * n) = true :=
    delta_in_four_gaps he3 he11 he13 he19 he31 ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
      hp1_lo hp1_hi hp2_lo hp2_hi hp3_lo hp3_hi hp12 hp23 hn_eq hsig_eq hn_lt hn_pos hab hw.2 hdef2
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hsigΔ : sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * n + Δ := by
    rw [← hsig_eq]; omega
  have hodd_n : Odd n := by
    rw [hn_eq]
    have h3o : Odd 3 := ⟨1, by norm_num⟩
    have h11o : Odd 11 := ⟨5, by norm_num⟩
    have h13o : Odd 13 := ⟨6, by norm_num⟩
    have h19o : Odd 19 := ⟨9, by norm_num⟩
    have h31o : Odd 31 := ⟨15, by norm_num⟩
    exact ((((((h3o.pow.mul h11o.pow).mul h13o.pow).mul h19o.pow).mul h31o.pow).mul
      hodd1.pow).mul hodd2.pow).mul hodd3.pow
  have hgcd0 : goodGcd A0
      (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31) = true :=
    goodGcd_of_dvd ⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; ring⟩
      ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩ hodd_n hsigΔ hgap
  have hgcd1 : goodGcd (A0 * p1 ^ a1)
      (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1) = true :=
    goodGcd_of_dvd ⟨p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; ring⟩
      ⟨sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩ hodd_n hsigΔ hgap
  have hgcd2 : goodGcd (A0 * p1 ^ a1 * p2 ^ a2)
      (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2) = true :=
    goodGcd_of_dvd ⟨p3 ^ a3, hn_eq⟩ ⟨sigmaPE p3 a3, rfl⟩ hodd_n hsigΔ hgap
  exact check_all_sound he3 he11 he13 he19 he31 ha1 ha2 ha3 hp1 hp2 hodd1 hodd2
    hp1_lo hp1_hi hp2_lo hp2_hi hp3_lo hp12 hp23 hn_eq hn_lt
    hgcd0 hgcd1 hgcd2 hdef0 hdef1 hdef2 hgap hsigΔ

end Erdos470Cutoff45H1_27_11_13_19_31

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p11, e11⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p13, e13⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p19, e19⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p31, e31⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  cases hxs with | cons hx3 h1 =>
  cases h1 with | cons hx11 h2 =>
  cases h2 with | cons hx13 h3 =>
  cases h3 with | cons hx19 h4 =>
  cases h4 with | cons hx31 _ =>
  rcases hx3 with ⟨_, rfl, h3e, _⟩
  rcases hx11 with ⟨_, rfl, h11e, _⟩
  rcases hx13 with ⟨_, rfl, h13e, _⟩
  rcases hx19 with ⟨_, rfl, h19e, _⟩
  rcases hx31 with ⟨_, rfl, h31e, _⟩
  dsimp only at h3e h11e h13e h19e h31e
  rcases ys with _ | ⟨⟨y1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y3, a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3, hodd3, ha3, _⟩
  have hn_eq : n = 3 ^ e3 * 11 ^ e11 * 13 ^ e13 * 19 ^ e19 * 31 ^ e31 * y1 ^ a1 * y2 ^ a2 * y3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  exact Erdos470Cutoff45H1_27_11_13_19_31.main_contra h3e h11e h13e h19e h31e ha1 ha2 ha3
    hp1 hp2 hp3 hodd1 hodd2 hodd3 hp1_lo hp12 hp23 hn_eq hn_lt hw hdef
