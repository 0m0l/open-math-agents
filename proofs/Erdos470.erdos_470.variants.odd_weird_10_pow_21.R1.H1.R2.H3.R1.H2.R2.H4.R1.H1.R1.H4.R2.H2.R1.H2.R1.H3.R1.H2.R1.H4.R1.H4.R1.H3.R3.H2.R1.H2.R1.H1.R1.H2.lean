import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3_H2_R1_H2_R1_H1_R1

/-!
# Cutoff-39 Closure for `[(3,5,true),(5,2,false),(23,1,false),(37,1,false)]` + 3 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3_H2_R1_H2_R1_H1_R1.H2`:
`closes [(3,5,true),(5,2,false),(23,1,false),(37,1,false)] 39 3 (10 ^ 21)`.

## Proof structure
1. **Minimal-prefix deficiency lower bound (`p1_ge_213`) and size upper bounds:**
   - Monotonicity of `σ(p^e) / p^e` and proper-divisor deficiency of `M0 * p1^a1` yield
     `10291008 * (p1 + 1) < 10339650 * p1`, hence `212 ≤ p1`. Since `p1` is odd, `213 ≤ p1`, `215 ≤ p2`, `217 ≤ p3`.
   - `n < 10^21` with minimal prefix `243 * 25 * 23 * 37 = 5169825` then gives
     `p1 ≤ 57832`, `p2 ≤ 952954`, and `p3 ≤ 4223826730`.
2. **Unconditional reduction to `Δ = σ(n) - 2 * n ∈ {2, 22}` and `¬ 3 ∣ σ(n)`:**
   - `base6075_goodCov` covers `[0, 5186]` in `(6075).divisors` (`6075 = 3^5 * 5^2`) outside the four gaps
     `{2, 7, 11, 22}` (certified via 8-element `seed8List` up to `107` plus 9-element `extra9List` chain).
   - Lifting via `goodCov_mul_res_pow` across `5^(e5 - 2)` (using `243.divisors`, `B = 12`), then via
     `goodCov_mul_prime_pow` (`24 * p + 21 ≤ U`) across `23^e23`, `37^e37`, `p1^a1`, `p2^a2`, `p3^a3`
     yields `GoodCov n.divisors U6` with `6075 * U6 = 5186 * n`.
   - Proper-divisor deficiency of `n / p3^a3` and `217 ≤ p3` give `σ(n) * 216 < 2 * 217 * n`, hence
     `Δ = σ(n) - 2 * n ≤ U6`, forcing `isGap Δ = true`.
   - Since `4 ∣ 364 = σ(3^5) ∣ σ(n)` and `Odd n`, `Δ % 4 = 2`, narrowing `Δ` to `{2, 22}`.
   - Since `3 ∣ n` and `Δ % 3 ≠ 0` for `Δ ∈ {2, 22}`, we obtain `¬ 3 ∣ σ(n)`, so `sigmaPE q e % 3 ≠ 0`
     for every prime-power factor `q^e` of `n` (automatically eliminating all odd `e5`, odd `e23`, `e37 ≡ 2 (mod 3)`,
     and every tail prime `q ≡ 2 (mod 3)` at odd exponent).
3. **AM-GM discriminant pruning and kernel-verified finite elimination (`Δ ∈ {2, 22}`):**
   - Only four deficient prefixes survive `¬ 3 ∣ σ(n)` and `n < 10^21`: `(e5, e23, e37) ∈ {(2,2,1), (2,2,3), (2,2,4), (2,4,1)}`.
   - Dynamic `p1 ∈ [S0 / D0 + 1, 3 * S0 / D0 + 1]`, pure-`ℕ` quadratic + AM-GM discriminant pruning
     (`4 * A1 * S1^2 < LIMIT * D1^2`), logarithmic-depth `checkOddRange`, and exact `p3` elimination
     close every remaining case across four fast `decide +kernel` shards.

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining parent reduction blob `cc2f359fd2c11dc4e784505c85b8f01f1734692b`.
- Adapts the `GoodCov` / residue-table lifting, pure-`ℕ` `sigmaPE` / AM-GM discriminant pruning, and
  logarithmic-depth `checkOddRange` certificate framework from `@bdolan02`'s accepted base-`3591` cutoff-75 H2
  and base-`3705` cutoff-69 H2 closures, rebuilt here for base `6075 = 3^5 * 5^2` with `¬ 3 ∣ σ(n)` pruning.
- Proof formalization of `H2`: `@bdolan02`.
-/

namespace Erdos470Cutoff39H2_243_5_23_37

private def LIMIT : ℕ := 10 ^ 21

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

/- ### Part 2: Subset-sum coverage `GoodCov` from `6075 = 3^5 * 5^2` and lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 7 || s == 11 || s == 22

private lemma isGap_false_of_ge23 {s : ℕ} (hs : 23 ≤ s) : isGap s = false := by
  simp only [isGap, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

private def isGapDelta (s : ℕ) : Bool :=
  s == 2 || s == 22

private lemma isGapDelta_of_isGap_mod4 {s : ℕ} (hgap : isGap s = true) (hmod : s % 4 = 2) :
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

private def seed8List : List ℕ := [1, 3, 5, 9, 15, 25, 27, 45]

private def extra9List : List ℕ := [75, 81, 135, 225, 243, 405, 675, 1215, 2025]

private lemma seed8_goodCov : GoodCov seed8List.toFinset 107 := by
  have hchk : (List.range 108).all
      (fun s => isGap s || canMake seed8List s) = true := by
    decide +kernel
  have hnd : seed8List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 108 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hU : 107 ≤ U) (hd_not : d ∉ D) (hd_le : d ≤ U - 22) :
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
    (hcov : GoodCov D U) (hU : 107 ≤ U) (hnd : ds.Nodup)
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

private lemma base6075_goodCov : GoodCov (6075 : ℕ).divisors 5186 := by
  have hchk : checkInsertChain 107 extra9List = true := by decide
  have hnd : extra9List.Nodup := by decide
  have hdisj : ∀ d ∈ extra9List, d ∉ seed8List.toFinset := by decide
  have hsum : 107 + extra9List.sum = 5186 := by decide
  have hcov := goodCov_chain seed8_goodCov (le_refl 107) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed8List.toFinset ∪ extra9List.toFinset ⊆ (6075 : ℕ).divisors := by
    have hall : (seed8List ++ extra9List).all (fun d => decide (6075 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed8List ++ extra9List := by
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

private lemma goodCov_mul_res_pow {m r U p B : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hr_dvd : r ∣ m) (hnd : ¬ p ∣ r)
    (hres : ∀ j < p, ∃ s ≤ B, s % p = j ∧ HasSum r.divisors s)
    (hcov : GoodCov m.divisors U) (hstep : 23 * p + B ≤ U) (e : ℕ) :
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
      have hsub_ge : 23 * p ≤ s - t := by omega
      have hq_lo : 23 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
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
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge23 hq_lo)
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

private def res5Tbl : List (List ℕ) :=
  [[], [1], [3, 9], [3], [1, 3]]

private lemma res5_cover :
    ∀ j < 5, ∃ s ≤ 12, s % 5 = j ∧ HasSum (243 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 243 5 12 res5Tbl = true)

/- ### Part 3: Minimal-prefix lower bound `213 ≤ p1` and reduction to `Δ ∈ {2, 22}` -/

private lemma p1_ge_213
    {e5 e23 e37 a1 p1 : ℕ}
    (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (he37 : 1 ≤ e37) (ha1 : 1 ≤ a1)
    (hp1 : p1.Prime) (hodd1 : Odd p1)
    (hdef1 : 364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1 <
      2 * (243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1)) :
    213 ≤ p1 := by
  have h5 : 31 * 5 ^ e5 ≤ sigmaPE 5 e5 * 25 := by
    have := sigmaPE_ratio_mono (p := 5) (by norm_num) he5
    have hs : sigmaPE 5 2 = 31 := by decide
    have hp : 5 ^ 2 = 25 := by norm_num
    rw [hs, hp] at this; exact this
  have h23 : 24 * 23 ^ e23 ≤ sigmaPE 23 e23 * 23 := by
    have := sigmaPE_ratio_mono (p := 23) (by norm_num) he23
    have hs : sigmaPE 23 1 = 24 := by decide
    rw [hs, pow_one] at this; exact this
  have h37 : 38 * 37 ^ e37 ≤ sigmaPE 37 e37 * 37 := by
    have := sigmaPE_ratio_mono (p := 37) (by norm_num) he37
    have hs : sigmaPE 37 1 = 38 := by decide
    rw [hs, pow_one] at this; exact this
  have hp1r : (p1 + 1) * p1 ^ a1 ≤ sigmaPE p1 a1 * p1 := by
    have := sigmaPE_ratio_mono hp1.one_lt ha1
    have hs : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE, add_comm]
    rw [hs, pow_one] at this; exact this
  set Q := 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1
  have hm1 := Nat.mul_le_mul h5 h23
  have hm2 := Nat.mul_le_mul hm1 h37
  have hm3 := Nat.mul_le_mul hm2 hp1r
  have hm4 : 364 * ((31 * 5 ^ e5) * (24 * 23 ^ e23) * (38 * 37 ^ e37) * ((p1 + 1) * p1 ^ a1)) ≤
      364 * ((sigmaPE 5 e5 * 25) * (sigmaPE 23 e23 * 23) * (sigmaPE 37 e37 * 37) *
        (sigmaPE p1 a1 * p1)) :=
    Nat.mul_le_mul_left 364 hm3
  have hlhs_eq : 364 * ((31 * 5 ^ e5) * (24 * 23 ^ e23) * (38 * 37 ^ e37) * ((p1 + 1) * p1 ^ a1)) =
      (10291008 * (p1 + 1)) * Q := by dsimp only [Q]; ring
  have hrhs_eq : 364 * ((sigmaPE 5 e5 * 25) * (sigmaPE 23 e23 * 23) * (sigmaPE 37 e37 * 37) *
        (sigmaPE p1 a1 * p1)) =
      (364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1) * (25 * 23 * 37 * p1) := by
    ring
  have hmul_pos : 0 < 25 * 23 * 37 * p1 := Nat.mul_pos (by norm_num) hp1.pos
  have hlt1 : (364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1) *
        (25 * 23 * 37 * p1) <
      (2 * (243 * Q)) * (25 * 23 * 37 * p1) :=
    Nat.mul_lt_mul_of_pos_right (by simpa [Q, mul_assoc] using hdef1) hmul_pos
  have hlt2 : (10291008 * (p1 + 1)) * Q < (10339650 * p1) * Q := by
    have hq_eq : (2 * (243 * Q)) * (25 * 23 * 37 * p1) = (10339650 * p1) * Q := by ring
    rw [hlhs_eq, hrhs_eq] at hm4
    omega
  have hlt3 : 10291008 * (p1 + 1) < 10339650 * p1 := Nat.lt_of_mul_lt_mul_right hlt2
  rcases hodd1 with ⟨k, rfl⟩
  omega

private lemma not_dvd_6075 {p : ℕ} (hp : p.Prime) (hgt : 6 ≤ p) : ¬ p ∣ 6075 := by
  intro hd
  rcases hp.dvd_mul.mp (show p ∣ 3 ^ 5 * 5 ^ 2 by simpa using hd) with h3 | h5
  · have := hp.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
  · have := hp.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega

private lemma delta_le_of_mul_216_6075 {S n U : ℕ}
    (hmul : S * 216 < 2 * 217 * n) (hU : 6075 * U = 5186 * n) :
    S - 2 * n ≤ U := by
  have hdiff : (S - 2 * n) * 216 < 2 * n := by omega
  have hmulU : 6075 * (216 * (S - 2 * n)) < 6075 * (216 * U) := by
    have h1 : 6075 * (216 * (S - 2 * n)) < 6075 * (2 * n) := by nlinarith
    have h2 : 6075 * (2 * n) ≤ 216 * (5186 * n) := by nlinarith
    have h3 : 216 * (5186 * n) = 6075 * (216 * U) := by linarith
    omega
  have hlt : 216 * (S - 2 * n) < 216 * U := Nat.lt_of_mul_lt_mul_left hmulU
  omega

private lemma delta_mod4_eq_two {S n : ℕ} (hab : 2 * n < S)
    (h4 : 4 ∣ S) (hodd : Odd n) :
    (S - 2 * n) % 4 = 2 := by
  rcases h4 with ⟨a, ha⟩
  rcases hodd with ⟨b, hb⟩
  omega

private lemma delta_in_two_gaps
    {e5 e23 e37 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (he37 : 1 ≤ e37)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 213 ≤ p1) (hp2_lo : 215 ≤ p2) (hp3_lo : 217 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hn_pos : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) (hnp : ¬ n.Pseudoperfect)
    (hdefA : 364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 *
        sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2)) :
    isGapDelta ((∑ d ∈ n.divisors, d) - 2 * n) = true := by
  set k5 := e5 - 2
  have hk_eq : 243 * 5 ^ e5 = 6075 * 5 ^ k5 := by
    have h5 : e5 = 2 + k5 := by omega
    rw [h5, pow_add]; ring
  have h5p : Nat.Prime 5 := by norm_num
  have h23p : Nat.Prime 23 := by norm_num
  have h37p : Nat.Prime 37 := by norm_num
  have hpow5 : 1 ≤ 5 ^ k5 := Nat.one_le_pow k5 5 (by norm_num)
  have hpow23 : 23 ≤ 23 ^ e23 := base_le_pow (by omega) he23
  have hpow37 : 37 ≤ 37 ^ e37 := base_le_pow (by omega) he37
  have hpow1 : 213 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have hpow2 : 215 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (by omega) ha2)
  have hpow3t : 217 ≤ p3 ^ a3 := le_trans hp3_lo (base_le_pow (by omega) ha3)
  have hn_eq' : n = 6075 * 5 ^ k5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_eq, hk_eq]
  have hp1_hi : p1 ≤ 57832 := by
    by_contra hgt
    have h1 : 57833 ≤ p1 ^ a1 := le_trans (by omega) (base_le_pow (by omega) ha1)
    have h2 : 57833 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
    have h3 : 57833 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
    have hmul : 6075 * 1 * 23 * 37 * 57833 * 57833 * 57833 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpow5) hpow23) hpow37) h1) h2) h3
    have hbig : LIMIT ≤ 6075 * 1 * 23 * 37 * 57833 * 57833 * 57833 := by norm_num [LIMIT]
    omega
  have hp2_hi : p2 ≤ 952954 := by
    by_contra hgt
    have h2 : 952955 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
    have h3 : 952955 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
    have hmul : 6075 * 1 * 23 * 37 * 213 * 952955 * 952955 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpow5) hpow23) hpow37) hpow1) h2) h3
    have hbig : LIMIT ≤ 6075 * 1 * 23 * 37 * 213 * 952955 * 952955 := by norm_num [LIMIT]
    omega
  have hp3_hi : p3 ≤ 4223826730 := by
    by_contra hgt
    have h3 : 4223826731 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
    have hmul : 6075 * 1 * 23 * 37 * 213 * 215 * 4223826731 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpow5) hpow23) hpow37) hpow1) hpow2) h3
    have hbig : LIMIT ≤ 6075 * 1 * 23 * 37 * 213 * 215 * 4223826731 := by norm_num [LIMIT]
    omega
  -- Lift 1: 5^k5
  have hc1 := goodCov_mul_res_pow (by norm_num) h5p (by norm_num : 243 ∣ 6075)
    (by norm_num : ¬ 5 ∣ 243) res5_cover base6075_goodCov (by norm_num) k5
  have hU1_ge : 5186 ≤ 5186 * 5 ^ k5 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
  -- Lift 2: 23^e23
  have hm1_pos : 0 < 6075 * 5 ^ k5 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  have hnd23 : ¬ 23 ∣ 6075 * 5 ^ k5 := by
    intro hd
    rcases h23p.dvd_mul.mp hd with h6075 | h5
    · exact not_dvd_6075 h23p (by norm_num) h6075
    · have := h23p.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc2 := goodCov_mul_prime_pow hm1_pos h23p hnd23 hc1 (by omega) e23
  have hU2_ge : 5186 * 23 ≤ 5186 * 5 ^ k5 * 23 ^ e23 := Nat.mul_le_mul hU1_ge hpow23
  -- Lift 3: 37^e37
  have hm2_pos : 0 < 6075 * 5 ^ k5 * 23 ^ e23 := Nat.mul_pos hm1_pos (Nat.pow_pos (by norm_num))
  have hnd37 : ¬ 37 ∣ 6075 * 5 ^ k5 * 23 ^ e23 := by
    intro hd
    rcases h37p.dvd_mul.mp hd with h1 | h23
    · rcases h37p.dvd_mul.mp h1 with h6075 | h5
      · exact not_dvd_6075 h37p (by norm_num) h6075
      · have := h37p.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h37p.dvd_of_dvd_pow h23; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc3 := goodCov_mul_prime_pow hm2_pos h37p hnd37 hc2 (by omega) e37
  have hU3_ge : 5186 * 23 * 37 ≤ 5186 * 5 ^ k5 * 23 ^ e23 * 37 ^ e37 :=
    Nat.mul_le_mul hU2_ge hpow37
  have hnd_pref : ∀ {q : ℕ}, q.Prime → 213 ≤ q →
      ¬ q ∣ 6075 * 5 ^ k5 * 23 ^ e23 * 37 ^ e37 := by
    intro q hq hqlo hd
    rcases hq.dvd_mul.mp hd with h1 | h37
    · rcases hq.dvd_mul.mp h1 with h2 | h23
      · rcases hq.dvd_mul.mp h2 with h6075 | h5
        · exact not_dvd_6075 hq (by omega) h6075
        · have := hq.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hq.dvd_of_dvd_pow h23; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hq.dvd_of_dvd_pow h37; have := Nat.le_of_dvd (by norm_num) this; omega
  -- Lift 4: p1^a1
  have hm3_pos : 0 < 6075 * 5 ^ k5 * 23 ^ e23 * 37 ^ e37 :=
    Nat.mul_pos hm2_pos (Nat.pow_pos (by norm_num))
  have hc4 := goodCov_mul_prime_pow hm3_pos hp1 (hnd_pref hp1 hp1_lo) hc3 (by omega) a1
  have hU4_ge : 5186 * 23 * 37 * 213 ≤ 5186 * 5 ^ k5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 :=
    Nat.mul_le_mul hU3_ge hpow1
  -- Lift 5: p2^a2
  have hm4_pos : 0 < 6075 * 5 ^ k5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 :=
    Nat.mul_pos hm3_pos (Nat.pow_pos hp1.pos)
  have hnd_p2 : ¬ p2 ∣ 6075 * 5 ^ k5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | hp1d
    · exact hnd_pref hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
  have hc5 := goodCov_mul_prime_pow hm4_pos hp2 hnd_p2 hc4 (by omega) a2
  have hU5_ge : 5186 * 23 * 37 * 213 * 215 ≤
      5186 * 5 ^ k5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_le_mul hU4_ge hpow2
  -- Lift 6: p3^a3
  have hm5_pos : 0 < 6075 * 5 ^ k5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_pos hm4_pos (Nat.pow_pos hp2.pos)
  have hnd_p3 : ¬ p3 ∣ 6075 * 5 ^ k5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | hp2d
    · rcases hp3.dvd_mul.mp h1 with h2 | hp1d
      · exact hnd_pref hp3 (by omega) h2
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow hp2d; have := Nat.le_of_dvd (by omega) this; omega
  have hc6 := goodCov_mul_prime_pow hm5_pos hp3 hnd_p3 hc5 (by omega) a3
  set U6 := 5186 * 5 ^ k5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hU6_eq : 6075 * U6 = 5186 * n := by
    rw [hn_eq']; dsimp only [U6]; ring
  have hcov_n : GoodCov n.divisors U6 := by simpa [hn_eq'] using hc6
  have hmul_216 : (∑ d ∈ n.divisors, d) * 216 < 2 * 217 * n := by
    have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 217) (by omega) hp3_lo a3
    have hlhs : (∑ d ∈ n.divisors, d) * 216 =
        (364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 *
          sigmaPE p1 a1 * sigmaPE p2 a2) * (sigmaPE p3 a3 * 216) := by
      rw [hsig_eq]; ring
    have hrhs : 2 * 217 * n =
        (2 * (243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2)) *
          (217 * p3 ^ a3) := by
      rw [hn_eq]; ring
    rw [hlhs, hrhs]; exact Nat.mul_lt_mul'' hdefA hr3
  have hDelta_le : (∑ d ∈ n.divisors, d) - 2 * n ≤ U6 := delta_le_of_mul_216_6075 hmul_216 hU6_eq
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
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]
    exact ⟨91 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hodd_n : Odd n := by
    rw [hn_eq]
    have h243 : Odd 243 := ⟨121, by norm_num⟩
    have h5 : Odd 5 := ⟨2, by norm_num⟩
    have h23 : Odd 23 := ⟨11, by norm_num⟩
    have h37 : Odd 37 := ⟨18, by norm_num⟩
    exact (((((h243.mul h5.pow).mul h23.pow).mul h37.pow).mul
      hodd1.pow).mul hodd2.pow).mul hodd3.pow
  have hmod4 : ((∑ d ∈ n.divisors, d) - 2 * n) % 4 = 2 :=
    delta_mod4_eq_two hab h4_sig hodd_n
  exact isGapDelta_of_isGap_mod4 hgap hmod4

/- ### Part 4: Pure-`ℕ` bounds, AM-GM pruning, mod-3 pruning, and kernel certificate -/

private lemma p_ge_div_add_one_of_def
    {M S p a : ℕ} (ha : 1 ≤ a) (hdef0 : S < 2 * M)
    (hdef1 : S * sigmaPE p a < 2 * (M * p ^ a)) :
    S / (2 * M - S) + 1 ≤ p := by
  set D := 2 * M - S
  have hD_pos : 0 < D := by omega
  have hsig : (p + 1) * p ^ (a - 1) ≤ sigmaPE p a := sigmaPE_ge_add_mul_pow ha
  have hpow : p ^ a = p * p ^ (a - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
    simp only [Nat.add_sub_cancel_left]
    rw [show 1 + k = k + 1 by omega, pow_succ]; ring
  have hmul : S * (p + 1) * p ^ (a - 1) < (2 * M * p) * p ^ (a - 1) := by
    have h1 : S * ((p + 1) * p ^ (a - 1)) ≤ S * sigmaPE p a := Nat.mul_le_mul_left S hsig
    have h2 : 2 * (M * p ^ a) = (2 * M * p) * p ^ (a - 1) := by rw [hpow]; ring
    have h3 : S * (p + 1) * p ^ (a - 1) = S * ((p + 1) * p ^ (a - 1)) := by ring
    omega
  have hlt : S * (p + 1) < 2 * M * p := Nat.lt_of_mul_lt_mul_right hmul
  have hSD : S < D * p := by
    have : 2 * M = D + S := by omega
    nlinarith
  have hdm : D * (S / D) + S % D = S := Nat.div_add_mod S D
  by_contra hle
  have : D * p ≤ D * (S / D) := Nat.mul_le_mul_left D (by omega)
  omega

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

private def notDiv29 (p : ℕ) : Bool :=
  p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 &&
  p % 13 != 0 && p % 17 != 0 && p % 19 != 0 && p % 23 != 0 && p % 29 != 0

private lemma notDiv29_of_prime {p : ℕ} (hp : p.Prime) (hlo : 213 ≤ p) :
    notDiv29 p = true := by
  have hnd : ∀ q, 2 ≤ q → q ≤ 29 → p % q ≠ 0 := by
    intro q hq1 hq2 hmod
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega
  simp only [notDiv29, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hnd 3 (by omega) (by omega), hnd 5 (by omega) (by omega)⟩,
    hnd 7 (by omega) (by omega)⟩, hnd 11 (by omega) (by omega)⟩,
    hnd 13 (by omega) (by omega)⟩, hnd 17 (by omega) (by omega)⟩,
    hnd 19 (by omega) (by omega)⟩, hnd 23 (by omega) (by omega)⟩,
    hnd 29 (by omega) (by omega)⟩

private def nextOdd (x : ℕ) : ℕ :=
  if x % 2 == 0 then x + 1 else x

private lemma nextOdd_le_of_odd {x p : ℕ} (hxp : x ≤ p) (hodd : Odd p) :
    nextOdd x ≤ p ∧ (p - nextOdd x) % 2 = 0 := by
  rcases hodd with ⟨k, rfl⟩
  unfold nextOdd
  split_ifs with h
  · simp only [beq_iff_eq] at h; omega
  · simp only [beq_iff_eq] at h; omega

private def checkOddRange (stop : ℕ → Bool) (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, count => decide (count = 0) || stop lo
  | depth + 1, lo, count =>
    if count == 0 || stop lo then true
    else if count == 1 then f lo
    else
      let half := count / 2
      checkOddRange stop f depth lo half &&
      checkOddRange stop f depth (lo + 2 * half) (count - half)

private lemma checkOddRange_sound {stop f : ℕ → Bool}
    (hmono : ∀ {a b}, a ≤ b → stop a = true → stop b = true)
    {depth lo count k : ℕ}
    (hk : k < count) (hstop : stop (lo + 2 * k) = false)
    (hchk : checkOddRange stop f depth lo count = true) :
    f (lo + 2 * k) = true := by
  induction depth generalizing lo count k with
  | zero =>
    simp only [checkOddRange, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with h0 | hs
    · omega
    · have := hmono (by omega : lo ≤ lo + 2 * k) hs; rw [hstop] at this; cases this
  | succ depth ih =>
    unfold checkOddRange at hchk
    have hnot_exit : ¬ (count == 0 || stop lo) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq]
      rintro (h0 | hs)
      · omega
      · have := hmono (by omega : lo ≤ lo + 2 * k) hs; rw [hstop] at this; cases this
    rw [if_neg hnot_exit] at hchk
    by_cases hc1 : (count == 1) = true
    · rw [if_pos hc1] at hchk
      simp only [beq_iff_eq] at hc1
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using hchk
    · rw [if_neg hc1] at hchk
      dsimp only at hchk
      rw [Bool.and_eq_true] at hchk
      set half := count / 2
      by_cases hlt : k < half
      · exact ih hlt hstop hchk.1
      · have heq : lo + 2 * half + 2 * (k - half) = lo + 2 * k := by omega
        have hstop' : stop (lo + 2 * half + 2 * (k - half)) = false := by rw [heq]; exact hstop
        have hres := ih (by omega : k - half < count - half) hstop' hchk.2
        rwa [heq] at hres

private def checkDeltaOne (A2 S2 D2 p2 delta : ℕ) : Bool :=
  if (S2 - delta) % D2 != 0 then true
  else
    let p3 := (S2 - delta) / D2
    !(p2 < p3 && A2 * p3 < LIMIT && (p3 + 1) % 3 != 0)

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
      let sp2 := sigmaPE p2 a2
      let okThis :=
        if sp2 % 3 == 0 then true
        else
          let S2 := S1 * sp2
          if 2 * A2 ≤ S2 then true
          else
            let D2 := 2 * A2 - S2
            if LIMIT * D2 ≤ A2 * (S2 - 22) then true
            else checkA3Loop A2 S2 D2 p2 6 1
      if okThis then checkA2Loop A1 S1 p2 fuel (a2 + 1) else false

private def checkA1Loop (M0 S0 p1 : ℕ) : ℕ → ℕ → Bool
  | 0, a1 => decide (LIMIT ≤ M0 * p1 ^ a1 * (p1 + 2) * (p1 + 4))
  | fuel + 1, a1 =>
    let A1 := M0 * p1 ^ a1
    if LIMIT ≤ A1 * (p1 + 2) * (p1 + 4) then true
    else
      let sp1 := sigmaPE p1 a1
      let okThis :=
        if sp1 % 3 == 0 then true
        else
          let S1 := S0 * sp1
          if 2 * A1 ≤ S1 then true
          else
            let D1 := 2 * A1 - S1
            if LIMIT * D1 * D1 ≤ 4 * A1 * S1 * S1 then true
            else
              let p2_lo := nextOdd (max (p1 + 2) (S1 / D1 + 1))
              let p2_hi := 2 * S1 / D1 + 1
              if p2_hi < p2_lo then true
              else
                checkOddRange
                  (fun p2 => decide (LIMIT ≤ A1 * p2 * (p2 + 2)))
                  (fun p2 =>
                    if notDiv29 p2 && A1 * S1 * p2 * p2 + LIMIT * S1 < LIMIT * D1 * p2 then
                      checkA2Loop A1 S1 p2 6 1
                    else true)
                  16 p2_lo ((p2_hi - p2_lo) / 2 + 1)
      if okThis then checkA1Loop M0 S0 p1 fuel (a1 + 1) else false

private def checkP1All (M0 S0 : ℕ) : Bool :=
  if 2 * M0 ≤ S0 then true
  else
    let D0 := 2 * M0 - S0
    let p1_lo := nextOdd (max 213 (S0 / D0 + 1))
    let p1_hi := 3 * S0 / D0 + 1
    if p1_hi < p1_lo then true
    else
      checkOddRange
        (fun p1 => decide (LIMIT ≤ M0 * p1 * (p1 + 2) * (p1 + 4)))
        (fun p1 => if notDiv29 p1 then checkA1Loop M0 S0 p1 6 1 else true)
        14 p1_lo ((p1_hi - p1_lo) / 2 + 1)

private def checkExpLoopMod3 (p minRest : ℕ) (cont : ℕ → ℕ → Bool) (M S : ℕ) : ℕ → ℕ → Bool
  | 0, e => decide (LIMIT ≤ M * p ^ e * minRest)
  | fuel + 1, e =>
    let Me := M * p ^ e
    if LIMIT ≤ Me * minRest then true
    else
      let sp := sigmaPE p e
      let okThis := if sp % 3 == 0 then true else cont Me (S * sp)
      if okThis then checkExpLoopMod3 p minRest cont M S fuel (e + 1)
      else false

private def checkE37 (M S : ℕ) : Bool :=
  checkExpLoopMod3 37 (213 * 215 * 217) checkP1All M S 10 1
private def checkE23 (M S : ℕ) : Bool :=
  checkExpLoopMod3 23 (37 * 213 * 215 * 217) checkE37 M S 10 1

private lemma checkDeltaOne_sound
    {A2 S2 D2 p2 p3 delta : ℕ}
    (hD2 : 0 < D2) (hp23 : p2 + 2 ≤ p3)
    (hmod3 : (p3 + 1) % 3 ≠ 0)
    (hmain : D2 * p3 = S2 - delta) (hlt : A2 * p3 < LIMIT)
    (hchk : checkDeltaOne A2 S2 D2 p2 delta = true) :
    False := by
  unfold checkDeltaOne at hchk
  have hmod0 : (S2 - delta) % D2 = 0 := by rw [← hmain, mul_comm, Nat.mul_mod_left]
  have hnot_mod : ¬ ((S2 - delta) % D2 != 0) = true := by simp [hmod0]
  rw [if_neg hnot_mod] at hchk
  have hdiv : (S2 - delta) / D2 = p3 := by rw [← hmain, Nat.mul_div_right p3 hD2]
  rw [hdiv] at hchk
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    bne_eq_false_iff_eq] at hchk
  rcases hchk with (h1 | h2) | h3 <;> omega

private lemma checkDelta2_sound
    {A2 S2 D2 p2 p3 Δ : ℕ}
    (hD2 : 0 < D2) (hp23 : p2 + 2 ≤ p3)
    (hmod3 : (p3 + 1) % 3 ≠ 0)
    (hgap : isGapDelta Δ = true)
    (hmain : D2 * p3 = S2 - Δ) (hlt : A2 * p3 < LIMIT)
    (hchk : checkDelta2 A2 S2 D2 p2 = true) :
    False := by
  simp only [checkDelta2, Bool.and_eq_true] at hchk
  simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with rfl | rfl
  · exact checkDeltaOne_sound hD2 hp23 hmod3 hmain hlt hchk.1
  · exact checkDeltaOne_sound hD2 hp23 hmod3 hmain hlt hchk.2

private lemma checkA3_sound
    {A2 S2 p2 p3 a3 Δ fuel a3_lo : ℕ}
    (ha3_ge : a3_lo ≤ a3) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S2 < 2 * A2) (h22_lt : 22 < S2)
    (hnd3_p3 : sigmaPE p3 a3 % 3 ≠ 0)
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
        have hmod3 : (p3 + 1) % 3 ≠ 0 := by
          rw [hsig1] at hnd3_p3; rwa [add_comm]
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
        exact checkDelta2_sound hD2 hp23 hmod3 hgap hmain hn_lt hok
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
    (hnd3_p2 : sigmaPE p2 a2 % 3 ≠ 0) (hnd3_p3 : sigmaPE p3 a3 % 3 ≠ 0)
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
    set okThis :=
      if (sigmaPE p2 a2_lo % 3 == 0) = true then true
      else if 2 * (A1 * p2 ^ a2_lo) ≤ S1 * sigmaPE p2 a2_lo then true
      else
        if LIMIT * (2 * (A1 * p2 ^ a2_lo) - S1 * sigmaPE p2 a2_lo) ≤
            A1 * p2 ^ a2_lo * (S1 * sigmaPE p2 a2_lo - 22) then true
        else checkA3Loop (A1 * p2 ^ a2_lo) (S1 * sigmaPE p2 a2_lo)
          (2 * (A1 * p2 ^ a2_lo) - S1 * sigmaPE p2 a2_lo) p2 6 1
    have ⟨hok, hnext⟩ : okThis = true ∧ checkA2Loop A1 S1 p2 fuel (a2_lo + 1) = true := by
      by_cases h1 : okThis = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : a2 = a2_lo
    · subst heq
      dsimp only [okThis] at hok
      have hcond0 : ¬ (sigmaPE p2 a2 % 3 == 0) = true := by simp [hnd3_p2]
      rw [if_neg hcond0] at hok
      have hcond1 : ¬ 2 * (A1 * p2 ^ a2) ≤ S1 * sigmaPE p2 a2 := by omega
      rw [if_neg hcond1] at hok
      have hb := a2_size_bound_of_delta_le22 ha3_pos hdef2 (le_22_of_isGapDelta hgap) hsig_eq hn_lt
      have hcond2 : ¬ LIMIT * (2 * (A1 * p2 ^ a2) - S1 * sigmaPE p2 a2) ≤
          A1 * p2 ^ a2 * (S1 * sigmaPE p2 a2 - 22) := by omega
      rw [if_neg hcond2] at hok
      exact checkA3_sound ha3_pos ha3_pos hp2_lo hp23 hdef2 h22_lt hnd3_p3 hgap hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private lemma checkA1_sound
    {M0 S0 p1 p2 p3 a1 a2 a3 Δ fuel a1_lo : ℕ}
    (ha1_ge : a1_lo ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_lo : 213 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hM0_pos : 0 < M0) (h22_lt : 22 < S0)
    (hnd3_p1 : sigmaPE p1 a1 % 3 ≠ 0) (hnd3_p2 : sigmaPE p2 a2 % 3 ≠ 0) (hnd3_p3 : sigmaPE p3 a3 % 3 ≠ 0)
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
      if (sigmaPE p1 a1_lo % 3 == 0) = true then true
      else if 2 * A1' ≤ S1' then true
      else if LIMIT * D1' * D1' ≤ 4 * A1' * S1' * S1' then true
      else
        let p2_lo := nextOdd (max (p1 + 2) (S1' / D1' + 1))
        let p2_hi := 2 * S1' / D1' + 1
        if p2_hi < p2_lo then true
        else
          checkOddRange
            (fun p2 => decide (LIMIT ≤ A1' * p2 * (p2 + 2)))
            (fun p2 =>
              if notDiv29 p2 && A1' * S1' * p2 * p2 + LIMIT * S1' < LIMIT * D1' * p2 then
                checkA2Loop A1' S1' p2 6 1
              else true)
            16 p2_lo ((p2_hi - p2_lo) / 2 + 1)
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
      have hcond0 : ¬ (sigmaPE p1 a1 % 3 == 0) = true := by simp [hnd3_p1]
      rw [if_neg hcond0] at hok
      have hcond1 : ¬ 2 * A1 ≤ S1 := by omega
      rw [if_neg hcond1] at hok
      have hS1_gt22 : 22 < S1 := by
        have := sigmaPE_pos p1 a1
        have : S0 ≤ S1 := Nat.le_mul_of_pos_right S0 this
        omega
      have hA1_pos : 0 < A1 := Nat.mul_pos hM0_pos (Nat.pow_pos (by omega))
      have hb2 := a2_size_bound_of_delta_le22 ha3_pos hdef2 (le_22_of_isGapDelta hgap) hsig_eq hn_lt
      have hquad := p2_quad_of_a2_bound (by omega) ha2_pos hS1_gt22 hdef1 hdef2 hb2
      have hamgm := amgm_of_p2_quad hA1_pos (by omega) hquad
      have hcond2 : ¬ LIMIT * D1 * D1 ≤ 4 * A1 * S1 * S1 := Nat.not_le_of_gt hamgm
      rw [if_neg hcond2] at hok
      have hΔ_pos : 0 < Δ := by
        simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap; omega
      have hab : 2 * (A1 * p2 ^ a2 * p3 ^ a3) < S1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
      have hp2_lo1 : S1 / D1 + 1 ≤ p2 := p_ge_div_add_one_of_def ha2_pos hdef1 hdef2
      have hp2_hi1 : p2 ≤ 2 * S1 / D1 + 1 := p2_le_of_abundant (by omega) hp23 hdef1 hab
      set p2_lo := nextOdd (max (p1 + 2) (S1 / D1 + 1))
      set p2_hi := 2 * S1 / D1 + 1
      have ⟨hp2_ge_lo, hmod2⟩ := nextOdd_le_of_odd (max_le hp12 hp2_lo1) hodd2
      have hnot_empty : ¬ p2_hi < p2_lo := by omega
      rw [if_neg hnot_empty] at hok
      set k := (p2 - p2_lo) / 2
      have hk_eq : p2_lo + 2 * k = p2 := by omega
      have hk_lt : k < (p2_hi - p2_lo) / 2 + 1 := by omega
      have hstop_mono : ∀ {a b : ℕ}, a ≤ b →
          decide (LIMIT ≤ A1 * a * (a + 2)) = true → decide (LIMIT ≤ A1 * b * (b + 2)) = true := by
        intro a b hab_le ha_s
        simp only [decide_eq_true_eq] at ha_s ⊢
        have : A1 * a * (a + 2) ≤ A1 * b * (b + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left A1 hab_le) (by omega)
        omega
      have hstop_false : decide (LIMIT ≤ A1 * (p2_lo + 2 * k) * ((p2_lo + 2 * k) + 2)) = false := by
        rw [hk_eq]
        simp only [decide_eq_false_iff_not]
        have h1 : p2 ≤ p2 ^ a2 := base_le_pow (by omega) ha2_pos
        have h2 : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow (by omega) ha3_pos)
        have h3 : A1 * p2 * (p2 + 2) ≤ A1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left A1 h1) h2
        omega
      have hf := checkOddRange_sound hstop_mono hk_lt hstop_false hok
      rw [hk_eq] at hf
      have hnd2 : notDiv29 p2 = true := notDiv29_of_prime hp2 (by omega)
      have hcond_f : (notDiv29 p2 && decide (A1 * S1 * p2 * p2 + LIMIT * S1 < LIMIT * D1 * p2)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hnd2, hquad⟩
      rw [if_pos hcond_f] at hf
      have hS2_gt22 : 22 < S1 * sigmaPE p2 a2 := by
        have := sigmaPE_pos p2 a2
        have : S1 ≤ S1 * sigmaPE p2 a2 := Nat.le_mul_of_pos_right S1 this
        omega
      exact checkA2_sound ha2_pos ha3_pos (by omega) hp23 hnd3_p2 hnd3_p3 hdef2 hS2_gt22 hgap hsig_eq hn_lt hf
    · exact ih (by omega) hnext

private lemma checkExpLoopMod3_sound
    {p minRest M S e rest fuel e_lo : ℕ} {cont : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) (he_ge : e_lo ≤ e) (hrest : minRest ≤ rest)
    (hnd3 : sigmaPE p e % 3 ≠ 0)
    (hlt : M * p ^ e * rest < LIMIT)
    (hchk : checkExpLoopMod3 p minRest cont M S fuel e_lo = true) :
    cont (M * p ^ e) (S * sigmaPE p e) = true := by
  have hpow_ge : ∀ k, k ≤ e → M * p ^ k * minRest ≤ M * p ^ e * rest := fun k hk =>
    Nat.mul_le_mul (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hp hk)) hrest
  induction fuel generalizing e_lo with
  | zero =>
    simp only [checkExpLoopMod3, decide_eq_true_eq] at hchk
    have := hpow_ge e_lo he_ge; omega
  | succ fuel ih =>
    unfold checkExpLoopMod3 at hchk
    dsimp only at hchk
    have hnot_big : ¬ LIMIT ≤ M * p ^ e_lo * minRest := by have := hpow_ge e_lo he_ge; omega
    rw [if_neg hnot_big] at hchk
    set okThis := if (sigmaPE p e_lo % 3 == 0) = true then true else cont (M * p ^ e_lo) (S * sigmaPE p e_lo)
    have ⟨hok, hnext⟩ : okThis = true ∧ checkExpLoopMod3 p minRest cont M S fuel (e_lo + 1) = true := by
      by_cases h1 : okThis = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : e = e_lo
    · subst heq
      dsimp only [okThis] at hok
      have hcond : ¬ (sigmaPE p e % 3 == 0) = true := by simp [hnd3]
      rw [if_neg hcond] at hok
      exact hok
    · exact ih (by omega) hnext

private lemma shard_221 :
    checkP1All (243 * 5 ^ 2 * 23 ^ 2 * 37 ^ 1)
      (364 * sigmaPE 5 2 * sigmaPE 23 2 * sigmaPE 37 1) = true := by
  decide +kernel

private lemma shard_22_ge2 :
    checkExpLoopMod3 37 (213 * 215 * 217) checkP1All
      (243 * 5 ^ 2 * 23 ^ 2) (364 * sigmaPE 5 2 * sigmaPE 23 2) 10 2 = true := by
  decide +kernel

private lemma shard_2_ge3 :
    checkExpLoopMod3 23 (37 * 213 * 215 * 217) checkE37
      (243 * 5 ^ 2) (364 * sigmaPE 5 2) 10 3 = true := by
  decide +kernel

private lemma shard_e5_ge3 :
    checkExpLoopMod3 5 (23 * 37 * 213 * 215 * 217) checkE23 243 364 16 3 = true := by
  decide +kernel

private lemma check_all_sound
    {e5 e23 e37 a1 a2 a3 p1 p2 p3 n Δ : ℕ}
    (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (he37 : 1 ≤ e37)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2)
    (hp1_lo : 213 ≤ p1) (hp2_lo : 215 ≤ p2) (hp3_lo : 217 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hnd3_5 : sigmaPE 5 e5 % 3 ≠ 0) (hnd3_23 : sigmaPE 23 e23 % 3 ≠ 0)
    (hnd3_37 : sigmaPE 37 e37 % 3 ≠ 0)
    (hnd3_p1 : sigmaPE p1 a1 % 3 ≠ 0) (hnd3_p2 : sigmaPE p2 a2 % 3 ≠ 0)
    (hnd3_p3 : sigmaPE p3 a3 % 3 ≠ 0)
    (hdef0 : 364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 <
      2 * (243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37))
    (hdef1 : 364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1 <
      2 * (243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1))
    (hdef2 : 364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2))
    (hgap : isGapDelta Δ = true)
    (hsigΔ : 364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * n + Δ) :
    False := by
  have h23 : 23 ≤ 23 ^ e23 := base_le_pow (by omega) he23
  have h37 : 37 ≤ 37 ^ e37 := base_le_pow (by omega) he37
  have h1 : 213 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have h2 : 215 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (by omega) ha2)
  have h3 : 217 ≤ p3 ^ a3 := le_trans hp3_lo (base_le_pow (by omega) ha3)
  have hr37 : 213 * 215 * 217 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hr23 : 37 * 213 * 215 * 217 ≤ 37 ^ e37 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    have : 37 * 213 * 215 * 217 = 37 * (213 * 215 * 217) := by ring
    rw [this]; exact Nat.mul_le_mul h37 hr37
  have hr5 : 23 * 37 * 213 * 215 * 217 ≤
      23 ^ e23 * (37 ^ e37 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by
    have : 23 * 37 * 213 * 215 * 217 = 23 * (37 * 213 * 215 * 217) := by ring
    rw [this]; exact Nat.mul_le_mul h23 hr23
  have hlt37 : 243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < LIMIT := by
    have : 243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) = n := by rw [hn_eq]; ring
    omega
  have hlt23 : 243 * 5 ^ e5 * 23 ^ e23 * (37 ^ e37 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) < LIMIT := by
    have : 243 * 5 ^ e5 * 23 ^ e23 * (37 ^ e37 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) = n := by rw [hn_eq]; ring
    omega
  have hlt5 : 243 * 5 ^ e5 * (23 ^ e23 * (37 ^ e37 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))) < LIMIT := by
    have : 243 * 5 ^ e5 * (23 ^ e23 * (37 ^ e37 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))) = n := by rw [hn_eq]; ring
    omega
  have hchkP1 : checkP1All (243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37)
      (364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37) = true := by
    by_cases h5_2 : e5 = 2
    · subst h5_2
      by_cases h23_1 : e23 = 1
      · subst h23_1
        have : sigmaPE 23 1 % 3 = 0 := by decide
        exact absurd this hnd3_23
      · by_cases h23_2 : e23 = 2
        · subst h23_2
          by_cases h37_1 : e37 = 1
          · subst h37_1; exact shard_221
          · exact checkExpLoopMod3_sound (by norm_num) (by omega) hr37 hnd3_37 hlt37 shard_22_ge2
        · have hchk37 := checkExpLoopMod3_sound (by norm_num) (by omega) hr23 hnd3_23 hlt23 shard_2_ge3
          exact checkExpLoopMod3_sound (by norm_num) he37 hr37 hnd3_37 hlt37 hchk37
    · have hchk23 := checkExpLoopMod3_sound (by norm_num) (by omega) hr5 hnd3_5 hlt5 shard_e5_ge3
      have hchk37 := checkExpLoopMod3_sound (by norm_num) he23 hr23 hnd3_23 hlt23 hchk23
      exact checkExpLoopMod3_sound (by norm_num) he37 hr37 hnd3_37 hlt37 hchk37
  set M0 := 243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37
  set S0 := 364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37
  set D0 := 2 * M0 - S0
  unfold checkP1All at hchkP1
  dsimp only at hchkP1
  have hnot_ab0 : ¬ 2 * M0 ≤ S0 := by omega
  rw [if_neg hnot_ab0] at hchkP1
  have hΔ_pos : 0 < Δ := by
    simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap; omega
  rw [hn_eq] at hsigΔ hn_lt
  have hab : 2 * (M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
  have hp1_lo1 : S0 / D0 + 1 ≤ p1 := p_ge_div_add_one_of_def ha1 hdef0 hdef1
  have hp1_hi1 : p1 ≤ 3 * S0 / D0 + 1 := p1_le_of_abundant (by omega) hp12 hp23 hdef0 hab
  set p1_lo := nextOdd (max 213 (S0 / D0 + 1))
  set p1_hi := 3 * S0 / D0 + 1
  have ⟨hp1_ge_lo, hmod1⟩ := nextOdd_le_of_odd (max_le hp1_lo hp1_lo1) hodd1
  have hnot_empty : ¬ p1_hi < p1_lo := by omega
  rw [if_neg hnot_empty] at hchkP1
  set k := (p1 - p1_lo) / 2
  have hk_eq : p1_lo + 2 * k = p1 := by omega
  have hk_lt : k < (p1_hi - p1_lo) / 2 + 1 := by omega
  have hstop_mono : ∀ {a b : ℕ}, a ≤ b →
      decide (LIMIT ≤ M0 * a * (a + 2) * (a + 4)) = true →
      decide (LIMIT ≤ M0 * b * (b + 2) * (b + 4)) = true := by
    intro a b hab_le ha_s
    simp only [decide_eq_true_eq] at ha_s ⊢
    have : M0 * a * (a + 2) * (a + 4) ≤ M0 * b * (b + 2) * (b + 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M0 hab_le) (by omega)) (by omega)
    omega
  have hstop_false :
      decide (LIMIT ≤ M0 * (p1_lo + 2 * k) * ((p1_lo + 2 * k) + 2) * ((p1_lo + 2 * k) + 4)) = false := by
    rw [hk_eq]
    simp only [decide_eq_false_iff_not]
    have h1' : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
    have h2' : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow (by omega) ha2)
    have h3' : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
    have hmul : M0 * p1 * (p1 + 2) * (p1 + 4) ≤ M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M0 h1') h2') h3'
    omega
  have hf1 := checkOddRange_sound hstop_mono hk_lt hstop_false hchkP1
  rw [hk_eq] at hf1
  have hnd1 : notDiv29 p1 = true := notDiv29_of_prime hp1 hp1_lo
  rw [if_pos hnd1] at hf1
  have hM0_pos : 0 < M0 := by positivity
  have hS0_gt22 : 22 < S0 := by
    have hp5 := sigmaPE_pos 5 e5
    have hp23 := sigmaPE_pos 23 e23
    have hp37 := sigmaPE_pos 37 e37
    have hm : 364 * 1 * 1 * 1 ≤ S0 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 364 hp5) hp23) hp37
    omega
  exact checkA1_sound ha1 ha2 ha3 hp2 hodd2 hp1_lo hp12 hp23 hM0_pos hS0_gt22
    hnd3_p1 hnd3_p2 hnd3_p3 hdef1 hdef2 hgap hsigΔ hn_lt hf1

/- ### Part 5: Master theorem assembly -/

private lemma coprime_of_prime_gt {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    Nat.Coprime m p :=
  (hp.coprime_iff_not_dvd.mpr hnd).symm

private lemma not_mod3_zero_of_dvd {X S : ℕ} (h3 : ¬ 3 ∣ S) (hdvd : X ∣ S) : X % 3 ≠ 0 := by
  intro h0
  exact h3 (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd)

private lemma main_contra
    {e5 e23 e37 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he5 : 2 ≤ e5) (he23 : 1 ≤ e23) (he37 : 1 ≤ e37)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hcut : 39 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  have h5p : Nat.Prime 5 := by norm_num
  have h23p : Nat.Prime 23 := by norm_num
  have h37p : Nat.Prime 37 := by norm_num
  have hcop5 : Nat.Coprime 243 (5 ^ e5) :=
    (coprime_of_prime_gt h5p (by norm_num)).pow_right e5
  have hnd23 : ¬ 23 ∣ 243 * 5 ^ e5 := by
    intro hd
    rcases h23p.dvd_mul.mp hd with h243 | h5
    · have : 23 ∣ 3 ^ 5 := by simpa using h243
      have := h23p.dvd_of_dvd_pow this; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h23p.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop23 : Nat.Coprime (243 * 5 ^ e5) (23 ^ e23) :=
    (coprime_of_prime_gt h23p hnd23).pow_right e23
  have hnd37 : ¬ 37 ∣ 243 * 5 ^ e5 * 23 ^ e23 := by
    intro hd
    rcases h37p.dvd_mul.mp hd with h1 | h23
    · rcases h37p.dvd_mul.mp h1 with h243 | h5
      · have : 37 ∣ 3 ^ 5 := by simpa using h243
        have := h37p.dvd_of_dvd_pow this; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h37p.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h37p.dvd_of_dvd_pow h23; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop37 : Nat.Coprime (243 * 5 ^ e5 * 23 ^ e23) (37 ^ e37) :=
    (coprime_of_prime_gt h37p hnd37).pow_right e37
  have hnd_pref : ∀ {q : ℕ}, q.Prime → 39 ≤ q →
      ¬ q ∣ 243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 := by
    intro q hq hqlo hd
    rcases hq.dvd_mul.mp hd with h1 | h37
    · rcases hq.dvd_mul.mp h1 with h2 | h23
      · rcases hq.dvd_mul.mp h2 with h243 | h5
        · have : q ∣ 3 ^ 5 := by simpa using h243
          have := hq.dvd_of_dvd_pow this; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hq.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hq.dvd_of_dvd_pow h23; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hq.dvd_of_dvd_pow h37; have := Nat.le_of_dvd (by norm_num) this; omega
  set A0 := 243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37
  have hcop1 : Nat.Coprime A0 (p1 ^ a1) :=
    (coprime_of_prime_gt hp1 (hnd_pref hp1 hcut)).pow_right a1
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
  have hsig243 : ∑ d ∈ (243 : ℕ).divisors, d = 364 := by decide
  have hsig0 : ∑ d ∈ A0.divisors, d =
      364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 := by
    dsimp only [A0]
    rw [sum_divisors_mul_coprime hcop37, sum_divisors_mul_coprime hcop23,
      sum_divisors_mul_coprime hcop5, hsig243,
      sum_divisors_prime_pow_eq_sigmaPE h5p e5,
      sum_divisors_prime_pow_eq_sigmaPE h23p e23,
      sum_divisors_prime_pow_eq_sigmaPE h37p e37]
  have hsig1 : ∑ d ∈ (A0 * p1 ^ a1).divisors, d =
      364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1 := by
    rw [sum_divisors_mul_coprime hcop1, hsig0, sum_divisors_prime_pow_eq_sigmaPE hp1 a1]
  have hsig2 : ∑ d ∈ (A0 * p1 ^ a1 * p2 ^ a2).divisors, d =
      364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    rw [sum_divisors_mul_coprime hcop2, hsig1, sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsig_eq : ∑ d ∈ n.divisors, d =
      364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 *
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
  have hdef0 : 364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 < 2 * A0 := by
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
  have hdef1 : 364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1 <
      2 * (A0 * p1 ^ a1) := by
    have := deficient_iff_sum_divisors hA1_pos (hdef (A0 * p1 ^ a1) hA1_mem)
    rw [hsig1] at this; exact this
  have hA2_pos : 0 < A0 * p1 ^ a1 * p2 ^ a2 := by positivity
  have hA2_mem : A0 * p1 ^ a1 * p2 ^ a2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p3 ^ a3, hn_eq⟩, ?_⟩
    rw [hn_eq]
    calc A0 * p1 ^ a1 * p2 ^ a2 = A0 * p1 ^ a1 * p2 ^ a2 * 1 := (mul_one _).symm
      _ < A0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_lt_mul_of_pos_left hp3_pow_gt1 hA2_pos
  have hdef2 : 364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (A0 * p1 ^ a1 * p2 ^ a2) := by
    have := deficient_iff_sum_divisors hA2_pos (hdef (A0 * p1 ^ a1 * p2 ^ a2) hA2_mem)
    rw [hsig2] at this; exact this
  have hp1_lo : 213 ≤ p1 := p1_ge_213 he5 he23 he37 ha1 hp1 hodd1 hdef1
  have hp2_lo : 215 ≤ p2 := by omega
  have hp3_lo : 217 ≤ p3 := by omega
  have hab : 2 * n < ∑ d ∈ n.divisors, d := abundant_iff_sum_divisors hn_pos hw.1
  have hgap : isGapDelta ((∑ d ∈ n.divisors, d) - 2 * n) = true :=
    delta_in_two_gaps he5 he23 he37 ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
      hp1_lo hp2_lo hp3_lo hp12 hp23 hn_eq hsig_eq hn_lt hn_pos hab hw.2 hdef2
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hsigΔ : 364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * n + Δ := by
    rw [← hsig_eq]; omega
  have h3_not_sig : ¬ 3 ∣ ∑ d ∈ n.divisors, d := by
    intro h3s
    have h3n : 3 ∣ n := by
      rw [hn_eq]
      exact ⟨81 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by ring⟩
    rcases h3s with ⟨a, ha⟩
    rcases h3n with ⟨b, hb⟩
    have hΔ_eq : Δ = ∑ d ∈ n.divisors, d - 2 * n := rfl
    simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap
    omega
  have hnd3_5 : sigmaPE 5 e5 % 3 ≠ 0 :=
    not_mod3_zero_of_dvd h3_not_sig
      ⟨364 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3,
        by rw [hsig_eq]; ring⟩
  have hnd3_23 : sigmaPE 23 e23 % 3 ≠ 0 :=
    not_mod3_zero_of_dvd h3_not_sig
      ⟨364 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3,
        by rw [hsig_eq]; ring⟩
  have hnd3_37 : sigmaPE 37 e37 % 3 ≠ 0 :=
    not_mod3_zero_of_dvd h3_not_sig
      ⟨364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3,
        by rw [hsig_eq]; ring⟩
  have hnd3_p1 : sigmaPE p1 a1 % 3 ≠ 0 :=
    not_mod3_zero_of_dvd h3_not_sig
      ⟨364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p2 a2 * sigmaPE p3 a3,
        by rw [hsig_eq]; ring⟩
  have hnd3_p2 : sigmaPE p2 a2 % 3 ≠ 0 :=
    not_mod3_zero_of_dvd h3_not_sig
      ⟨364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p3 a3,
        by rw [hsig_eq]; ring⟩
  have hnd3_p3 : sigmaPE p3 a3 % 3 ≠ 0 :=
    not_mod3_zero_of_dvd h3_not_sig
      ⟨364 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2,
        by rw [hsig_eq]; ring⟩
  exact check_all_sound he5 he23 he37 ha1 ha2 ha3 hp1 hp2 hodd1 hodd2
    hp1_lo hp2_lo hp3_lo hp12 hp23 hn_eq hn_lt
    hnd3_5 hnd3_23 hnd3_37 hnd3_p1 hnd3_p2 hnd3_p3
    hdef0 hdef1 hdef2 hgap hsigΔ

end Erdos470Cutoff39H2_243_5_23_37

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p23, e23⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p37, e37⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  cases hxs with | cons hx3 h1 =>
  cases h1 with | cons hx5 h2 =>
  cases h2 with | cons hx23 h3 =>
  cases h3 with | cons hx37 _ =>
  rcases hx3 with ⟨_, rfl, _, h3e⟩; have h3e' : e3 = 5 := (h3e rfl).symm; subst h3e'
  rcases hx5 with ⟨_, rfl, h5e, _⟩
  rcases hx23 with ⟨_, rfl, h23e, _⟩
  rcases hx37 with ⟨_, rfl, h37e, _⟩
  dsimp only at h5e h23e h37e
  rcases ys with _ | ⟨⟨y1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y3, a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3, hodd3, ha3, _⟩
  have hn_eq : n = 243 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * y1 ^ a1 * y2 ^ a2 * y3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  exact Erdos470Cutoff39H2_243_5_23_37.main_contra h5e h23e h37e ha1 ha2 ha3
    hp1 hp2 hp3 hodd1 hodd2 hodd3 hp1_lo hp12 hp23 hn_eq hn_lt hw hdef
