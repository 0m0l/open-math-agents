import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
# Cutoff-75 Closure for `[(3,3,false),(7,1,true),(19,1,false),(23,1,false),(43,1,false),(47,1,false),(73,1,false)]` + 3 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2`:
`closes [(3,3,false),(7,1,true),(19,1,false),(23,1,false),(43,1,false),(47,1,false),(73,1,false)] 75 3 (10 ^ 21)`.

## Proof structure
1. **Boundary and size bounds:**
   - `75, 77, 81, 85, 87` are composite and tail primes are odd, giving `79 ≤ p1`, `83 ≤ p2`, `89 ≤ p3`.
   - `n < 10^21` with minimal prefix `27 * 7 * 19 * 23 * 43 * 47 * 73 = 12185193069` gives
     `p1 ≤ 4346`, `p2 ≤ 32232`, and `p3 ≤ 12516491`.
2. **Unconditional reduction to `Δ = σ(n) - 2 * n ∈ {2, 6, 14, 18, 42}`:**
   - `base3591_goodCov` covers `[0, 2763]` in `(3591).divisors` (`3591 = 3^3 * 7 * 19`) outside the eight gaps
     `{2, 5, 6, 14, 15, 18, 42, 45}`.
   - Lifting via `goodCov_mul_res_pow` across `3^(e3 - 3)` (using `133.divisors`, `B = 8`) and `19^(e19 - 1)`
     (using `189.divisors`, `B = 37`), then via `goodCov_mul_prime_pow` (`47 * p + 44 ≤ U`) across
     `23^e23`, `43^e43`, `47^e47`, `73^e73`, `p1^a1`, `p2^a2`, `p3^a3` yields `GoodCov n.divisors U9` with
     `3591 * U9 = 2763 * n`.
   - Proper-divisor deficiency of `n / p3^a3` and `89 ≤ p3` give `σ(n) * 88 < 2 * 89 * n`, hence
     `Δ = σ(n) - 2 * n < (2 / 88) * n ≤ U9`, forcing `isGap Δ = true`.
   - Since `8 = σ(7) ∣ σ(n)` and `Odd n`, `Δ % 4 = 2`, uniquely narrowing `Δ` to `{2, 6, 14, 18, 42}`.
3. **Kernel-certified finite elimination (`Δ ∈ {2, 6, 14, 18, 42}`):**
   - For each deficient prefix `(M0, S0)` (`D0 = 2 * M0 - S0 > 0`), proper-divisor deficiency forces
     `p1 ≥ S0 / D0 + 1` and abundance forces `p1 ≤ 3 * S0 / D0 + 1`.
   - For each deficient `(A1, S1)` (`D1 = 2 * A1 - S1 > 0`), `Δ ≤ 42 < S1` and `n < 10^21` yield the pure-`ℕ`
     quadratic bound `A1 * S1 * p2^2 + LIMIT * S1 < LIMIT * D1 * p2` and its AM-GM discriminant kill
     `4 * A1 * S1^2 < LIMIT * D1^2` (eliminating all `e3 ≥ 7` branches in O(1)), together with
     `S1 / D1 + 1 ≤ p2 ≤ 2 * S1 / D1 + 1`.
   - Binary-halved range checking (`checkOddRange`) and exact `p3 = (S2 - Δ) / D2` (`a3 = 1`) /
     `p3 = S2 / D2 + 1` (`a3 ≥ 2`) eliminate every remaining case across five `decide +kernel` shards
     (`e3 = 3`, `e3 = 4`, `e3 = 5`, `e3 = 6`, `e3 ≥ 7`).

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining parent reduction blob `f33aed2629dbda20039b9856cbc6c4bfce2531aa`.
- Adapts the base subset-sum `GoodCov` lifting, residue-table lifting, and pure-`ℕ` `sigmaPE` / `checkExpLoop`
  certificate architecture from `@bdolan02`'s accepted `3705` cutoff-69 `(41,43,67)` H2 and `(41,47,59)` H2
  closures, extended here with base `3591 = 3^3 * 7 * 19`, pure-`ℕ` AM-GM discriminant pruning, and
  logarithmic-depth `checkOddRange`.
- Proof formalization of `H2`: `@bdolan02`.
-/

namespace Erdos470Cutoff75H2_3_7_19_23_43_47_73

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

/- ### Part 2: Subset-sum coverage `GoodCov` from `3591 = 3^3 * 7 * 19` and lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 5 || s == 6 || s == 14 || s == 15 || s == 18 || s == 42 || s == 45

private lemma isGap_false_of_ge46 {s : ℕ} (hs : 46 ≤ s) : isGap s = false := by
  simp only [isGap, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  omega

private def isGapDelta (s : ℕ) : Bool :=
  s == 2 || s == 6 || s == 14 || s == 18 || s == 42

private lemma isGapDelta_of_isGap_mod4 {s : ℕ} (hgap : isGap s = true) (hmod : s % 4 = 2) :
    isGapDelta s = true := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq]
  omega

private lemma le_42_of_isGapDelta {s : ℕ} (h : isGapDelta s = true) : s ≤ 42 := by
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

private def seed10List : List ℕ := [1, 3, 7, 9, 19, 21, 27, 57, 63, 133]

private def extra5List : List ℕ := [171, 189, 399, 513, 1197]

private lemma seed10_goodCov : GoodCov seed10List.toFinset 294 := by
  have hchk : (List.range 295).all
      (fun s => isGap s || canMake seed10List s) = true := by
    decide +kernel
  have hnd : seed10List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 295 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hU : 294 ≤ U) (hd_not : d ∉ D) (hd_le : d ≤ U - 45) :
    GoodCov (insert d D) (U + d) := by
  intro s hs hgap
  by_cases hsU : s ≤ U
  · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · have ht_lo : 46 ≤ s - d := by omega
    have ht_hi : s - d ≤ U := by omega
    rcases hcov (s - d) ht_hi (isGap_false_of_ge46 ht_lo) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 45) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hU : 294 ≤ U) (hnd : ds.Nodup)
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

private lemma base3591_goodCov : GoodCov (3591 : ℕ).divisors 2763 := by
  have hchk : checkInsertChain 294 extra5List = true := by decide
  have hnd : extra5List.Nodup := by decide
  have hdisj : ∀ d ∈ extra5List, d ∉ seed10List.toFinset := by decide
  have hsum : 294 + extra5List.sum = 2763 := by decide
  have hcov := goodCov_chain seed10_goodCov (le_refl 294) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed10List.toFinset ∪ extra5List.toFinset ⊆ (3591 : ℕ).divisors := by
    have hall : (seed10List ++ extra5List).all (fun d => decide (3591 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed10List ++ extra5List := by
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
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U) (hstep : 47 * p + 44 ≤ U) (e : ℕ) :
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
    · set t := 46 + (s - 46) % p
      have hmod_lt : (s - 46) % p < p := Nat.mod_lt _ hppos
      have ht1 : 46 ≤ t := by omega
      have ht2 : t ≤ U := by omega
      have hsub_ge : 46 * p ≤ s - t := by omega
      have hq_lo : 46 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have h1 : (s - t) % p = 0 := by
          have : s - t = (s - 46) - (s - 46) % p := by omega
          rw [this]
          have hdiv := Nat.div_add_mod (s - 46) p
          have : (s - 46) - (s - 46) % p = p * ((s - 46) / p) := by omega
          rw [this, Nat.mul_mod_right]
        have h2 := Nat.div_add_mod (s - t) p
        omega
      have htSum := hcov t ht2 (isGap_false_of_ge46 ht1)
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge46 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

private lemma goodCov_mul_res_pow {m r U p B : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hr_dvd : r ∣ m) (hnd : ¬ p ∣ r)
    (hres : ∀ j < p, ∃ s ≤ B, s % p = j ∧ HasSum r.divisors s)
    (hcov : GoodCov m.divisors U) (hstep : 46 * p + B ≤ U) (e : ℕ) :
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
      have hsub_ge : 46 * p ≤ s - t := by omega
      have hq_lo : 46 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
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
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge46 hq_lo)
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
  [[], [1], [1, 7]]

private def res19Tbl : List (List ℕ) :=
  [[], [1], [21], [3], [1, 3], [3, 21], [1, 3, 21], [7], [1, 7], [9],
   [3, 7], [1, 3, 7], [3, 9], [1, 3, 9], [3, 9, 21], [1, 3, 9, 21], [7, 9], [1, 7, 9], [7, 9, 21]]

private lemma res3_cover :
    ∀ j < 3, ∃ s ≤ 8, s % 3 = j ∧ HasSum (133 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 133 3 8 res3Tbl = true)

private lemma res19_cover :
    ∀ j < 19, ∃ s ≤ 37, s % 19 = j ∧ HasSum (189 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 189 19 37 res19Tbl = true)

/- ### Part 3: Boundary bounds and unconditional reduction to `isGapDelta Δ = true` -/

private lemma p1_ge_79 {p1 : ℕ} (hp1 : p1.Prime) (hodd1 : Odd p1) (hlo : 75 ≤ p1) :
    79 ≤ p1 := by
  have hne75 : p1 ≠ 75 := by
    intro h; rw [h] at hp1
    rcases hp1.eq_one_or_self_of_dvd 3 ⟨25, by norm_num⟩ with h1 | h2 <;> omega
  have hne77 : p1 ≠ 77 := by
    intro h; rw [h] at hp1
    rcases hp1.eq_one_or_self_of_dvd 7 ⟨11, by norm_num⟩ with h1 | h2 <;> omega
  rcases hodd1 with ⟨k, hk⟩
  omega

private lemma p2_ge_83 {p1 p2 : ℕ} (hp1_lo : 79 ≤ p1) (hp12 : p1 + 2 ≤ p2)
    (hp2 : p2.Prime) (hodd2 : Odd p2) : 83 ≤ p2 := by
  have hne81 : p2 ≠ 81 := by
    intro h; rw [h] at hp2
    rcases hp2.eq_one_or_self_of_dvd 3 ⟨27, by norm_num⟩ with h1 | h2 <;> omega
  rcases hodd2 with ⟨k, hk⟩
  omega

private lemma p3_ge_89 {p2 p3 : ℕ} (hp2_lo : 83 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp3 : p3.Prime) (hodd3 : Odd p3) : 89 ≤ p3 := by
  have hne85 : p3 ≠ 85 := by
    intro h; rw [h] at hp3
    rcases hp3.eq_one_or_self_of_dvd 5 ⟨17, by norm_num⟩ with h1 | h2 <;> omega
  have hne87 : p3 ≠ 87 := by
    intro h; rw [h] at hp3
    rcases hp3.eq_one_or_self_of_dvd 3 ⟨29, by norm_num⟩ with h1 | h2 <;> omega
  rcases hodd3 with ⟨k, hk⟩
  omega

private lemma not_dvd_3591 {p : ℕ} (hp : p.Prime) (hgt : 20 ≤ p) : ¬ p ∣ 3591 := by
  intro hd
  rcases hp.dvd_mul.mp (show p ∣ 27 * 133 by simpa using hd) with h27 | h133
  · have h3 : p ∣ 3 ^ 3 := by simpa using h27
    have := hp.dvd_of_dvd_pow h3
    have := Nat.le_of_dvd (by norm_num) this
    omega
  · rcases hp.dvd_mul.mp (show p ∣ 7 * 19 by simpa using h133) with h7 | h19
    · have := Nat.le_of_dvd (by norm_num) h7; omega
    · have := Nat.le_of_dvd (by norm_num) h19; omega

private lemma delta_le_of_mul_88_3591 {S n U : ℕ}
    (hmul : S * 88 < 2 * 89 * n) (hU : 3591 * U = 2763 * n) :
    S - 2 * n ≤ U := by
  have hdiff : (S - 2 * n) * 88 < 2 * n := by omega
  have hmulU : 3591 * (88 * (S - 2 * n)) < 3591 * (88 * U) := by
    have h1 : 3591 * (88 * (S - 2 * n)) < 3591 * (2 * n) := by nlinarith
    have h2 : 3591 * (2 * n) ≤ 88 * (2763 * n) := by nlinarith
    have h3 : 88 * (2763 * n) = 3591 * (88 * U) := by linarith
    omega
  have hlt : 88 * (S - 2 * n) < 88 * U := Nat.lt_of_mul_lt_mul_left hmulU
  omega

private lemma delta_mod4_eq_two {S n : ℕ} (hab : 2 * n < S)
    (h4 : 4 ∣ S) (hodd : Odd n) :
    (S - 2 * n) % 4 = 2 := by
  rcases h4 with ⟨a, ha⟩
  rcases hodd with ⟨b, hb⟩
  omega

private lemma delta_in_five_gaps
    {e3 e19 e23 e43 e47 e73 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he3 : 3 ≤ e3) (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he43 : 1 ≤ e43) (he47 : 1 ≤ e47) (he73 : 1 ≤ e73)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 79 ≤ p1) (hp2_lo : 83 ≤ p2) (hp3_lo : 89 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
      sigmaPE 73 e73 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hn_pos : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) (hnp : ¬ n.Pseudoperfect)
    (hdefA : 8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
        sigmaPE 73 e73 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 * p1 ^ a1 * p2 ^ a2)) :
    isGapDelta ((∑ d ∈ n.divisors, d) - 2 * n) = true := by
  set k3 := e3 - 3
  set k19 := e19 - 1
  have hk_eq : 7 * 3 ^ e3 * 19 ^ e19 = 3591 * 3 ^ k3 * 19 ^ k19 := by
    have h3 : e3 = 3 + k3 := by omega
    have h19 : e19 = 1 + k19 := by omega
    rw [h3, h19, pow_add, pow_add]; ring
  have h3p : Nat.Prime 3 := by norm_num
  have h19p : Nat.Prime 19 := by norm_num
  have h23p : Nat.Prime 23 := by norm_num
  have h43p : Nat.Prime 43 := by norm_num
  have h47p : Nat.Prime 47 := by norm_num
  have h73p : Nat.Prime 73 := by norm_num
  have hpow3 : 1 ≤ 3 ^ k3 := Nat.one_le_pow k3 3 (by norm_num)
  have hpow19 : 1 ≤ 19 ^ k19 := Nat.one_le_pow k19 19 (by norm_num)
  have hpow23 : 23 ≤ 23 ^ e23 := base_le_pow (by omega) he23
  have hpow43 : 43 ≤ 43 ^ e43 := base_le_pow (by omega) he43
  have hpow47 : 47 ≤ 47 ^ e47 := base_le_pow (by omega) he47
  have hpow73 : 73 ≤ 73 ^ e73 := base_le_pow (by omega) he73
  have hpow1 : 79 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have hpow2 : 83 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (by omega) ha2)
  have hpow3t : 89 ≤ p3 ^ a3 := le_trans hp3_lo (base_le_pow (by omega) ha3)
  have hn_eq' : n = 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_eq, hk_eq]
  have hp1_hi : p1 ≤ 4346 := by
    by_contra hgt
    have h1 : 4347 ≤ p1 ^ a1 := le_trans (by omega) (base_le_pow (by omega) ha1)
    have h2 : 4347 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
    have h3 : 4347 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
    have hmul : 3591 * 1 * 1 * 23 * 43 * 47 * 73 * 4347 * 4347 * 4347 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow3) hpow19)
          hpow23) hpow43) hpow47) hpow73) h1) h2) h3
    have hbig : LIMIT ≤ 3591 * 1 * 1 * 23 * 43 * 47 * 73 * 4347 * 4347 * 4347 := by norm_num [LIMIT]
    omega
  have hp2_hi : p2 ≤ 32232 := by
    by_contra hgt
    have h2 : 32233 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
    have h3 : 32233 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
    have hmul : 3591 * 1 * 1 * 23 * 43 * 47 * 73 * 79 * 32233 * 32233 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow3) hpow19)
          hpow23) hpow43) hpow47) hpow73) hpow1) h2) h3
    have hbig : LIMIT ≤ 3591 * 1 * 1 * 23 * 43 * 47 * 73 * 79 * 32233 * 32233 := by norm_num [LIMIT]
    omega
  have hp3_hi : p3 ≤ 12516491 := by
    by_contra hgt
    have h3 : 12516492 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
    have hmul : 3591 * 1 * 1 * 23 * 43 * 47 * 73 * 79 * 83 * 12516492 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow3) hpow19)
          hpow23) hpow43) hpow47) hpow73) hpow1) hpow2) h3
    have hbig : LIMIT ≤ 3591 * 1 * 1 * 23 * 43 * 47 * 73 * 79 * 83 * 12516492 := by norm_num [LIMIT]
    omega
  -- Lift 1: 3^k3
  have hc1 := goodCov_mul_res_pow (by norm_num) h3p (by norm_num : 133 ∣ 3591)
    (by norm_num : ¬ 3 ∣ 133) res3_cover base3591_goodCov (by norm_num) k3
  have hU1_ge : 2763 ≤ 2763 * 3 ^ k3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
  -- Lift 2: 19^k19
  have hm1_pos : 0 < 3591 * 3 ^ k3 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  have hc2 := goodCov_mul_res_pow hm1_pos h19p (dvd_mul_of_dvd_left (by norm_num : 189 ∣ 3591) _)
    (by norm_num : ¬ 19 ∣ 189) res19_cover hc1 (by omega) k19
  have hU2_ge : 2763 ≤ 2763 * 3 ^ k3 * 19 ^ k19 :=
    le_trans hU1_ge (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))
  -- Lift 3: 23^e23
  have hm2_pos : 0 < 3591 * 3 ^ k3 * 19 ^ k19 := Nat.mul_pos hm1_pos (Nat.pow_pos (by norm_num))
  have hnd23 : ¬ 23 ∣ 3591 * 3 ^ k3 * 19 ^ k19 := by
    intro hd
    rcases h23p.dvd_mul.mp hd with h1 | h19
    · rcases h23p.dvd_mul.mp h1 with h3591 | h3
      · exact not_dvd_3591 h23p (by norm_num) h3591
      · have := h23p.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h23p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc3 := goodCov_mul_prime_pow hm2_pos h23p hnd23 hc2 (by omega) e23
  have hU3_ge : 2763 * 23 ≤ 2763 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 := Nat.mul_le_mul hU2_ge hpow23
  -- Lift 4: 43^e43
  have hm3_pos : 0 < 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 :=
    Nat.mul_pos hm2_pos (Nat.pow_pos (by norm_num))
  have hnd43 : ¬ 43 ∣ 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 := by
    intro hd
    rcases h43p.dvd_mul.mp hd with h1 | h23
    · rcases h43p.dvd_mul.mp h1 with h2 | h19
      · rcases h43p.dvd_mul.mp h2 with h3591 | h3
        · exact not_dvd_3591 h43p (by norm_num) h3591
        · have := h43p.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h43p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h43p.dvd_of_dvd_pow h23; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc4 := goodCov_mul_prime_pow hm3_pos h43p hnd43 hc3 (by omega) e43
  have hU4_ge : 2763 * 23 * 43 ≤ 2763 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 :=
    Nat.mul_le_mul hU3_ge hpow43
  -- Lift 5: 47^e47
  have hm4_pos : 0 < 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 :=
    Nat.mul_pos hm3_pos (Nat.pow_pos (by norm_num))
  have hnd47 : ¬ 47 ∣ 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 := by
    intro hd
    rcases h47p.dvd_mul.mp hd with h1 | h43
    · rcases h47p.dvd_mul.mp h1 with h2 | h23
      · rcases h47p.dvd_mul.mp h2 with h3 | h19
        · rcases h47p.dvd_mul.mp h3 with h3591 | h3d
          · exact not_dvd_3591 h47p (by norm_num) h3591
          · have := h47p.dvd_of_dvd_pow h3d; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := h47p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h47p.dvd_of_dvd_pow h23; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h47p.dvd_of_dvd_pow h43; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc5 := goodCov_mul_prime_pow hm4_pos h47p hnd47 hc4 (by omega) e47
  have hU5_ge : 2763 * 23 * 43 * 47 ≤
      2763 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 :=
    Nat.mul_le_mul hU4_ge hpow47
  -- Lift 6: 73^e73
  have hm5_pos : 0 < 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 :=
    Nat.mul_pos hm4_pos (Nat.pow_pos (by norm_num))
  have hnd73 : ¬ 73 ∣ 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 := by
    intro hd
    rcases h73p.dvd_mul.mp hd with h1 | h47
    · rcases h73p.dvd_mul.mp h1 with h2 | h43
      · rcases h73p.dvd_mul.mp h2 with h3 | h23
        · rcases h73p.dvd_mul.mp h3 with h4 | h19
          · rcases h73p.dvd_mul.mp h4 with h3591 | h3d
            · exact not_dvd_3591 h73p (by norm_num) h3591
            · have := h73p.dvd_of_dvd_pow h3d; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := h73p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := h73p.dvd_of_dvd_pow h23; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h73p.dvd_of_dvd_pow h43; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h73p.dvd_of_dvd_pow h47; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc6 := goodCov_mul_prime_pow hm5_pos h73p hnd73 hc5 (by omega) e73
  have hU6_ge : 2763 * 23 * 43 * 47 * 73 ≤
      2763 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 :=
    Nat.mul_le_mul hU5_ge hpow73
  have hnd_pref : ∀ {q : ℕ}, q.Prime → 79 ≤ q →
      ¬ q ∣ 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 := by
    intro q hq hqlo hd
    rcases hq.dvd_mul.mp hd with h1 | h73
    · rcases hq.dvd_mul.mp h1 with h2 | h47
      · rcases hq.dvd_mul.mp h2 with h3 | h43
        · rcases hq.dvd_mul.mp h3 with h4 | h23
          · rcases hq.dvd_mul.mp h4 with h5 | h19
            · rcases hq.dvd_mul.mp h5 with h3591 | h3d
              · exact not_dvd_3591 hq (by omega) h3591
              · have := hq.dvd_of_dvd_pow h3d; have := Nat.le_of_dvd (by norm_num) this; omega
            · have := hq.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := hq.dvd_of_dvd_pow h23; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hq.dvd_of_dvd_pow h43; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hq.dvd_of_dvd_pow h47; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hq.dvd_of_dvd_pow h73; have := Nat.le_of_dvd (by norm_num) this; omega
  -- Lift 7: p1^a1
  have hm6_pos : 0 < 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 :=
    Nat.mul_pos hm5_pos (Nat.pow_pos (by norm_num))
  have hc7 := goodCov_mul_prime_pow hm6_pos hp1 (hnd_pref hp1 hp1_lo) hc6 (by omega) a1
  have hU7_ge : 2763 * 23 * 43 * 47 * 73 * 79 ≤
      2763 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 * p1 ^ a1 :=
    Nat.mul_le_mul hU6_ge hpow1
  -- Lift 8: p2^a2
  have hm7_pos : 0 < 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 * p1 ^ a1 :=
    Nat.mul_pos hm6_pos (Nat.pow_pos hp1.pos)
  have hnd_p2 : ¬ p2 ∣ 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | hp1d
    · exact hnd_pref hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
  have hc8 := goodCov_mul_prime_pow hm7_pos hp2 hnd_p2 hc7 (by omega) a2
  have hU8_ge : 2763 * 23 * 43 * 47 * 73 * 79 * 83 ≤
      2763 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_le_mul hU7_ge hpow2
  -- Lift 9: p3^a3
  have hm8_pos : 0 < 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_pos hm7_pos (Nat.pow_pos hp2.pos)
  have hnd_p3 : ¬ p3 ∣ 3591 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | hp2d
    · rcases hp3.dvd_mul.mp h1 with h2 | hp1d
      · exact hnd_pref hp3 (by omega) h2
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow hp2d; have := Nat.le_of_dvd (by omega) this; omega
  have hc9 := goodCov_mul_prime_pow hm8_pos hp3 hnd_p3 hc8 (by omega) a3
  set U9 := 2763 * 3 ^ k3 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hU9_eq : 3591 * U9 = 2763 * n := by
    rw [hn_eq']; dsimp only [U9]; ring
  have hcov_n : GoodCov n.divisors U9 := by simpa [hn_eq'] using hc9
  have hmul_88 : (∑ d ∈ n.divisors, d) * 88 < 2 * 89 * n := by
    have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 89) (by omega) hp3_lo a3
    have hlhs : (∑ d ∈ n.divisors, d) * 88 =
        (8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
          sigmaPE 73 e73 * sigmaPE p1 a1 * sigmaPE p2 a2) * (sigmaPE p3 a3 * 88) := by
      rw [hsig_eq]; ring
    have hrhs : 2 * 89 * n =
        (2 * (7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 * p1 ^ a1 * p2 ^ a2)) *
          (89 * p3 ^ a3) := by
      rw [hn_eq]; ring
    rw [hlhs, hrhs]; exact Nat.mul_lt_mul'' hdefA hr3
  have hDelta_le : (∑ d ∈ n.divisors, d) - 2 * n ≤ U9 := delta_le_of_mul_88_3591 hmul_88 hU9_eq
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
    exact ⟨2 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
      sigmaPE 73 e73 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hodd_n : Odd n := by
    rw [hn_eq]
    have h7 : Odd 7 := ⟨3, by norm_num⟩
    have h3 : Odd 3 := ⟨1, by norm_num⟩
    have h19 : Odd 19 := ⟨9, by norm_num⟩
    have h23 : Odd 23 := ⟨11, by norm_num⟩
    have h43 : Odd 43 := ⟨21, by norm_num⟩
    have h47 : Odd 47 := ⟨23, by norm_num⟩
    have h73 : Odd 73 := ⟨36, by norm_num⟩
    exact ((((((((h7.mul h3.pow).mul h19.pow).mul h23.pow).mul h43.pow).mul h47.pow).mul
      h73.pow).mul hodd1.pow).mul hodd2.pow).mul hodd3.pow
  have hmod4 : ((∑ d ∈ n.divisors, d) - 2 * n) % 4 = 2 :=
    delta_mod4_eq_two hab h4_sig hodd_n
  exact isGapDelta_of_isGap_mod4 hgap hmod4

/- ### Part 4: Pure-`ℕ` bounds, AM-GM pruning, and logarithmic-depth kernel certificate -/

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

private lemma a2_size_bound_of_delta_le42
    {A2 S2 p3 a3 Δ : ℕ}
    (ha3 : 1 ≤ a3) (hdef2 : S2 < 2 * A2) (hΔ : Δ ≤ 42)
    (hsig : S2 * sigmaPE p3 a3 = 2 * (A2 * p3 ^ a3) + Δ)
    (hlt : A2 * p3 ^ a3 < LIMIT) :
    A2 * (S2 - 42) < LIMIT * (2 * A2 - S2) := by
  set D2 := 2 * A2 - S2
  have hD2 : 0 < D2 := by omega
  have hsp : sigmaPE p3 a3 = p3 ^ a3 + sigmaPE p3 (a3 - 1) := sigmaPE_eq_pow_add_pred ha3
  have hpos : 1 ≤ sigmaPE p3 (a3 - 1) := sigmaPE_pos p3 (a3 - 1)
  have hD2p : S2 - 42 ≤ D2 * p3 ^ a3 := by
    rw [hsp, mul_add] at hsig
    have hmul1 : S2 ≤ S2 * sigmaPE p3 (a3 - 1) := Nat.le_mul_of_pos_right S2 hpos
    have hsplit : 2 * (A2 * p3 ^ a3) = D2 * p3 ^ a3 + S2 * p3 ^ a3 := by
      have : 2 * A2 = D2 + S2 := by omega
      nlinarith
    omega
  have h1 : A2 * (S2 - 42) ≤ D2 * (A2 * p3 ^ a3) := by
    calc A2 * (S2 - 42) ≤ A2 * (D2 * p3 ^ a3) := Nat.mul_le_mul_left A2 hD2p
      _ = D2 * (A2 * p3 ^ a3) := by ring
  have h2 : D2 * (A2 * p3 ^ a3) < D2 * LIMIT := Nat.mul_lt_mul_of_pos_left hlt hD2
  have h3 : D2 * LIMIT = LIMIT * D2 := by ring
  omega

private lemma p2_quad_of_a2_bound
    {A1 S1 p2 a2 : ℕ}
    (hp2 : 1 ≤ p2) (ha2 : 1 ≤ a2) (hS1 : 42 < S1) (hdef1 : S1 < 2 * A1)
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2))
    (hb : A1 * p2 ^ a2 * (S1 * sigmaPE p2 a2 - 42) <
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
  have hS2_sub : S1 * p2 * P ≤ S1 * sigmaPE p2 a2 - 42 := by
    have : 42 ≤ S1 * P := by nlinarith
    omega
  have hD2_le : (2 * (A1 * p2 ^ a2) - S1 * sigmaPE p2 a2) + S1 * P ≤ D1 * p2 * P := by
    have hsplit : 2 * A1 = D1 + S1 := by omega
    rw [hpow] at hdef2 ⊢
    have h2A : 2 * (A1 * (p2 * P)) = D1 * p2 * P + S1 * p2 * P := by nlinarith
    omega
  have hlhs : A1 * S1 * p2 * p2 * P ≤ A1 * p2 ^ a2 * (S1 * sigmaPE p2 a2 - 42) := by
    have h1 : A1 * S1 * p2 * p2 * P ≤ A1 * (p2 * P) * (S1 * p2 * P) := by
      have : A1 * (p2 * P) * (S1 * p2 * P) = (A1 * S1 * p2 * p2 * P) * P := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ hP_pos
    have h2 : A1 * (p2 * P) * (S1 * p2 * P) ≤ A1 * (p2 * P) * (S1 * sigmaPE p2 a2 - 42) :=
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

private lemma notDiv29_of_prime {p : ℕ} (hp : p.Prime) (hlo : 79 ≤ p) :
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
    !(p2 < p3 && A2 * p3 < LIMIT)

private def checkDelta5 (A2 S2 D2 p2 : ℕ) : Bool :=
  checkDeltaOne A2 S2 D2 p2 2 &&
  checkDeltaOne A2 S2 D2 p2 6 &&
  checkDeltaOne A2 S2 D2 p2 14 &&
  checkDeltaOne A2 S2 D2 p2 18 &&
  checkDeltaOne A2 S2 D2 p2 42

private def checkA3Loop (A2 S2 D2 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a3 => decide (LIMIT ≤ A2 * (p2 + 2) ^ a3)
  | fuel + 1, a3 =>
    if LIMIT ≤ A2 * (p2 + 2) ^ a3 then true
    else
      let okThis :=
        if a3 == 1 then
          if S2 ≤ D2 * (p2 + 2) then true
          else checkDelta5 A2 S2 D2 p2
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
        if 2 * A2 ≤ S2 then true
        else
          let D2 := 2 * A2 - S2
          if LIMIT * D2 ≤ A2 * (S2 - 42) then true
          else checkA3Loop A2 S2 D2 p2 5 1
      if okThis then checkA2Loop A1 S1 p2 fuel (a2 + 1) else false

private def checkA1Loop (M0 S0 p1 : ℕ) : ℕ → ℕ → Bool
  | 0, a1 => decide (LIMIT ≤ M0 * p1 ^ a1 * (p1 + 2) * (p1 + 4))
  | fuel + 1, a1 =>
    let A1 := M0 * p1 ^ a1
    if LIMIT ≤ A1 * (p1 + 2) * (p1 + 4) then true
    else
      let S1 := S0 * sigmaPE p1 a1
      let okThis :=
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
                    checkA2Loop A1 S1 p2 5 1
                  else true)
                15 p2_lo ((p2_hi - p2_lo) / 2 + 1)
      if okThis then checkA1Loop M0 S0 p1 fuel (a1 + 1) else false

private def checkP1All (M0 S0 : ℕ) : Bool :=
  if 2 * M0 ≤ S0 then true
  else
    let D0 := 2 * M0 - S0
    let p1_lo := nextOdd (max 79 (S0 / D0 + 1))
    let p1_hi := 3 * S0 / D0 + 1
    if p1_hi < p1_lo then true
    else
      checkOddRange
        (fun p1 => decide (LIMIT ≤ M0 * p1 * (p1 + 2) * (p1 + 4)))
        (fun p1 => if notDiv29 p1 then checkA1Loop M0 S0 p1 5 1 else true)
        18 p1_lo ((p1_hi - p1_lo) / 2 + 1)

private def checkExpLoop (p minRest : ℕ) (cont : ℕ → ℕ → Bool) (M S : ℕ) : ℕ → ℕ → Bool
  | 0, e => decide (LIMIT ≤ M * p ^ e * minRest)
  | fuel + 1, e =>
    let Me := M * p ^ e
    if LIMIT ≤ Me * minRest then true
    else
      if cont Me (S * sigmaPE p e) then checkExpLoop p minRest cont M S fuel (e + 1)
      else false

private def checkE73 (M S : ℕ) : Bool :=
  checkExpLoop 73 (79 * 83 * 89) checkP1All M S 5 1
private def checkE47 (M S : ℕ) : Bool :=
  checkExpLoop 47 (73 * 79 * 83 * 89) checkE73 M S 5 1
private def checkE43 (M S : ℕ) : Bool :=
  checkExpLoop 43 (47 * 73 * 79 * 83 * 89) checkE47 M S 5 1
private def checkE23 (M S : ℕ) : Bool :=
  checkExpLoop 23 (43 * 47 * 73 * 79 * 83 * 89) checkE43 M S 5 1
private def checkE19 (M S : ℕ) : Bool :=
  checkExpLoop 19 (23 * 43 * 47 * 73 * 79 * 83 * 89) checkE23 M S 6 1
private def checkOneE3 (e : ℕ) : Bool :=
  checkE19 (7 * 3 ^ e) (8 * sigmaPE 3 e)
private def checkE3Ge7 : Bool :=
  checkExpLoop 3 (19 * 23 * 43 * 47 * 73 * 79 * 83 * 89) checkE19 7 8 8 7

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

private lemma checkDelta5_sound
    {A2 S2 D2 p2 p3 Δ : ℕ}
    (hD2 : 0 < D2) (hp23 : p2 + 2 ≤ p3)
    (hgap : isGapDelta Δ = true)
    (hmain : D2 * p3 = S2 - Δ) (hlt : A2 * p3 < LIMIT)
    (hchk : checkDelta5 A2 S2 D2 p2 = true) :
    False := by
  simp only [checkDelta5, Bool.and_eq_true] at hchk
  simp only [isGapDelta, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with (((rfl | rfl) | rfl) | rfl) | rfl
  · exact checkDeltaOne_sound hD2 hp23 hmain hlt hchk.1.1.1.1
  · exact checkDeltaOne_sound hD2 hp23 hmain hlt hchk.1.1.1.2
  · exact checkDeltaOne_sound hD2 hp23 hmain hlt hchk.1.1.2
  · exact checkDeltaOne_sound hD2 hp23 hmain hlt hchk.1.2
  · exact checkDeltaOne_sound hD2 hp23 hmain hlt hchk.2

private lemma checkA3_sound
    {A2 S2 p2 p3 a3 Δ fuel a3_lo : ℕ}
    (ha3_ge : a3_lo ≤ a3) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S2 < 2 * A2) (h42_lt : 42 < S2)
    (hgap : isGapDelta Δ = true)
    (hsig_eq : S2 * sigmaPE p3 a3 = 2 * (A2 * p3 ^ a3) + Δ)
    (hn_lt : A2 * p3 ^ a3 < LIMIT)
    (hchk : checkA3Loop A2 S2 (2 * A2 - S2) p2 fuel a3_lo = true) :
    False := by
  set D2 := 2 * A2 - S2
  have hD2 : 0 < D2 := by omega
  have hΔ_le : Δ ≤ 42 := le_42_of_isGapDelta hgap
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
        else checkDelta5 A2 S2 D2 p2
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
        exact checkDelta5_sound hD2 hp23 hgap hmain hn_lt hok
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
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2))
    (h42_lt : 42 < S1 * sigmaPE p2 a2)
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
      if 2 * (A1 * p2 ^ a2_lo) ≤ S1 * sigmaPE p2 a2_lo then true
      else
        if LIMIT * (2 * (A1 * p2 ^ a2_lo) - S1 * sigmaPE p2 a2_lo) ≤
            A1 * p2 ^ a2_lo * (S1 * sigmaPE p2 a2_lo - 42) then true
        else checkA3Loop (A1 * p2 ^ a2_lo) (S1 * sigmaPE p2 a2_lo)
          (2 * (A1 * p2 ^ a2_lo) - S1 * sigmaPE p2 a2_lo) p2 5 1
    have ⟨hok, hnext⟩ : okThis = true ∧ checkA2Loop A1 S1 p2 fuel (a2_lo + 1) = true := by
      by_cases h1 : okThis = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : a2 = a2_lo
    · subst heq
      dsimp only [okThis] at hok
      have hcond1 : ¬ 2 * (A1 * p2 ^ a2) ≤ S1 * sigmaPE p2 a2 := by omega
      rw [if_neg hcond1] at hok
      have hb := a2_size_bound_of_delta_le42 ha3_pos hdef2 (le_42_of_isGapDelta hgap) hsig_eq hn_lt
      have hcond2 : ¬ LIMIT * (2 * (A1 * p2 ^ a2) - S1 * sigmaPE p2 a2) ≤
          A1 * p2 ^ a2 * (S1 * sigmaPE p2 a2 - 42) := by omega
      rw [if_neg hcond2] at hok
      exact checkA3_sound ha3_pos ha3_pos hp2_lo hp23 hdef2 h42_lt hgap hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private lemma checkA1_sound
    {M0 S0 p1 p2 p3 a1 a2 a3 Δ fuel a1_lo : ℕ}
    (ha1_ge : a1_lo ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_lo : 79 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hM0_pos : 0 < M0) (h42_lt : 42 < S0)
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
      if 2 * A1' ≤ S1' then true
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
                checkA2Loop A1' S1' p2 5 1
              else true)
            15 p2_lo ((p2_hi - p2_lo) / 2 + 1)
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
      have hcond1 : ¬ 2 * A1 ≤ S1 := by omega
      rw [if_neg hcond1] at hok
      have hS1_gt42 : 42 < S1 := by
        have := sigmaPE_pos p1 a1
        have : S0 ≤ S1 := Nat.le_mul_of_pos_right S0 this
        omega
      have hA1_pos : 0 < A1 := Nat.mul_pos hM0_pos (Nat.pow_pos (by omega))
      have hb2 := a2_size_bound_of_delta_le42 ha3_pos hdef2 (le_42_of_isGapDelta hgap) hsig_eq hn_lt
      have hquad := p2_quad_of_a2_bound (by omega) ha2_pos hS1_gt42 hdef1 hdef2 hb2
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
      have hS2_gt42 : 42 < S1 * sigmaPE p2 a2 := by
        have := sigmaPE_pos p2 a2
        have : S1 ≤ S1 * sigmaPE p2 a2 := Nat.le_mul_of_pos_right S1 this
        omega
      exact checkA2_sound ha2_pos ha3_pos (by omega) hp23 hdef2 hS2_gt42 hgap hsig_eq hn_lt hf
    · exact ih (by omega) hnext

private lemma checkExpLoop_sound
    {p minRest M S e rest fuel e_lo : ℕ} {cont : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) (he_ge : e_lo ≤ e) (hrest : minRest ≤ rest)
    (hlt : M * p ^ e * rest < LIMIT)
    (hchk : checkExpLoop p minRest cont M S fuel e_lo = true) :
    cont (M * p ^ e) (S * sigmaPE p e) = true := by
  have hpow_ge : ∀ k, k ≤ e → M * p ^ k * minRest ≤ M * p ^ e * rest := fun k hk =>
    Nat.mul_le_mul (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hp hk)) hrest
  induction fuel generalizing e_lo with
  | zero =>
    simp only [checkExpLoop, decide_eq_true_eq] at hchk
    have := hpow_ge e_lo he_ge; omega
  | succ fuel ih =>
    unfold checkExpLoop at hchk
    dsimp only at hchk
    have hnot_big : ¬ LIMIT ≤ M * p ^ e_lo * minRest := by have := hpow_ge e_lo he_ge; omega
    rw [if_neg hnot_big] at hchk
    have ⟨hok, hnext⟩ : cont (M * p ^ e_lo) (S * sigmaPE p e_lo) = true ∧
        checkExpLoop p minRest cont M S fuel (e_lo + 1) = true := by
      by_cases h1 : cont (M * p ^ e_lo) (S * sigmaPE p e_lo) = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : e = e_lo
    · subst heq; exact hok
    · exact ih (by omega) hnext

private lemma shard_e3_3 : checkOneE3 3 = true := by decide +kernel
private lemma shard_e3_4 : checkOneE3 4 = true := by decide +kernel
private lemma shard_e3_5 : checkOneE3 5 = true := by decide +kernel
private lemma shard_e3_6 : checkOneE3 6 = true := by decide +kernel
private lemma shard_e3_ge7 : checkE3Ge7 = true := by decide +kernel

private lemma check_all_e3_sound
    {e3 e19 e23 e43 e47 e73 a1 a2 a3 p1 p2 p3 n Δ : ℕ}
    (he3 : 3 ≤ e3) (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he43 : 1 ≤ e43) (he47 : 1 ≤ e47) (he73 : 1 ≤ e73)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2)
    (hp1_lo : 79 ≤ p1) (hp2_lo : 83 ≤ p2) (hp3_lo : 89 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hdef0 : 8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
        sigmaPE 73 e73 <
      2 * (7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73))
    (hdef1 : 8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
        sigmaPE 73 e73 * sigmaPE p1 a1 <
      2 * (7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 * p1 ^ a1))
    (hdef2 : 8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
        sigmaPE 73 e73 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 * p1 ^ a1 * p2 ^ a2))
    (hgap : isGapDelta Δ = true)
    (hsigΔ : 8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
        sigmaPE 73 e73 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * n + Δ) :
    False := by
  have h19 : 19 ≤ 19 ^ e19 := base_le_pow (by omega) he19
  have h23 : 23 ≤ 23 ^ e23 := base_le_pow (by omega) he23
  have h43 : 43 ≤ 43 ^ e43 := base_le_pow (by omega) he43
  have h47 : 47 ≤ 47 ^ e47 := base_le_pow (by omega) he47
  have h73 : 73 ≤ 73 ^ e73 := base_le_pow (by omega) he73
  have h1 : 79 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have h2 : 83 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (by omega) ha2)
  have h3 : 89 ≤ p3 ^ a3 := le_trans hp3_lo (base_le_pow (by omega) ha3)
  have hr73 : 79 * 83 * 89 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hr47 : 73 * 79 * 83 * 89 ≤ 73 ^ e73 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    have : 73 * 79 * 83 * 89 = 73 * (79 * 83 * 89) := by ring
    rw [this]; exact Nat.mul_le_mul h73 hr73
  have hr43 : 47 * 73 * 79 * 83 * 89 ≤ 47 ^ e47 * (73 ^ e73 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by
    have : 47 * 73 * 79 * 83 * 89 = 47 * (73 * 79 * 83 * 89) := by ring
    rw [this]; exact Nat.mul_le_mul h47 hr47
  have hr23 : 43 * 47 * 73 * 79 * 83 * 89 ≤
      43 ^ e43 * (47 ^ e47 * (73 ^ e73 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))) := by
    have : 43 * 47 * 73 * 79 * 83 * 89 = 43 * (47 * 73 * 79 * 83 * 89) := by ring
    rw [this]; exact Nat.mul_le_mul h43 hr43
  have hr19 : 23 * 43 * 47 * 73 * 79 * 83 * 89 ≤
      23 ^ e23 * (43 ^ e43 * (47 ^ e47 * (73 ^ e73 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))) := by
    have : 23 * 43 * 47 * 73 * 79 * 83 * 89 = 23 * (43 * 47 * 73 * 79 * 83 * 89) := by ring
    rw [this]; exact Nat.mul_le_mul h23 hr23
  have hr3 : 19 * 23 * 43 * 47 * 73 * 79 * 83 * 89 ≤
      19 ^ e19 * (23 ^ e23 * (43 ^ e43 * (47 ^ e47 * (73 ^ e73 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))))) := by
    have : 19 * 23 * 43 * 47 * 73 * 79 * 83 * 89 = 19 * (23 * 43 * 47 * 73 * 79 * 83 * 89) := by ring
    rw [this]; exact Nat.mul_le_mul h19 hr19
  have hchk19 : checkE19 (7 * 3 ^ e3) (8 * sigmaPE 3 e3) = true := by
    by_cases h3_3 : e3 = 3
    · subst h3_3; exact shard_e3_3
    · by_cases h3_4 : e3 = 4
      · subst h3_4; exact shard_e3_4
      · by_cases h3_5 : e3 = 5
        · subst h3_5; exact shard_e3_5
        · by_cases h3_6 : e3 = 6
          · subst h3_6; exact shard_e3_6
          · have hlt3 : 7 * 3 ^ e3 * (19 ^ e19 * (23 ^ e23 * (43 ^ e43 * (47 ^ e47 * (73 ^ e73 *
                (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))))) < LIMIT := by
              have : 7 * 3 ^ e3 * (19 ^ e19 * (23 ^ e23 * (43 ^ e43 * (47 ^ e47 * (73 ^ e73 *
                  (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))))) = n := by rw [hn_eq]; ring
              omega
            exact checkExpLoop_sound (by norm_num) (by omega) hr3 hlt3 shard_e3_ge7
  have hlt19 : 7 * 3 ^ e3 * 19 ^ e19 * (23 ^ e23 * (43 ^ e43 * (47 ^ e47 * (73 ^ e73 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))))) < LIMIT := by
    have : 7 * 3 ^ e3 * 19 ^ e19 * (23 ^ e23 * (43 ^ e43 * (47 ^ e47 * (73 ^ e73 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))))) = n := by rw [hn_eq]; ring
    omega
  have hchk23 := checkExpLoop_sound (by norm_num) he19 hr19 hlt19 hchk19
  have hlt23 : 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * (43 ^ e43 * (47 ^ e47 * (73 ^ e73 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))) < LIMIT := by
    have : 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * (43 ^ e43 * (47 ^ e47 * (73 ^ e73 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))) = n := by rw [hn_eq]; ring
    omega
  have hchk43 := checkExpLoop_sound (by norm_num) he23 hr23 hlt23 hchk23
  have hlt43 : 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * (47 ^ e47 * (73 ^ e73 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))) < LIMIT := by
    have : 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * (47 ^ e47 * (73 ^ e73 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))) = n := by rw [hn_eq]; ring
    omega
  have hchk47 := checkExpLoop_sound (by norm_num) he43 hr43 hlt43 hchk43
  have hlt47 : 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * (73 ^ e73 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) < LIMIT := by
    have : 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * (73 ^ e73 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) = n := by rw [hn_eq]; ring
    omega
  have hchk73 := checkExpLoop_sound (by norm_num) he47 hr47 hlt47 hchk47
  have hlt73 : 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < LIMIT := by
    have : 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) = n := by rw [hn_eq]; ring
    omega
  have hchkP1 := checkExpLoop_sound (by norm_num) he73 hr73 hlt73 hchk73
  set M0 := 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73
  set S0 := 8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 *
    sigmaPE 47 e47 * sigmaPE 73 e73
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
  set p1_lo := nextOdd (max 79 (S0 / D0 + 1))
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
  have hS0_gt42 : 42 < S0 := by
    have hs3 : 27 ≤ sigmaPE 3 e3 := le_trans (by norm_num : 27 ≤ 3 ^ 3)
      (le_trans (Nat.pow_le_pow_right (by norm_num) he3) (sigmaPE_ge_pow 3 e3))
    have hp19 := sigmaPE_pos 19 e19
    have hp23 := sigmaPE_pos 23 e23
    have hp43 := sigmaPE_pos 43 e43
    have hp47 := sigmaPE_pos 47 e47
    have hp73 := sigmaPE_pos 73 e73
    have hm : 8 * 27 * 1 * 1 * 1 * 1 * 1 ≤ S0 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 8 hs3) hp19) hp23) hp43) hp47) hp73
    omega
  exact checkA1_sound ha1 ha2 ha3 hp2 hodd2 hp1_lo hp12 hp23 hM0_pos hS0_gt42 hdef1 hdef2 hgap hsigΔ hn_lt hf1

/- ### Part 5: Master theorem assembly -/

private lemma coprime_of_prime_gt {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    Nat.Coprime m p :=
  (hp.coprime_iff_not_dvd.mpr hnd).symm

private lemma main_contra
    {e3 e19 e23 e43 e47 e73 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he3 : 3 ≤ e3) (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he43 : 1 ≤ e43) (he47 : 1 ≤ e47) (he73 : 1 ≤ e73)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hcut : 75 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  have hp1_lo : 79 ≤ p1 := p1_ge_79 hp1 hodd1 hcut
  have hp2_lo : 83 ≤ p2 := p2_ge_83 hp1_lo hp12 hp2 hodd2
  have hp3_lo : 89 ≤ p3 := p3_ge_89 hp2_lo hp23 hp3 hodd3
  have h3p : Nat.Prime 3 := by norm_num
  have h7p : Nat.Prime 7 := by norm_num
  have h19p : Nat.Prime 19 := by norm_num
  have h23p : Nat.Prime 23 := by norm_num
  have h43p : Nat.Prime 43 := by norm_num
  have h47p : Nat.Prime 47 := by norm_num
  have h73p : Nat.Prime 73 := by norm_num
  have hcop3 : Nat.Coprime 7 (3 ^ e3) :=
    (coprime_of_prime_gt h3p (by norm_num)).pow_right e3
  have hnd19 : ¬ 19 ∣ 7 * 3 ^ e3 := by
    intro hd
    rcases h19p.dvd_mul.mp hd with h7 | h3
    · have := Nat.le_of_dvd (by norm_num) h7; omega
    · have := h19p.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop19 : Nat.Coprime (7 * 3 ^ e3) (19 ^ e19) :=
    (coprime_of_prime_gt h19p hnd19).pow_right e19
  have hnd23 : ¬ 23 ∣ 7 * 3 ^ e3 * 19 ^ e19 := by
    intro hd
    rcases h23p.dvd_mul.mp hd with h1 | h19
    · rcases h23p.dvd_mul.mp h1 with h7 | h3
      · have := Nat.le_of_dvd (by norm_num) h7; omega
      · have := h23p.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h23p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop23 : Nat.Coprime (7 * 3 ^ e3 * 19 ^ e19) (23 ^ e23) :=
    (coprime_of_prime_gt h23p hnd23).pow_right e23
  have hnd43 : ¬ 43 ∣ 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 := by
    intro hd
    rcases h43p.dvd_mul.mp hd with h1 | h23
    · rcases h43p.dvd_mul.mp h1 with h2 | h19
      · rcases h43p.dvd_mul.mp h2 with h7 | h3
        · have := Nat.le_of_dvd (by norm_num) h7; omega
        · have := h43p.dvd_of_dvd_pow h3; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h43p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h43p.dvd_of_dvd_pow h23; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop43 : Nat.Coprime (7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23) (43 ^ e43) :=
    (coprime_of_prime_gt h43p hnd43).pow_right e43
  have hnd47 : ¬ 47 ∣ 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 := by
    intro hd
    rcases h47p.dvd_mul.mp hd with h1 | h43
    · rcases h47p.dvd_mul.mp h1 with h2 | h23
      · rcases h47p.dvd_mul.mp h2 with h3 | h19
        · rcases h47p.dvd_mul.mp h3 with h7 | h3d
          · have := Nat.le_of_dvd (by norm_num) h7; omega
          · have := h47p.dvd_of_dvd_pow h3d; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := h47p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h47p.dvd_of_dvd_pow h23; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h47p.dvd_of_dvd_pow h43; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop47 : Nat.Coprime (7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43) (47 ^ e47) :=
    (coprime_of_prime_gt h47p hnd47).pow_right e47
  have hnd73 : ¬ 73 ∣ 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 := by
    intro hd
    rcases h73p.dvd_mul.mp hd with h1 | h47
    · rcases h73p.dvd_mul.mp h1 with h2 | h43
      · rcases h73p.dvd_mul.mp h2 with h3 | h23
        · rcases h73p.dvd_mul.mp h3 with h4 | h19
          · rcases h73p.dvd_mul.mp h4 with h7 | h3d
            · have := Nat.le_of_dvd (by norm_num) h7; omega
            · have := h73p.dvd_of_dvd_pow h3d; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := h73p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := h73p.dvd_of_dvd_pow h23; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h73p.dvd_of_dvd_pow h43; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h73p.dvd_of_dvd_pow h47; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop73 : Nat.Coprime (7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) (73 ^ e73) :=
    (coprime_of_prime_gt h73p hnd73).pow_right e73
  have hnd_pref : ∀ {q : ℕ}, q.Prime → 79 ≤ q →
      ¬ q ∣ 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 := by
    intro q hq hqlo hd
    rcases hq.dvd_mul.mp hd with h1 | h73
    · rcases hq.dvd_mul.mp h1 with h2 | h47
      · rcases hq.dvd_mul.mp h2 with h3 | h43
        · rcases hq.dvd_mul.mp h3 with h4 | h23
          · rcases hq.dvd_mul.mp h4 with h5 | h19
            · rcases hq.dvd_mul.mp h5 with h7 | h3d
              · have := Nat.le_of_dvd (by norm_num) h7; omega
              · have := hq.dvd_of_dvd_pow h3d; have := Nat.le_of_dvd (by norm_num) this; omega
            · have := hq.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := hq.dvd_of_dvd_pow h23; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hq.dvd_of_dvd_pow h43; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hq.dvd_of_dvd_pow h47; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hq.dvd_of_dvd_pow h73; have := Nat.le_of_dvd (by norm_num) this; omega
  set A0 := 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73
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
  have hsig7 : ∑ d ∈ (7 : ℕ).divisors, d = 8 := by decide
  have hsig0 : ∑ d ∈ A0.divisors, d =
      8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 *
      sigmaPE 47 e47 * sigmaPE 73 e73 := by
    dsimp only [A0]
    rw [sum_divisors_mul_coprime hcop73, sum_divisors_mul_coprime hcop47,
      sum_divisors_mul_coprime hcop43, sum_divisors_mul_coprime hcop23,
      sum_divisors_mul_coprime hcop19, sum_divisors_mul_coprime hcop3,
      hsig7,
      sum_divisors_prime_pow_eq_sigmaPE h3p e3,
      sum_divisors_prime_pow_eq_sigmaPE h19p e19,
      sum_divisors_prime_pow_eq_sigmaPE h23p e23,
      sum_divisors_prime_pow_eq_sigmaPE h43p e43,
      sum_divisors_prime_pow_eq_sigmaPE h47p e47,
      sum_divisors_prime_pow_eq_sigmaPE h73p e73]
  have hsig1 : ∑ d ∈ (A0 * p1 ^ a1).divisors, d =
      8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 *
      sigmaPE 47 e47 * sigmaPE 73 e73 * sigmaPE p1 a1 := by
    rw [sum_divisors_mul_coprime hcop1, hsig0, sum_divisors_prime_pow_eq_sigmaPE hp1 a1]
  have hsig2 : ∑ d ∈ (A0 * p1 ^ a1 * p2 ^ a2).divisors, d =
      8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 *
      sigmaPE 47 e47 * sigmaPE 73 e73 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    rw [sum_divisors_mul_coprime hcop2, hsig1, sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsig_eq : ∑ d ∈ n.divisors, d =
      8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 *
      sigmaPE 47 e47 * sigmaPE 73 e73 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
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
  have hdef0 : 8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 *
      sigmaPE 47 e47 * sigmaPE 73 e73 < 2 * A0 := by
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
  have hdef1 : 8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 *
      sigmaPE 47 e47 * sigmaPE 73 e73 * sigmaPE p1 a1 < 2 * (A0 * p1 ^ a1) := by
    have := deficient_iff_sum_divisors hA1_pos (hdef (A0 * p1 ^ a1) hA1_mem)
    rw [hsig1] at this; exact this
  have hA2_pos : 0 < A0 * p1 ^ a1 * p2 ^ a2 := by positivity
  have hA2_mem : A0 * p1 ^ a1 * p2 ^ a2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p3 ^ a3, hn_eq⟩, ?_⟩
    rw [hn_eq]
    calc A0 * p1 ^ a1 * p2 ^ a2 = A0 * p1 ^ a1 * p2 ^ a2 * 1 := (mul_one _).symm
      _ < A0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_lt_mul_of_pos_left hp3_pow_gt1 hA2_pos
  have hdef2 : 8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 *
      sigmaPE 47 e47 * sigmaPE 73 e73 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (A0 * p1 ^ a1 * p2 ^ a2) := by
    have := deficient_iff_sum_divisors hA2_pos (hdef (A0 * p1 ^ a1 * p2 ^ a2) hA2_mem)
    rw [hsig2] at this; exact this
  have hab : 2 * n < ∑ d ∈ n.divisors, d := abundant_iff_sum_divisors hn_pos hw.1
  have hgap : isGapDelta ((∑ d ∈ n.divisors, d) - 2 * n) = true :=
    delta_in_five_gaps he3 he19 he23 he43 he47 he73 ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
      hp1_lo hp2_lo hp3_lo hp12 hp23 hn_eq hsig_eq hn_lt hn_pos hab hw.2 hdef2
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hsigΔ : 8 * sigmaPE 3 e3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 *
      sigmaPE 47 e47 * sigmaPE 73 e73 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * n + Δ := by
    rw [← hsig_eq]; omega
  exact check_all_e3_sound he3 he19 he23 he43 he47 he73 ha1 ha2 ha3 hp1 hp2 hodd1 hodd2
    hp1_lo hp2_lo hp3_lo hp12 hp23 hn_eq hn_lt hdef0 hdef1 hdef2 hgap hsigΔ

end Erdos470Cutoff75H2_3_7_19_23_43_47_73

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p7, e7⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p19, e19⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p23, e23⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p43, e43⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p47, e47⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p73, e73⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  cases hxs with | cons hx3 h1 =>
  cases h1 with | cons hx7 h2 =>
  cases h2 with | cons hx19 h3 =>
  cases h3 with | cons hx23 h4 =>
  cases h4 with | cons hx43 h5 =>
  cases h5 with | cons hx47 h6 =>
  cases h6 with | cons hx73 _ =>
  rcases hx3 with ⟨_, rfl, h3e, _⟩
  rcases hx7 with ⟨_, rfl, _, h7e⟩; have h7e' : e7 = 1 := (h7e rfl).symm; subst h7e'
  rcases hx19 with ⟨_, rfl, h19e, _⟩
  rcases hx23 with ⟨_, rfl, h23e, _⟩
  rcases hx43 with ⟨_, rfl, h43e, _⟩
  rcases hx47 with ⟨_, rfl, h47e, _⟩
  rcases hx73 with ⟨_, rfl, h73e, _⟩
  dsimp only at h3e h19e h23e h43e h47e h73e
  rcases ys with _ | ⟨⟨y1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y3, a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3, hodd3, ha3, _⟩
  have hn_eq : n = 7 * 3 ^ e3 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 73 ^ e73 *
      y1 ^ a1 * y2 ^ a2 * y3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  exact Erdos470Cutoff75H2_3_7_19_23_43_47_73.main_contra h3e h19e h23e h43e h47e h73e
    ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3 hp1_lo hp12 hp23 hn_eq hn_lt hw hdef
