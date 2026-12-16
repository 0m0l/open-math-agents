import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1

/-!
# Cutoff-73 Closure for `[(3,1,true),(5,1,true),(13,1,false),(19,1,false),(41,1,false),(43,1,false),(53,1,false)]` + 3 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3`:
`closes [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(41,1,false),(43,1,false),(59,1,false)] 73 3 (10 ^ 21)`.

## Proof structure
1. **Boundary and size bounds:**
   - `73` is prime while `75, 77, 81` are composite, giving `73 ≤ p1`, `79 ≤ p2`, `83 ≤ p3`.
   - Monotone divisor-sum upper bounds give `p1 ≤ 125`; `n < 10^21` gives `p2 ≤ 188535` and `p3 ≤ 449943013`.
2. **Unconditional reduction to `σ(n) = 2 * n + 30`:**
   - `base3705_goodCov` covers `[0, 2965]` in `(3705).divisors` outside the nine gaps
     `{2, 7, 10, 11, 12, 26, 30, 46, 49}`.
   - Lifting via `goodCov_mul_res_pow` across `13^(e13 - 1)` and `19^(e19 - 1)`, then via
     `goodCov_mul_prime_pow` (`51 * p + 48 ≤ U`) across `41^e41`, `43^e43`, `59^e59`, `p1^a1`, `p2^a2`,
     and `p3^a3` yields `GoodCov n.divisors U8` with `3705 * U8 = 2965 * n`.
   - Proper-divisor deficiency of `n / p3^a3` and `83 ≤ p3` give `Δ = σ(n) - 2*n < (2/82)*n ≤ U8`,
     forcing `isGap Δ = true`.
   - Since `24 = σ(3) * σ(5) ∣ σ(n)`, `3 ∣ n`, and `Odd n`, we have `Δ % 12 = 6`, uniquely forcing `Δ = 30`.
3. **Kernel-certified finite elimination (`Δ = 30`):**
   - For all 145 surviving prefix exponent tuples `(e13, e19, e41, e43, e59)` with `n < 10^21`, dynamic
     `p2 ≤ 2 * S1 / D1 + 1` satisfies `p2 ≤ 182`.
   - Exact `p3 = (S2 - 30) / D2` (for `a3 = 1`) and `p3 = S2 / D2 + 1` (for `a3 ≥ 2`), checked via a generic
     exponent loop `checkExpLoop` and three compact `decide +kernel` shards (`e13 = 1`, `e13 = 2`, `e13 ≥ 3`),
     eliminates every remaining case cleanly in the standard Lean kernel.

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining reduction blob `ff9f4a21ff408db9ba3135f069a2f9aeb14514c6`.
- Adapts the `3705` subset-sum coverage and residue-table lifting from `@bdolan02`'s accepted
  cutoff-67 `3705` closure (`R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2`), and the pure-`ℕ` `sigmaPE` and
  `checkA1/A2/A3` certificate framework from `@bdolan02`'s accepted cutoff-73 (41,47,53) H4 and cutoff-69 (41,47,59) H2 closures.
- Proof formalization of `H3`: `@bdolan02`.
-/

namespace Erdos470Cutoff73H3_41_43_59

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

/- ### 2. Subset-sum coverage `GoodCov` from `3705 = 3 * 5 * 13 * 19` and lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 7 || s == 10 || s == 11 || s == 12 || s == 26 || s == 30 || s == 46 || s == 49

private lemma isGap_false_of_ge50 {s : ℕ} (hs : 50 ≤ s) : isGap s = false := by
  simp only [isGap, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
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

private def seed10List : List ℕ := [1, 3, 5, 13, 15, 19, 39, 57, 65, 95]

private def extra5List : List ℕ := [195, 247, 285, 741, 1235]

private lemma seed10_goodCov : GoodCov seed10List.toFinset 262 := by
  have hchk : (List.range 263).all
      (fun s => isGap s || canMake seed10List s) = true := by
    decide +kernel
  have hnd : seed10List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 263 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hU : 262 ≤ U) (hd_not : d ∉ D) (hd_le : d ≤ U - 49) :
    GoodCov (insert d D) (U + d) := by
  intro s hs hgap
  by_cases hsU : s ≤ U
  · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · have ht_lo : 50 ≤ s - d := by omega
    have ht_hi : s - d ≤ U := by omega
    rcases hcov (s - d) ht_hi (isGap_false_of_ge50 ht_lo) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 49) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hU : 262 ≤ U) (hnd : ds.Nodup)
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

private lemma base3705_goodCov : GoodCov (3705 : ℕ).divisors 2965 := by
  have hchk : checkInsertChain 262 extra5List = true := by decide
  have hnd : extra5List.Nodup := by decide
  have hdisj : ∀ d ∈ extra5List, d ∉ seed10List.toFinset := by decide
  have hsum : 262 + extra5List.sum = 2965 := by decide
  have hcov := goodCov_chain seed10_goodCov (le_refl 262) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed10List.toFinset ∪ extra5List.toFinset ⊆ (3705 : ℕ).divisors := by
    have hall : (seed10List ++ extra5List).all (fun d => decide (3705 % d = 0 ∧ d ≠ 0)) = true := by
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
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U) (hstep : 51 * p + 48 ≤ U) (e : ℕ) :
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
    · set t := 50 + (s - 50) % p
      have hmod_lt : (s - 50) % p < p := Nat.mod_lt _ hppos
      have ht1 : 50 ≤ t := by omega
      have ht2 : t ≤ U := by omega
      have hsub_ge : 50 * p ≤ s - t := by omega
      have hq_lo : 50 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have h1 : (s - t) % p = 0 := by
          have : s - t = (s - 50) - (s - 50) % p := by omega
          rw [this]
          have hdiv := Nat.div_add_mod (s - 50) p
          have : (s - 50) - (s - 50) % p = p * ((s - 50) / p) := by omega
          rw [this, Nat.mul_mod_right]
        have h2 := Nat.div_add_mod (s - t) p
        omega
      have htSum := hcov t ht2 (isGap_false_of_ge50 ht1)
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge50 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

private lemma goodCov_mul_res_pow {m r U p B : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hr_dvd : r ∣ m) (hnd : ¬ p ∣ r)
    (hres : ∀ j < p, ∃ s ≤ B, s % p = j ∧ HasSum r.divisors s)
    (hcov : GoodCov m.divisors U) (hstep : 50 * p + B ≤ U) (e : ℕ) :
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
      have hsub_ge : 50 * p ≤ s - t := by omega
      have hq_lo : 50 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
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
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge50 hq_lo)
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

private def res13Tbl : List (List ℕ) :=
  [[], [1], [15], [3], [1, 3], [5], [1, 5], [5, 15], [3, 5], [1, 3, 5],
   [3, 5, 15], [1, 3, 5, 15], [1, 5, 19]]

private def res19Tbl : List (List ℕ) :=
  [[], [1], [3, 5, 13], [3], [1, 3], [5], [1, 5], [1, 5, 39], [3, 5], [1, 3, 5],
   [1, 13, 15], [1, 13, 15, 39], [3, 13, 15], [13], [1, 13], [15], [3, 13], [1, 3, 13], [5, 13]]

private lemma res13_cover :
    ∀ j < 13, ∃ s ≤ 25, s % 13 = j ∧ HasSum (285 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 285 13 25 res13Tbl = true)

private lemma res19_cover :
    ∀ j < 19, ∃ s ≤ 68, s % 19 = j ∧ HasSum (195 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 195 19 68 res19Tbl = true)




/- ### Part 3: Boundary bounds, `p1 ≤ 125`, and unconditional reduction to `σ(n) = 2 * n + 30` -/

private lemma p2_ge_79 {p1 p2 : ℕ} (hp1_lo : 73 ≤ p1) (hp12 : p1 + 2 ≤ p2)
    (hp2 : p2.Prime) (hodd2 : Odd p2) :
    79 ≤ p2 := by
  have hne75 : p2 ≠ 75 := by
    intro h; rw [h] at hp2
    rcases hp2.eq_one_or_self_of_dvd 3 ⟨25, by norm_num⟩ with h1 | h2 <;> omega
  have hne77 : p2 ≠ 77 := by
    intro h; rw [h] at hp2
    rcases hp2.eq_one_or_self_of_dvd 7 ⟨11, by norm_num⟩ with h1 | h2 <;> omega
  rcases hodd2 with ⟨k, hk⟩
  omega

private lemma p3_ge_83 {p2 p3 : ℕ} (hp2_lo : 79 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp3 : p3.Prime) (hodd3 : Odd p3) :
    83 ≤ p3 := by
  have hne81 : p3 ≠ 81 := by
    intro h; rw [h] at hp3
    rcases hp3.eq_one_or_self_of_dvd 3 ⟨27, by norm_num⟩ with h1 | h2 <;> omega
  rcases hodd3 with ⟨k, hk⟩
  omega

private lemma not_dvd_3705 {p : ℕ} (hp : p.Prime) (hlo : 23 ≤ p) : ¬ p ∣ 3705 := by
  intro hd
  rcases hp.dvd_mul.mp (show p ∣ 15 * 247 by simpa using hd) with h15 | h243
  · have := Nat.le_of_dvd (by norm_num) h15; omega
  · rcases hp.dvd_mul.mp (show p ∣ 13 * 19 by simpa using h243) with h13 | h19
    · have := Nat.le_of_dvd (by norm_num) h13; omega
    · have := Nat.le_of_dvd (by norm_num) h19; omega

private lemma not_dvd_15 {p : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) : ¬ p ∣ 15 := by
  intro hd
  rcases hp.dvd_mul.mp (show p ∣ 3 * 5 by simpa using hd) with h3 | h5
  · have := Nat.le_of_dvd (by norm_num) h3; omega
  · have := Nat.le_of_dvd (by norm_num) h5; omega

private lemma p1_le_125
    {e13 e19 e41 e43 e59 a1 a2 a3 p1 p2 p3 n : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p1 ≤ 125 := by
  by_contra hgt
  have hp1_ge : 126 ≤ p1 := by omega
  have hr13 := sigmaPE_ratio_lt_of_ge (p := 13) (c := 13) (by omega) (le_refl 13) e13
  have hr19 := sigmaPE_ratio_lt_of_ge (p := 19) (c := 19) (by omega) (le_refl 19) e19
  have hr41 := sigmaPE_ratio_lt_of_ge (p := 41) (c := 41) (by omega) (le_refl 41) e41
  have hr43 := sigmaPE_ratio_lt_of_ge (p := 43) (c := 43) (by omega) (le_refl 43) e43
  have hr59 := sigmaPE_ratio_lt_of_ge (p := 59) (c := 59) (by omega) (le_refl 59) e59
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 126) (by omega) hp1_ge a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 128) (by omega) (by omega) a2
  have hrp3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 130) (by omega) (by omega) a3
  have hm1 := Nat.mul_lt_mul'' hr13 hr19
  have hm2 := Nat.mul_lt_mul'' hm1 hr41
  have hm3 := Nat.mul_lt_mul'' hm2 hr43
  have hm4 := Nat.mul_lt_mul'' hm3 hr59
  have hm5 := Nat.mul_lt_mul'' hm4 hrp1
  have hm6 := Nat.mul_lt_mul'' hm5 hrp2
  have hm7 := Nat.mul_lt_mul'' hm6 hrp3
  set D := 12 * 18 * 40 * 42 * 58 * 125 * 127 * 129
  set Q := 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hmul_lt : (∑ d ∈ n.divisors, d) * D < 2 * n * D := by
    have hlhs : (∑ d ∈ n.divisors, d) * D =
        24 * (sigmaPE 13 e13 * 12 * (sigmaPE 19 e19 * 18) * (sigmaPE 41 e41 * 40) *
          (sigmaPE 43 e43 * 42) * (sigmaPE 59 e59 * 58) *
          (sigmaPE p1 a1 * 125) * (sigmaPE p2 a2 * 127) * (sigmaPE p3 a3 * 129)) := by
      rw [hsig_eq]; dsimp only [D]; ring
    have hrhs_mid : 24 * (13 * 13 ^ e13 * (19 * 19 ^ e19) * (41 * 41 ^ e41) *
        (43 * 43 ^ e43) * (59 * 59 ^ e59) * (126 * p1 ^ a1) * (128 * p2 ^ a2) * (130 * p3 ^ a3)) =
        (24 * (13 * 19 * 41 * 43 * 59 * 126 * 128 * 130)) * Q := by
      dsimp only [Q]; ring
    have hlt1 : 24 * (sigmaPE 13 e13 * 12 * (sigmaPE 19 e19 * 18) * (sigmaPE 41 e41 * 40) *
        (sigmaPE 43 e43 * 42) * (sigmaPE 59 e59 * 58) *
        (sigmaPE p1 a1 * 125) * (sigmaPE p2 a2 * 127) * (sigmaPE p3 a3 * 129)) <
        (24 * (13 * 19 * 41 * 43 * 59 * 126 * 128 * 130)) * Q := by
      rw [← hrhs_mid]
      exact Nat.mul_lt_mul_of_pos_left hm7 (by norm_num)
    have hconst : 24 * (13 * 19 * 41 * 43 * 59 * 126 * 128 * 130) ≤ 2 * 15 * D := by
      dsimp only [D]; norm_num
    have hle2 : (24 * (13 * 19 * 41 * 43 * 59 * 126 * 128 * 130)) * Q ≤ 2 * n * D := by
      have hne : 2 * n * D = (2 * 15 * D) * Q := by
        rw [hn_eq]; dsimp only [Q, D]; ring
      rw [hne]
      exact Nat.mul_le_mul_right Q hconst
    rw [hlhs]
    exact lt_of_lt_of_le hlt1 hle2
  have hcontr := Nat.mul_lt_mul_of_pos_right hab (show 0 < D by dsimp only [D]; norm_num)
  omega

private lemma delta_le_of_mul_82_3705 {n S U : ℕ}
    (hmul : S * 82 < 2 * 83 * n) (hU : 3705 * U = 2965 * n) :
    S - 2 * n ≤ U := by omega

private lemma delta_mod12_eq_six {n S : ℕ} (hab : 2 * n < S)
    (h12 : 12 ∣ S) (h3 : 3 ∣ n) (hodd : Odd n) :
    (S - 2 * n) % 12 = 6 := by
  rcases h12 with ⟨q1, rfl⟩
  rcases h3 with ⟨q2, rfl⟩
  rcases hodd with ⟨m, hm⟩
  omega

private lemma eq_30_of_isGap_mod12 {d : ℕ} (hgap : isGap d = true) (hmod : d % 12 = 6) :
    d = 30 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  omega

private lemma delta_eq_30
    {e13 e19 e41 e43 e59 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43) (he59 : 1 ≤ e59)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 73 ≤ p1) (hp1_hi : p1 ≤ 125) (hp2_lo : 79 ≤ p2) (hp3_lo : 83 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hn_pos : 0 < n) (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (hnp : ¬ n.Pseudoperfect)
    (hdefA : 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2)) :
    ∑ d ∈ n.divisors, d = 2 * n + 30 := by
  set k13 := e13 - 1
  set k19 := e19 - 1
  have hk_eq : 15 * 13 ^ e13 * 19 ^ e19 = 3705 * 13 ^ k13 * 19 ^ k19 := by
    have h13 : e13 = 1 + k13 := by omega
    have h19 : e19 = 1 + k19 := by omega
    rw [h13, h19, pow_add, pow_add]; ring
  have h13p : Nat.Prime 13 := by norm_num
  have h19p : Nat.Prime 19 := by norm_num
  have h41p : Nat.Prime 41 := by norm_num
  have h43p : Nat.Prime 43 := by norm_num
  have h59p : Nat.Prime 59 := by norm_num
  have hpow13 : 1 ≤ 13 ^ k13 := Nat.one_le_pow k13 13 (by norm_num)
  have hpow19 : 1 ≤ 19 ^ k19 := Nat.one_le_pow k19 19 (by norm_num)
  have hpow41 : 41 ≤ 41 ^ e41 := base_le_pow (by omega) he41
  have hpow43 : 43 ≤ 43 ^ e43 := base_le_pow (by omega) he43
  have hpow59 : 59 ≤ 59 ^ e59 := base_le_pow (by omega) he59
  have hpow1 : 73 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have hpow2 : 79 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (by omega) ha2)
  have hpow3 : 83 ≤ p3 ^ a3 := le_trans hp3_lo (base_le_pow (by omega) ha3)
  have hn_eq' : n = 3705 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_eq, hk_eq]
  have hp2_hi : p2 ≤ 188535 := by
    by_contra hgt
    have h2 : 188536 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
    have h3 : 188536 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
    have hmul : 3705 * 1 * 1 * 41 * 43 * 59 * 73 * 188536 * 188536 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow13) hpow19) hpow41) hpow43) hpow59) hpow1) h2) h3
    have hbig : LIMIT ≤ 3705 * 1 * 1 * 41 * 43 * 59 * 73 * 188536 * 188536 := by norm_num [LIMIT]
    omega
  have hp3_hi : p3 ≤ 449943013 := by
    by_contra hgt
    have h3 : 449943014 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
    have hmul : 3705 * 1 * 1 * 41 * 43 * 59 * 73 * 79 * 449943014 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow13) hpow19) hpow41) hpow43) hpow59) hpow1) hpow2) h3
    have hbig : LIMIT ≤ 3705 * 1 * 1 * 41 * 43 * 59 * 73 * 79 * 449943014 := by norm_num [LIMIT]
    omega
  -- Lift 1: 13^k13
  have hc1 := goodCov_mul_res_pow (by norm_num) h13p (by norm_num : 285 ∣ 3705)
    (by norm_num : ¬ 13 ∣ 285) res13_cover base3705_goodCov (by norm_num) k13
  have hU1_ge : 2965 ≤ 2965 * 13 ^ k13 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
  -- Lift 2: 19^k19
  have hm1_pos : 0 < 3705 * 13 ^ k13 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  have hc2 := goodCov_mul_res_pow hm1_pos h19p (dvd_mul_of_dvd_left (by norm_num : 195 ∣ 3705) _)
    (by norm_num : ¬ 19 ∣ 195) res19_cover hc1 (by omega) k19
  have hU2_ge : 2965 ≤ 2965 * 13 ^ k13 * 19 ^ k19 :=
    le_trans hU1_ge (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))
  -- Lift 3: 41^e41
  have hm2_pos : 0 < 3705 * 13 ^ k13 * 19 ^ k19 := Nat.mul_pos hm1_pos (Nat.pow_pos (by norm_num))
  have hnd41 : ¬ 41 ∣ 3705 * 13 ^ k13 * 19 ^ k19 := by
    intro hd
    rcases h41p.dvd_mul.mp hd with h1 | h19
    · rcases h41p.dvd_mul.mp h1 with h3705 | h13
      · exact not_dvd_3705 h41p (by norm_num) h3705
      · have := h41p.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h41p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc3 := goodCov_mul_prime_pow hm2_pos h41p hnd41 hc2 (by omega) e41
  have hU3_ge : 2965 * 41 ≤ 2965 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 := Nat.mul_le_mul hU2_ge hpow41
  -- Lift 4: 43^e43
  have hm3_pos : 0 < 3705 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 := Nat.mul_pos hm2_pos (Nat.pow_pos (by norm_num))
  have hnd43 : ¬ 43 ∣ 3705 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 := by
    intro hd
    rcases h43p.dvd_mul.mp hd with h1 | h41
    · rcases h43p.dvd_mul.mp h1 with h2 | h19
      · rcases h43p.dvd_mul.mp h2 with h3705 | h13
        · exact not_dvd_3705 h43p (by norm_num) h3705
        · have := h43p.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h43p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h43p.dvd_of_dvd_pow h41; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc4 := goodCov_mul_prime_pow hm3_pos h43p hnd43 hc3 (by omega) e43
  have hU4_ge : 2965 * 41 * 43 ≤ 2965 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 :=
    Nat.mul_le_mul hU3_ge hpow43
  -- Lift 5: 59^e59
  have hm4_pos : 0 < 3705 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 :=
    Nat.mul_pos hm3_pos (Nat.pow_pos (by norm_num))
  have hnd59 : ¬ 59 ∣ 3705 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 := by
    intro hd
    rcases h59p.dvd_mul.mp hd with h1 | h43
    · rcases h59p.dvd_mul.mp h1 with h2 | h41
      · rcases h59p.dvd_mul.mp h2 with h3 | h19
        · rcases h59p.dvd_mul.mp h3 with h3705 | h13
          · exact not_dvd_3705 h59p (by norm_num) h3705
          · have := h59p.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := h59p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h59p.dvd_of_dvd_pow h41; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h59p.dvd_of_dvd_pow h43; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc5 := goodCov_mul_prime_pow hm4_pos h59p hnd59 hc4 (by omega) e59
  have hU5_ge : 2965 * 41 * 43 * 59 ≤ 2965 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 :=
    Nat.mul_le_mul hU4_ge hpow59
  have hnd_pref : ∀ {q : ℕ}, q.Prime → 73 ≤ q →
      ¬ q ∣ 3705 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 := by
    intro q hq hqlo hd
    rcases hq.dvd_mul.mp hd with h1 | h59
    · rcases hq.dvd_mul.mp h1 with h2 | h43
      · rcases hq.dvd_mul.mp h2 with h3 | h41
        · rcases hq.dvd_mul.mp h3 with h4 | h19
          · rcases hq.dvd_mul.mp h4 with h3705 | h13
            · exact not_dvd_3705 hq (by omega) h3705
            · have := hq.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := hq.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hq.dvd_of_dvd_pow h41; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hq.dvd_of_dvd_pow h43; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hq.dvd_of_dvd_pow h59; have := Nat.le_of_dvd (by norm_num) this; omega
  -- Lift 6: p1^a1
  have hm5_pos : 0 < 3705 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 :=
    Nat.mul_pos hm4_pos (Nat.pow_pos (by norm_num))
  have hc6 := goodCov_mul_prime_pow hm5_pos hp1 (hnd_pref hp1 hp1_lo) hc5 (by omega) a1
  have hU6_ge : 2965 * 41 * 43 * 59 * 73 ≤
      2965 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 :=
    Nat.mul_le_mul hU5_ge hpow1
  -- Lift 7: p2^a2
  have hm6_pos : 0 < 3705 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 :=
    Nat.mul_pos hm5_pos (Nat.pow_pos hp1.pos)
  have hnd_p2 : ¬ p2 ∣ 3705 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | hp1d
    · exact hnd_pref hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
  have hc7 := goodCov_mul_prime_pow hm6_pos hp2 hnd_p2 hc6 (by omega) a2
  have hU7_ge : 2965 * 41 * 43 * 59 * 73 * 79 ≤
      2965 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_le_mul hU6_ge hpow2
  -- Lift 8: p3^a3
  have hm7_pos : 0 < 3705 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_pos hm6_pos (Nat.pow_pos hp2.pos)
  have hnd_p3 : ¬ p3 ∣ 3705 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | hp2d
    · rcases hp3.dvd_mul.mp h1 with h2 | hp1d
      · exact hnd_pref hp3 (by omega) h2
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow hp2d; have := Nat.le_of_dvd (by omega) this; omega
  have hc8 := goodCov_mul_prime_pow hm7_pos hp3 hnd_p3 hc7 (by omega) a3
  set U8 := 2965 * 13 ^ k13 * 19 ^ k19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hU8_eq : 3705 * U8 = 2965 * n := by
    rw [hn_eq']; dsimp only [U8]; ring
  have hcov_n : GoodCov n.divisors U8 := by simpa [hn_eq'] using hc8
  have hmul_82 : (∑ d ∈ n.divisors, d) * 82 < 2 * 83 * n := by
    have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 83) (by omega) hp3_lo a3
    have hlhs : (∑ d ∈ n.divisors, d) * 82 =
        (24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
          sigmaPE p1 a1 * sigmaPE p2 a2) * (sigmaPE p3 a3 * 82) := by
      rw [hsig_eq]; ring
    have hrhs : 2 * 83 * n =
        (2 * (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2)) *
          (83 * p3 ^ a3) := by
      rw [hn_eq]; ring
    rw [hlhs, hrhs]; exact Nat.mul_lt_mul'' hdefA hr3
  have hDelta_le : (∑ d ∈ n.divisors, d) - 2 * n ≤ U8 := delta_le_of_mul_82_3705 hmul_82 hU8_eq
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
  have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]
    exact ⟨2 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have h3_n : 3 ∣ n := by
    rw [hn_eq]
    exact ⟨5 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by ring⟩
  have hodd_n : Odd n := by
    rw [hn_eq]
    have h15 : Odd 15 := ⟨7, by norm_num⟩
    have h13 : Odd 13 := ⟨6, by norm_num⟩
    have h19 : Odd 19 := ⟨9, by norm_num⟩
    have h41 : Odd 41 := ⟨20, by norm_num⟩
    have h43 : Odd 43 := ⟨21, by norm_num⟩
    have h59 : Odd 59 := ⟨29, by norm_num⟩
    exact (((((((h15.mul h13.pow).mul h19.pow).mul h41.pow).mul h43.pow).mul h59.pow).mul
      hodd1.pow).mul hodd2.pow).mul hodd3.pow
  have hmod12 : ((∑ d ∈ n.divisors, d) - 2 * n) % 12 = 6 :=
    delta_mod12_eq_six hab h12_sig h3_n hodd_n
  have hEq30 : (∑ d ∈ n.divisors, d) - 2 * n = 30 := eq_30_of_isGap_mod12 hgap hmod12
  omega

/- ### Part 4: Kernel-certified finite elimination for `σ(n) = 2 * n + 30` -/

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


private def smallPrimes71 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private def notDiv71 (p : ℕ) : Bool :=
  smallPrimes71.all (fun q => p % q != 0)

private lemma notDiv71_of_prime {p : ℕ} (hp : p.Prime) (hlo : 73 ≤ p) :
    notDiv71 p = true := by
  unfold notDiv71
  rw [List.all_eq_true]
  intro q hq
  have hq_bounds : 2 ≤ q ∧ q ≤ 71 := by
    have hall : smallPrimes71.all (fun x => decide (2 ≤ x ∧ x ≤ 71)) = true := by decide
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



private def p1List : List ℕ := candsStep2Chunk notDiv71 73 27
private def p2List : List ℕ := candsStep2Chunk notDiv71 79 52

private def checkDelta30 (A2 S2 D2 p2 : ℕ) : Bool :=
  if (S2 - 30) % D2 != 0 then true
  else
    let p3 := (S2 - 30) / D2
    !(p2 < p3 && A2 * p3 < LIMIT)

private def checkA3Loop (A2 S2 D2 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a3 => decide (LIMIT ≤ A2 * (p2 + 2) ^ a3)
  | fuel + 1, a3 =>
    if LIMIT ≤ A2 * (p2 + 2) ^ a3 then true
    else
      let okThis :=
        if a3 == 1 then
          if S2 ≤ D2 * (p2 + 2) then true
          else checkDelta30 A2 S2 D2 p2
        else
          if S2 ≤ D2 * (p2 + 1) then true
          else
            let p3 := S2 / D2 + 1
            let pa := p3 ^ a3
            !(p2 < p3 && A2 * pa < LIMIT && D2 * pa + 30 == S2 * sigmaPE p3 (a3 - 1))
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
        else checkA3Loop A2 S2 (2 * A2 - S2) p2 7 1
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
          let p2Cap := 2 * S1 / D1 + 1
          decide (p2Cap ≤ 182) &&
            p2List.all (fun p2 =>
              if p2 ≤ p1 || p2Cap < p2 then true else checkA2Loop A1 S1 p2 6 1)
      if okThis then checkA1Loop M0 S0 p1 fuel (a1 + 1) else false

private def checkP1All (M0 S0 : ℕ) : Bool :=
  if 2 * M0 ≤ S0 then true
  else p1List.all (fun p1 => checkA1Loop M0 S0 p1 6 1)

private def checkExpLoop (p minRest : ℕ) (cont : ℕ → ℕ → Bool) (M S : ℕ) : ℕ → ℕ → Bool
  | 0, e => decide (LIMIT ≤ M * p ^ e * minRest)
  | fuel + 1, e =>
    let Me := M * p ^ e
    if LIMIT ≤ Me * minRest then true
    else
      if cont Me (S * sigmaPE p e) then checkExpLoop p minRest cont M S fuel (e + 1)
      else false

private def checkE59 (M S : ℕ) : Bool :=
  checkExpLoop 59 (73 * 79 * 83) checkP1All M S 6 1
private def checkE43 (M S : ℕ) : Bool :=
  checkExpLoop 43 (59 * 73 * 79 * 83) checkE59 M S 6 1
private def checkE41 (M S : ℕ) : Bool :=
  checkExpLoop 41 (43 * 59 * 73 * 79 * 83) checkE43 M S 6 1
private def checkE19 (M S : ℕ) : Bool :=
  checkExpLoop 19 (41 * 43 * 59 * 73 * 79 * 83) checkE41 M S 7 1
private def checkOneE13 (e : ℕ) : Bool :=
  checkE19 (15 * 13 ^ e) (24 * sigmaPE 13 e)
private def checkE13Ge3 : Bool :=
  checkExpLoop 13 (19 * 41 * 43 * 59 * 73 * 79 * 83) checkE19 15 24 6 3

private lemma checkDelta30_sound
    {A2 S2 D2 p2 p3 : ℕ}
    (hD2 : 0 < D2) (hp23 : p2 + 2 ≤ p3)
    (hmain : D2 * p3 = S2 - 30) (hlt : A2 * p3 < LIMIT)
    (hchk : checkDelta30 A2 S2 D2 p2 = true) :
    False := by
  unfold checkDelta30 at hchk
  have hmod0 : (S2 - 30) % D2 = 0 := by rw [← hmain, mul_comm, Nat.mul_mod_left]
  have hnot_mod : ¬ ((S2 - 30) % D2 != 0) = true := by simp [hmod0]
  rw [if_neg hnot_mod] at hchk
  have hdiv : (S2 - 30) / D2 = p3 := by rw [← hmain, Nat.mul_div_right p3 hD2]
  rw [hdiv] at hchk
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
  rcases hchk with h1 | h2 <;> omega

private lemma checkA3_sound
    {A2 S2 p2 p3 a3 fuel a3_lo : ℕ}
    (ha3_ge : a3_lo ≤ a3) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S2 < 2 * A2) (h30_lt : 30 < S2)
    (hsig_eq : S2 * sigmaPE p3 a3 = 2 * (A2 * p3 ^ a3) + 30)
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
        else checkDelta30 A2 S2 D2 p2
      else
        if S2 ≤ D2 * (p2 + 1) then true
        else
          !(decide (p2 < S2 / D2 + 1) && decide (A2 * (S2 / D2 + 1) ^ a3_lo < LIMIT) &&
            (D2 * (S2 / D2 + 1) ^ a3_lo + 30 == S2 * sigmaPE (S2 / D2 + 1) (a3_lo - 1)))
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
        have hmain : D2 * p3 = S2 - 30 := by
          have h1 : S2 * (p3 + 1) = 2 * (A2 * p3) + 30 := by
            simpa [sigmaPE_one, pow_one, mul_assoc] using hsig_eq
          have h2 : (D2 + S2) * p3 = 2 * A2 * p3 := by rw [show D2 + S2 = 2 * A2 by omega]
          have h3 : D2 * p3 + 30 = S2 := by nlinarith
          omega
        have hnot_small : ¬ S2 ≤ D2 * (p2 + 2) := by
          have h1 : D2 * (p2 + 2) ≤ D2 * p3 := Nat.mul_le_mul_left D2 hp23
          omega
        rw [if_neg hnot_small] at hok
        have hlt1 : A2 * p3 < LIMIT := by simpa [pow_one] using hn_lt
        exact checkDelta30_sound hD2 hp23 hmain hlt1 hok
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
        have hmain : D2 * p3 ^ a3 + 30 = S2 * sigmaPE p3 (a3 - 1) := by
          have hsig_split : sigmaPE p3 a3 = sigmaPE p3 (a3 - 1) + p3 ^ a3 := by
            have : a3 = (a3 - 1) + 1 := by omega
            conv_lhs => rw [this, sigmaPE]
            rw [← this]
          rw [hsig_split] at hsig_eq
          have h2 : (D2 + S2) * p3 ^ a3 = 2 * A2 * p3 ^ a3 := by rw [show D2 + S2 = 2 * A2 by omega]
          nlinarith
        have hp3_eq : p3 = S2 / D2 + 1 := p3_eq_div_add_one hD2 (by omega) ha3_2 h30_lt hmain
        rw [← hp3_eq] at hok
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hok
        rcases hok with (h1 | h2) | h3
        · omega
        · omega
        · exact h3 hmain
    · exact ih (by omega) hnext

private lemma checkA2_sound
    {A1 S1 p2 p3 a2 a3 fuel a2_lo : ℕ}
    (ha2_ge : a2_lo ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2))
    (h30_lt : 30 < S1 * sigmaPE p2 a2)
    (hsig_eq : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (A1 * p2 ^ a2 * p3 ^ a3) + 30)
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
      else checkA3Loop (A1 * p2 ^ a2_lo) (S1 * sigmaPE p2 a2_lo)
        (2 * (A1 * p2 ^ a2_lo) - S1 * sigmaPE p2 a2_lo) p2 7 1
    have ⟨hok, hnext⟩ : okThis = true ∧ checkA2Loop A1 S1 p2 fuel (a2_lo + 1) = true := by
      by_cases h1 : okThis = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : a2 = a2_lo
    · subst heq
      dsimp only [okThis] at hok
      have hcond : ¬ 2 * (A1 * p2 ^ a2) ≤ S1 * sigmaPE p2 a2 := by omega
      rw [if_neg hcond] at hok
      exact checkA3_sound ha3_pos ha3_pos hp2_lo hp23 hdef2 h30_lt hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private lemma checkA1_sound
    {M0 S0 p1 p2 p3 a1 a2 a3 fuel a1_lo : ℕ}
    (ha1_ge : a1_lo ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_lo : 73 ≤ p1) (hp2_lo : 79 ≤ p2) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : S0 * sigmaPE p1 a1 < 2 * (M0 * p1 ^ a1))
    (hdef2 : S0 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M0 * p1 ^ a1 * p2 ^ a2))
    (h30_lt : 30 < S0 * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 30)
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
    set okThis :=
      if 2 * (M0 * p1 ^ a1_lo) ≤ S0 * sigmaPE p1 a1_lo then true
      else
        decide (2 * (S0 * sigmaPE p1 a1_lo) / (2 * (M0 * p1 ^ a1_lo) - S0 * sigmaPE p1 a1_lo) + 1 ≤ 182) &&
          p2List.all (fun p2 =>
            if (decide (p2 ≤ p1) ||
                decide (2 * (S0 * sigmaPE p1 a1_lo) / (2 * (M0 * p1 ^ a1_lo) - S0 * sigmaPE p1 a1_lo) + 1 < p2)) = true
            then true
            else checkA2Loop (M0 * p1 ^ a1_lo) (S0 * sigmaPE p1 a1_lo) p2 6 1)
    have ⟨hok, hnext⟩ : okThis = true ∧ checkA1Loop M0 S0 p1 fuel (a1_lo + 1) = true := by
      by_cases h1 : okThis = true
      · rw [if_pos h1] at hchk; exact ⟨h1, hchk⟩
      · rw [if_neg h1] at hchk; simp at hchk
    by_cases heq : a1 = a1_lo
    · subst heq
      dsimp only [okThis] at hok
      have hcond : ¬ 2 * (M0 * p1 ^ a1) ≤ S0 * sigmaPE p1 a1 := by omega
      rw [if_neg hcond] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨hcap_le, hall_p2⟩
      have hab : 2 * (M0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
          S0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
      have hp2_le_cap : p2 ≤ 2 * (S0 * sigmaPE p1 a1) / (2 * (M0 * p1 ^ a1) - S0 * sigmaPE p1 a1) + 1 :=
        p2_le_of_abundant (by omega) hp23 hdef1 hab
      have hnds2 : notDiv71 p2 = true := notDiv71_of_prime hp2 (by omega)
      have hmod2 : (p2 - 79) % 2 = 0 := by rcases hodd2 with ⟨k, hk⟩; omega
      have hp2_mem : p2 ∈ p2List :=
        mem_candsStep2Chunk hp2_lo (by omega) hmod2 hnds2
      have hchk_p2 := List.all_eq_true.mp hall_p2 p2 hp2_mem
      have hnot_skip : ¬ (decide (p2 ≤ p1) ||
          decide (2 * (S0 * sigmaPE p1 a1) / (2 * (M0 * p1 ^ a1) - S0 * sigmaPE p1 a1) + 1 < p2)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [if_neg hnot_skip] at hchk_p2
      exact checkA2_sound ha2_pos ha3_pos (by omega) hp23 hdef2 h30_lt hsig_eq hn_lt hchk_p2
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

private lemma shard_e13_1 : checkOneE13 1 = true := by decide +kernel
private lemma shard_e13_2 : checkOneE13 2 = true := by decide +kernel
private lemma shard_e13_ge3 : checkE13Ge3 = true := by decide +kernel

private lemma check_all_e13_sound
    {e13 e19 e41 e43 e59 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43) (he59 : 1 ≤ e59)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2)
    (hp1_lo : 73 ≤ p1) (hp1_hi : p1 ≤ 125) (hp2_lo : 79 ≤ p2) (hp3_lo : 83 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT)
    (hdef0 : 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 <
      2 * (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59))
    (hdef1 : 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
        sigmaPE p1 a1 <
      2 * (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1))
    (hdef2 : 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2))
    (hsig30 : 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * n + 30) :
    False := by
  have h19 : 19 ≤ 19 ^ e19 := base_le_pow (by omega) he19
  have h41 : 41 ≤ 41 ^ e41 := base_le_pow (by omega) he41
  have h43 : 43 ≤ 43 ^ e43 := base_le_pow (by omega) he43
  have h59 : 59 ≤ 59 ^ e59 := base_le_pow (by omega) he59
  have h1 : 73 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have h2 : 79 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (by omega) ha2)
  have h3 : 83 ≤ p3 ^ a3 := le_trans hp3_lo (base_le_pow (by omega) ha3)
  have hr59 : 73 * 79 * 83 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hr43 : 59 * 73 * 79 * 83 ≤ 59 ^ e59 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    have : 59 * 73 * 79 * 83 = 59 * (73 * 79 * 83) := by ring
    rw [this]; exact Nat.mul_le_mul h59 hr59
  have hr41 : 43 * 59 * 73 * 79 * 83 ≤ 43 ^ e43 * (59 ^ e59 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by
    have : 43 * 59 * 73 * 79 * 83 = 43 * (59 * 73 * 79 * 83) := by ring
    rw [this]; exact Nat.mul_le_mul h43 hr43
  have hr19 : 41 * 43 * 59 * 73 * 79 * 83 ≤
      41 ^ e41 * (43 ^ e43 * (59 ^ e59 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))) := by
    have : 41 * 43 * 59 * 73 * 79 * 83 = 41 * (43 * 59 * 73 * 79 * 83) := by ring
    rw [this]; exact Nat.mul_le_mul h41 hr41
  have hr13 : 19 * 41 * 43 * 59 * 73 * 79 * 83 ≤
      19 ^ e19 * (41 ^ e41 * (43 ^ e43 * (59 ^ e59 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))) := by
    have : 19 * 41 * 43 * 59 * 73 * 79 * 83 = 19 * (41 * 43 * 59 * 73 * 79 * 83) := by ring
    rw [this]; exact Nat.mul_le_mul h19 hr19
  have hchk19 : checkE19 (15 * 13 ^ e13) (24 * sigmaPE 13 e13) = true := by
    by_cases h13_1 : e13 = 1
    · subst h13_1; exact shard_e13_1
    · by_cases h13_2 : e13 = 2
      · subst h13_2; exact shard_e13_2
      · have hlt13 : 15 * 13 ^ e13 * (19 ^ e19 * (41 ^ e41 * (43 ^ e43 * (59 ^ e59 *
            (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))))) < LIMIT := by
          have : 15 * 13 ^ e13 * (19 ^ e19 * (41 ^ e41 * (43 ^ e43 * (59 ^ e59 *
              (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))))) = n := by rw [hn_eq]; ring
          omega
        exact checkExpLoop_sound (by norm_num) (by omega) hr13 hlt13 shard_e13_ge3
  have hlt19 : 15 * 13 ^ e13 * 19 ^ e19 * (41 ^ e41 * (43 ^ e43 * (59 ^ e59 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))) < LIMIT := by
    have : 15 * 13 ^ e13 * 19 ^ e19 * (41 ^ e41 * (43 ^ e43 * (59 ^ e59 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))) = n := by rw [hn_eq]; ring
    omega
  have hchk41 := checkExpLoop_sound (by norm_num) he19 hr19 hlt19 hchk19
  have hlt41 : 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * (43 ^ e43 * (59 ^ e59 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))) < LIMIT := by
    have : 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * (43 ^ e43 * (59 ^ e59 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3))) = n := by rw [hn_eq]; ring
    omega
  have hchk43 := checkExpLoop_sound (by norm_num) he41 hr41 hlt41 hchk41
  have hlt43 : 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * (59 ^ e59 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) < LIMIT := by
    have : 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * (59 ^ e59 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) = n := by rw [hn_eq]; ring
    omega
  have hchk59 := checkExpLoop_sound (by norm_num) he43 hr43 hlt43 hchk43
  have hlt59 : 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < LIMIT := by
    have : 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) = n := by rw [hn_eq]; ring
    omega
  have hchkP1 := checkExpLoop_sound (by norm_num) he59 hr59 hlt59 hchk59
  unfold checkP1All at hchkP1
  have hnot_ab0 : ¬ 2 * (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59) ≤
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 := by omega
  rw [if_neg hnot_ab0] at hchkP1
  have hmod1 : (p1 - 73) % 2 = 0 := by rcases hodd1 with ⟨k, hk⟩; omega
  have hp1_mem : p1 ∈ p1List := mem_candsStep2Chunk hp1_lo (by omega) hmod1 (notDiv71_of_prime hp1 hp1_lo)
  have hchkA1 := List.all_eq_true.mp hchkP1 p1 hp1_mem
  have h30_lt : 30 < 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
      sigmaPE p1 a1 * sigmaPE p2 a2 := by
    have hs13 : 14 ≤ sigmaPE 13 e13 := by
      have := sigmaPE_ratio_mono (p := 13) (by norm_num) he13
      have h1 : sigmaPE 13 1 = 14 := by decide
      have h2 : 13 ≤ 13 ^ e13 := base_le_pow (by omega) he13
      rw [h1, pow_one] at this; nlinarith
    have hp19 := sigmaPE_pos 19 e19
    have hp41 := sigmaPE_pos 41 e41
    have hp43 := sigmaPE_pos 43 e43
    have hp59 := sigmaPE_pos 59 e59
    have hpp1 := sigmaPE_pos p1 a1
    have hpp2 := sigmaPE_pos p2 a2
    have hm : 24 * 14 * 1 * 1 * 1 * 1 * 1 * 1 ≤
        24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
          sigmaPE p1 a1 * sigmaPE p2 a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 24 hs13) hp19) hp41) hp43) hp59) hpp1) hpp2
    omega
  rw [hn_eq] at hsig30 hn_lt
  exact checkA1_sound ha1 ha2 ha3 hp2 hodd2 hp1_lo hp2_lo hp12 hp23 hdef1 hdef2 h30_lt hsig30 hn_lt hchkA1

/- ### Part 5: Master theorem assembly -/

private lemma coprime_of_prime_gt {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    Nat.Coprime m p :=
  (hp.coprime_iff_not_dvd.mpr hnd).symm

private lemma main_contra
    {e13 e19 e41 e43 e59 a1 a2 a3 p1 p2 p3 n : ℕ}
    (he13 : 1 ≤ e13) (he19 : 1 ≤ e19) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43) (he59 : 1 ≤ e59)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 73 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  have hp2_lo : 79 ≤ p2 := p2_ge_79 hp1_lo hp12 hp2 hodd2
  have hp3_lo : 83 ≤ p3 := p3_ge_83 hp2_lo hp23 hp3 hodd3
  have h13p : Nat.Prime 13 := by norm_num
  have h19p : Nat.Prime 19 := by norm_num
  have h41p : Nat.Prime 41 := by norm_num
  have h43p : Nat.Prime 43 := by norm_num
  have h59p : Nat.Prime 59 := by norm_num
  have hcop13 : Nat.Coprime 15 (13 ^ e13) :=
    (coprime_of_prime_gt h13p (not_dvd_15 h13p (by norm_num))).pow_right e13
  have hnd19 : ¬ 19 ∣ 15 * 13 ^ e13 := by
    intro hd
    rcases h19p.dvd_mul.mp hd with h1 | h13
    · exact not_dvd_15 h19p (by norm_num) h1
    · have := h19p.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop19 : Nat.Coprime (15 * 13 ^ e13) (19 ^ e19) := (coprime_of_prime_gt h19p hnd19).pow_right e19
  have hnd41 : ¬ 41 ∣ 15 * 13 ^ e13 * 19 ^ e19 := by
    intro hd
    rcases h41p.dvd_mul.mp hd with h1 | h19
    · rcases h41p.dvd_mul.mp h1 with h15 | h13
      · exact not_dvd_15 h41p (by norm_num) h15
      · have := h41p.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h41p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop41 : Nat.Coprime (15 * 13 ^ e13 * 19 ^ e19) (41 ^ e41) := (coprime_of_prime_gt h41p hnd41).pow_right e41
  have hnd43 : ¬ 43 ∣ 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 := by
    intro hd
    rcases h43p.dvd_mul.mp hd with h1 | h41
    · rcases h43p.dvd_mul.mp h1 with h2 | h19
      · rcases h43p.dvd_mul.mp h2 with h15 | h13
        · exact not_dvd_15 h43p (by norm_num) h15
        · have := h43p.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h43p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h43p.dvd_of_dvd_pow h41; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop43 : Nat.Coprime (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41) (43 ^ e43) :=
    (coprime_of_prime_gt h43p hnd43).pow_right e43
  have hnd59 : ¬ 59 ∣ 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 := by
    intro hd
    rcases h59p.dvd_mul.mp hd with h1 | h43
    · rcases h59p.dvd_mul.mp h1 with h2 | h41
      · rcases h59p.dvd_mul.mp h2 with h3 | h19
        · rcases h59p.dvd_mul.mp h3 with h15 | h13
          · exact not_dvd_15 h59p (by norm_num) h15
          · have := h59p.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := h59p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h59p.dvd_of_dvd_pow h41; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h59p.dvd_of_dvd_pow h43; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop59 : Nat.Coprime (15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43) (59 ^ e59) :=
    (coprime_of_prime_gt h59p hnd59).pow_right e59
  have hnd_pref : ∀ {q : ℕ}, q.Prime → 73 ≤ q →
      ¬ q ∣ 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 := by
    intro q hq hqlo hd
    rcases hq.dvd_mul.mp hd with h1 | h59
    · rcases hq.dvd_mul.mp h1 with h2 | h43
      · rcases hq.dvd_mul.mp h2 with h3 | h41
        · rcases hq.dvd_mul.mp h3 with h4 | h19
          · rcases hq.dvd_mul.mp h4 with h15 | h13
            · exact not_dvd_15 hq (by omega) h15
            · have := hq.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := hq.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hq.dvd_of_dvd_pow h41; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hq.dvd_of_dvd_pow h43; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hq.dvd_of_dvd_pow h59; have := Nat.le_of_dvd (by norm_num) this; omega
  set A0 := 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59
  set A1 := A0 * p1 ^ a1
  set A2 := A1 * p2 ^ a2
  have hcop1 : Nat.Coprime A0 (p1 ^ a1) := (coprime_of_prime_gt hp1 (hnd_pref hp1 hp1_lo)).pow_right a1
  have hnd_p2 : ¬ p2 ∣ A1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | h2
    · exact hnd_pref hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop2 : Nat.Coprime A1 (p2 ^ a2) := (coprime_of_prime_gt hp2 hnd_p2).pow_right a2
  have hnd_p3 : ¬ p3 ∣ A2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · exact hnd_pref hp3 (by omega) h1'
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop3 : Nat.Coprime A2 (p3 ^ a3) := (coprime_of_prime_gt hp3 hnd_p3).pow_right a3
  have hsig15 : ∑ d ∈ (15 : ℕ).divisors, d = 24 := by decide
  have hsigA0 : ∑ d ∈ A0.divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 := by
    dsimp only [A0]
    rw [sum_divisors_mul_coprime hcop59, sum_divisors_mul_coprime hcop43,
      sum_divisors_mul_coprime hcop41, sum_divisors_mul_coprime hcop19,
      sum_divisors_mul_coprime hcop13, hsig15,
      sum_divisors_prime_pow_eq_sigmaPE h13p e13,
      sum_divisors_prime_pow_eq_sigmaPE h19p e19,
      sum_divisors_prime_pow_eq_sigmaPE h41p e41,
      sum_divisors_prime_pow_eq_sigmaPE h43p e43,
      sum_divisors_prime_pow_eq_sigmaPE h59p e59]
  have hsigA1 : ∑ d ∈ A1.divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
        sigmaPE p1 a1 := by
    dsimp only [A1]
    rw [sum_divisors_mul_coprime hcop1, hsigA0, sum_divisors_prime_pow_eq_sigmaPE hp1 a1]
  have hsigA2 : ∑ d ∈ A2.divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [A2]
    rw [sum_divisors_mul_coprime hcop2, hsigA1, sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsig_eq : ∑ d ∈ n.divisors, d =
      24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hn_eq, sum_divisors_mul_coprime hcop3, hsigA2, sum_divisors_prime_pow_eq_sigmaPE hp3 a3]
  have hA0_pos : 0 < A0 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num)
      (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))
  have hA1_pos : 0 < A1 := Nat.mul_pos hA0_pos (Nat.pow_pos hp1.pos)
  have hA2_pos : 0 < A2 := Nat.mul_pos hA1_pos (Nat.pow_pos hp2.pos)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hA2_pos (Nat.pow_pos hp3.pos)
  have hp1_gt1 : 1 < p1 ^ a1 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha1)
  have hp2_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha2)
  have hp3_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
  have hdef0 : 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 <
      2 * A0 := by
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
  have hdef1 : 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
      sigmaPE p1 a1 < 2 * A1 := by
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
  have hdef2 : 24 * sigmaPE 13 e13 * sigmaPE 19 e19 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE 59 e59 *
      sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * A2 := by
    have hA2_prop : A2 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p3 ^ a3, hn_eq⟩, ?_⟩
      rw [hn_eq]; exact lt_mul_of_one_lt_right hA2_pos hp3_gt1
    have h1 : ∑ d ∈ A2.properDivisors, d < A2 := hdef A2 hA2_prop
    have h2 : ∑ d ∈ A2.properDivisors, d + A2 = ∑ d ∈ A2.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A2)).symm
    rw [hsigA2] at h2; omega
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 : n < ∑ d ∈ n.properDivisors, d := hw.1
    have h2 : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
    omega
  have hp1_hi : p1 ≤ 125 := p1_le_125 hp12 hp23 hn_eq hsig_eq hab
  have hsig30_n : ∑ d ∈ n.divisors, d = 2 * n + 30 :=
    delta_eq_30 he13 he19 he41 he43 he59 ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
      hp1_lo hp1_hi hp2_lo hp3_lo hp12 hp23 hn_eq hsig_eq hn_lt hn_pos hab hw.2 hdef2
  rw [hsig_eq] at hsig30_n
  exact check_all_e13_sound he13 he19 he41 he43 he59 ha1 ha2 ha3 hp1 hp2 hodd1 hodd2
    hp1_lo hp1_hi hp2_lo hp3_lo hp12 hp23 hn_eq hn_lt hdef0 hdef1 hdef2 hsig30_n

end Erdos470Cutoff73H3_41_43_59

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p13, e13⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p19, e19⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p41, e41⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p43, e43⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p59, e59⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  cases hxs with | cons hx3 h1 =>
  cases h1 with | cons hx5 h2 =>
  cases h2 with | cons hx13 h3 =>
  cases h3 with | cons hx19 h4 =>
  cases h4 with | cons hx41 h5 =>
  cases h5 with | cons hx43 h6 =>
  cases h6 with | cons hx59 _ =>
  rcases hx3 with ⟨_, rfl, _, h3e⟩; have h3e' : e3 = 1 := (h3e rfl).symm; subst h3e'
  rcases hx5 with ⟨_, rfl, _, h5e⟩; have h5e' : e5 = 1 := (h5e rfl).symm; subst h5e'
  rcases hx13 with ⟨_, rfl, h13e, _⟩
  rcases hx19 with ⟨_, rfl, h19e, _⟩
  rcases hx41 with ⟨_, rfl, h41e, _⟩
  rcases hx43 with ⟨_, rfl, h43e, _⟩
  rcases hx59 with ⟨_, rfl, h59e, _⟩
  dsimp only at h13e h19e h41e h43e h59e
  rcases ys with _ | ⟨⟨y1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y3, a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3, hodd3, ha3, _⟩
  have hn_eq : n = 15 * 13 ^ e13 * 19 ^ e19 * 41 ^ e41 * 43 ^ e43 * 59 ^ e59 * y1 ^ a1 * y2 ^ a2 * y3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  exact Erdos470Cutoff73H3_41_43_59.main_contra h13e h19e h41e h43e h59e ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
    hp1_lo hp12 hp23 hn_eq hn_lt hw hdef
