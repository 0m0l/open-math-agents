import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-!
# Cutoff-45 Closure for `[(3,3,true),(7,1,false),(23,1,false),(31,1,false),(37,1,false),(43,1,false)]` + 3 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2`:
`closes [(3,3,true),(7,1,false),(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 45 3 (10^21)`.

## Proof structure
1. **Boundary and uniform tail bounds:**
   - `45` is composite and tail primes are odd, giving `47 ≤ p1`, `49 ≤ p2`, `51 ≤ p3`.
   - With `e3 = 3` fixed (`σ(3^3)/3^3 = 40/27`), the entire prefix abundancy is strictly bounded by
     `(40/27) * (7/6) * (23/22) * (31/30) * (37/36) * (43/42) = 1134383/577368 < 1.96475`, forcing `p1 ≤ 167`
     (only 25 primes in `p1List`). Size `n < 10^21` bounds `p2` and `p3`.
2. **Unconditional `GoodCov` lifting from `4347 = 3^3 * 7 * 23` to `Δ ∈ {2, 6, 14, 18}`:**
   - `base4347_goodCov` covers `[0, 3314]` in `(4347).divisors` outside `{2, 5, 6, 14, 15, 18}`
     (from a 9-element seed `[1, 3, 7, 9, 21, 23, 27, 63, 69]` + 6-step chain `[161, 189, 207, 483, 621, 1449]`).
   - Lifting via `goodCov_mul_res_pow` across `7^(e7 - 1)` (residue witnesses `≤ 13` in `(621).divisors`)
     and `23^(e23 - 1)` (residue witnesses `≤ 41` in `(189).divisors`), then via `goodCov_mul_prime_pow`
     (`20 * p + 17 ≤ U`, >9× margin on `p3`) across `31^e31`, `37^e37`, `43^e43`, `p1^a1`, `p2^a2`, `p3^a3`
     yields `GoodCov n.divisors U8` with `4347 * U8 = 3314 * n`.
   - Deficiency of `n / p3^a3` and `51 ≤ p3` give `Δ < (2/50) * n ≤ U8`, forcing `isGap Δ = true`.
   - Since `4 ∣ σ(3^3) = 40 ∣ σ(n)` and `Odd n`, `Δ % 4 = 2`, leaving `Δ ∈ {2, 6, 14, 18}`.
3. **Unitary-divisor GCD pruning (`Nat.gcd M_k S_k ∣ Δ`) + zero-`Nat.sqrt` 3-shard certificate:**
   - For any unitary divisor `M_k ∣ n` with `S_k = σ(M_k) ∣ σ(n)`, `Nat.gcd M_k S_k ∣ Δ`.
   - Filtering the 4-bit delta mask `{2, 6, 14, 18}` by `Nat.gcd` at prefix, `(p1, a1)`, and `(p2, a2)` levels
     together with `4 * M1 * S1^2 < D1^2 * 10^21` reduces the entire search space from `33,799` to just
     `4,726` `notDiv43`-filtered `p2` checks (`1,911` modulo checks, `569` `a2 ≥ 2` checks, `94` active `a3 ≥ 2` checks)
     with zero `Nat.sqrt` calls.
   - Three balanced `decide +kernel` shards (`e7 ∈ {1, 2}`, `e7 = 3`, `e7 ≥ 4`) certify no solution exists.

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining reduction blob `72c98c7ac3e7a04cbdf6d028dc003e4b2329f538`.
- Adapts pure-`ℕ` `sigmaPE`, `GoodCov` lifting, `bound_4_M1_S1_sq`, `mod_eq_zero_a2_1_a3_1`, and `unique_p3_ge2`
  from `@bdolan02`'s accepted cutoff-63 `(41,53,59)` H4 proof and preserved cutoff-49 H2 draft lemmas.
- Proof formalization of `H2`: `@bdolan02`.
-/

namespace Erdos470Cutoff45H2_3_7_23_31_37_43

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE`, monotonicity, and pseudoperfect helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih => simp only [sigmaPE]; omega

private lemma nat_mul_lt_mul {a b c d : ℕ} (h1 : a < b) (h2 : c < d) : a * c < b * d :=
  Nat.mul_lt_mul_of_lt_of_lt h1 h2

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

private lemma sigmaPE_succ_eq (p k : ℕ) :
    sigmaPE p k * p + 1 = sigmaPE p (k + 1) := by
  induction k with
  | zero => simp [sigmaPE, add_comm]
  | succ m ih =>
    rw [sigmaPE, add_mul, show sigmaPE p m * p + p ^ (m + 1) * p + 1 =
      (sigmaPE p m * p + 1) + p ^ (m + 1) * p by ring, ih, ← pow_succ]
    rfl

private lemma sigmaPE_ge_pow_add_one {p e : ℕ} (he : 1 ≤ e) :
    p ^ e + 1 ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    rw [sigmaPE]
    have hpos : 1 ≤ sigmaPE p k := sigmaPE_pos p k
    omega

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

private lemma sigmaPE_ge_add_one_mul_pow_pred {p a : ℕ} (hp : 1 < p) (ha : 1 ≤ a) :
    (p + 1) * p ^ (a - 1) ≤ sigmaPE p a := by
  have h1 := sigmaPE_ratio_mono hp ha
  rw [sigmaPE_one, pow_one] at h1
  have hpow : p ^ a = p * p ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow] at h1
  have h2 : (p + 1) * p ^ (a - 1) * p ≤ sigmaPE p a * p := by
    calc (p + 1) * p ^ (a - 1) * p = (p + 1) * (p * p ^ (a - 1)) := by ring
      _ ≤ sigmaPE p a * p := h1
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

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

private lemma coprime_of_prime_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    Nat.Coprime p q :=
  (Nat.coprime_primes hp hq).mpr (by omega)

private lemma not_dvd_of_coprime_prime {m p : ℕ} (hp : p.Prime) (hc : Nat.Coprime m p) : ¬ p ∣ m :=
  fun hd => hp.not_dvd_one (hc.symm.dvd_of_dvd_mul_left (by simpa using hd))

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

/- ### Part 2: Subset-sum coverage `GoodCov` from `4347 = 3^3 * 7 * 23` and lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 5 || s == 6 || s == 14 || s == 15 || s == 18

private lemma isGap_false_of_ge19 {s : ℕ} (hs : 19 ≤ s) : isGap s = false := by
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

private def seed9List : List ℕ := [1, 3, 7, 9, 21, 23, 27, 63, 69]

private def extra6List : List ℕ := [161, 189, 207, 483, 621, 1449]

private lemma seed9_goodCov : GoodCov seed9List.toFinset 204 := by
  have hchk : (List.range 205).all
      (fun s => isGap s || canMake seed9List s) = true := by
    decide +kernel
  have hnd : seed9List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 205 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hU : 204 ≤ U) (hd_not : d ∉ D) (hd_le : d ≤ U - 18) :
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
    (hcov : GoodCov D U) (hU : 204 ≤ U) (hnd : ds.Nodup)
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

private lemma base4347_goodCov : GoodCov (4347 : ℕ).divisors 3314 := by
  have hchk : checkInsertChain 204 extra6List = true := by decide
  have hnd : extra6List.Nodup := by decide
  have hdisj : ∀ d ∈ extra6List, d ∉ seed9List.toFinset := by decide
  have hsum : 204 + extra6List.sum = 3314 := by decide
  have hcov := goodCov_chain seed9_goodCov (le_refl 204) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed9List.toFinset ∪ extra6List.toFinset ⊆ (4347 : ℕ).divisors := by
    have hall : (seed9List ++ extra6List).all (fun d => decide (4347 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed9List ++ extra6List := by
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
        have h1 : (s - t) % p = 0 := by
          have hs' : s = p * (s / p) + s % p := (Nat.div_add_mod s p).symm
          have ht' : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
          have hsub : s - t = p * (s / p - t / p) := by
            rw [Nat.mul_sub_left_distrib]; omega
          rw [hsub, Nat.mul_mod_right]
        have h2 := Nat.div_add_mod (s - t) p
        omega
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge19 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hR_sub hMe_sub), hSsum⟩

private def div621List : List ℕ := [1, 3, 9, 23]

private def res7Table : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 9), (3, 3), (4, 4), (5, 12), (6, 13)]

private lemma res7_cover :
    ∀ j < 7, ∃ s ≤ 13, s % 7 = j ∧ HasSum (621 : ℕ).divisors s := by
  have hchk : (List.range 7).all (fun j =>
      res7Table.any (fun p => decide (p.1 = j ∧ p.2 ≤ 13 ∧ p.2 % 7 = j) &&
        canMake div621List p.2)) = true := by
    decide +kernel
  have hnd : div621List.Nodup := by decide
  have hsub : div621List.toFinset ⊆ (621 : ℕ).divisors := by
    have hall : div621List.all (fun d => decide (621 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro j hj
  have h1 := List.all_eq_true.mp hchk j (List.mem_range.mpr hj)
  rcases List.any_eq_true.mp h1 with ⟨⟨_, s⟩, _, hcond⟩
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨_, hsle, hsmod⟩, hmk⟩
  rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
  exact ⟨s, hsle, hsmod, ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩⟩

private def div189List : List ℕ := [1, 3, 7, 9, 21, 27]

private def res23Table : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 25), (3, 3), (4, 4), (5, 28), (6, 29), (7, 7), (8, 8), (9, 9),
   (10, 10), (11, 11), (12, 12), (13, 13), (14, 37), (15, 38), (16, 16), (17, 17),
   (18, 41), (19, 19), (20, 20), (21, 21), (22, 22)]

private lemma res23_cover :
    ∀ j < 23, ∃ s ≤ 41, s % 23 = j ∧ HasSum (189 : ℕ).divisors s := by
  have hchk : (List.range 23).all (fun j =>
      res23Table.any (fun p => decide (p.1 = j ∧ p.2 ≤ 41 ∧ p.2 % 23 = j) &&
        canMake div189List p.2)) = true := by
    decide +kernel
  have hnd : div189List.Nodup := by decide
  have hsub : div189List.toFinset ⊆ (189 : ℕ).divisors := by
    have hall : div189List.all (fun d => decide (189 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro j hj
  have h1 := List.all_eq_true.mp hchk j (List.mem_range.mpr hj)
  rcases List.any_eq_true.mp h1 with ⟨⟨_, s⟩, _, hcond⟩
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨_, hsle, hsmod⟩, hmk⟩
  rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
  exact ⟨s, hsle, hsmod, ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩⟩

/- ### Part 3: Pure-`ℕ` arithmetic helpers for `Δ ∈ {2, 6, 14, 18}`, `gcd` pruning, and exact bounds -/

private lemma delta_mul50_of_sigma_lt {n σ Δ : ℕ}
    (hΔ : σ = 2 * n + Δ) (h1 : σ * 50 < 2 * n * 51) : 50 * Δ < 2 * n := by
  omega

private lemma delta_le_of_mul_50_4347 {n U8 Δ : ℕ}
    (hU8 : 4347 * U8 = 3314 * n) (hΔ : 50 * Δ < 2 * n) :
    Δ ≤ U8 ∧ Δ < n := by
  omega

private lemma delta_mod4_eq_two {n σ Δ : ℕ}
    (h4σ : 4 ∣ σ) (hodd : Odd n) (hΔ : σ = 2 * n + Δ) :
    Δ % 4 = 2 := by
  rcases h4σ with ⟨a, ha⟩
  rcases hodd with ⟨b, hb⟩
  omega

private lemma eq_of_isGap_mod4 {Δ : ℕ}
    (hgap : isGap Δ = true) (hmod : Δ % 4 = 2) :
    Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  omega

private lemma gcd_dvd_delta {M S n σ Δ : ℕ}
    (hM : M ∣ n) (hS : S ∣ σ) (hσ : σ = 2 * n + Δ) :
    Nat.gcd M S ∣ Δ := by
  have hg1 : Nat.gcd M S ∣ 2 * n := dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left M S) hM) 2
  have hg2 : Nat.gcd M S ∣ 2 * n + Δ := hσ ▸ dvd_trans (Nat.gcd_dvd_right M S) hS
  exact (Nat.dvd_add_right hg1).mp hg2

private def maskHas (mask Δ : ℕ) : Prop :=
  (Δ = 2 ∧ mask % 2 = 1) ∨ (Δ = 6 ∧ (mask / 2) % 2 = 1) ∨
    (Δ = 14 ∧ (mask / 4) % 2 = 1) ∨ (Δ = 18 ∧ (mask / 8) % 2 = 1)

private def filterMask (mask g : ℕ) : ℕ :=
  (if mask % 2 == 1 && 2 % g == 0 then 1 else 0) +
  (if (mask / 2) % 2 == 1 && 6 % g == 0 then 2 else 0) +
  (if (mask / 4) % 2 == 1 && 14 % g == 0 then 4 else 0) +
  (if (mask / 8) % 2 == 1 && 18 % g == 0 then 8 else 0)

private lemma maskHas_15 {Δ : ℕ} (h : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) :
    maskHas 15 Δ := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [maskHas]

private lemma maskHas_ne_zero {mask Δ : ℕ} (h : maskHas mask Δ) : mask ≠ 0 := by
  rcases h with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

private lemma maskHas_bounds {mask Δ : ℕ} (h : maskHas mask Δ) : 0 < Δ ∧ Δ ≤ 18 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

private lemma maskHas_filterMask {mask g Δ : ℕ} (hm : maskHas mask Δ) (hg : g ∣ Δ) :
    maskHas (filterMask mask g) Δ := by
  have hmod : Δ % g = 0 := Nat.mod_eq_zero_of_dvd hg
  dsimp [filterMask]
  rcases hm with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · left
    refine ⟨rfl, ?_⟩
    have ha : (mask % 2 == 1 && 2 % g == 0) = true := by simp [h1, hmod]
    rw [ha, if_pos rfl]
    split_ifs <;> omega
  · right; left
    refine ⟨rfl, ?_⟩
    have ha : ((mask / 2) % 2 == 1 && 6 % g == 0) = true := by simp [h1, hmod]
    rw [ha, if_pos rfl]
    split_ifs <;> omega
  · right; right; left
    refine ⟨rfl, ?_⟩
    have ha : ((mask / 4) % 2 == 1 && 14 % g == 0) = true := by simp [h1, hmod]
    rw [ha, if_pos rfl]
    split_ifs <;> omega
  · right; right; right
    refine ⟨rfl, ?_⟩
    have ha : ((mask / 8) % 2 == 1 && 18 % g == 0) = true := by simp [h1, hmod]
    rw [ha, if_pos rfl]
    split_ifs <;> omega

private lemma bound_M2_S2_D2 {M2 S2 p3 a3 Δ : ℕ}
    (_hM2pos : 0 < M2) (ha3 : 1 ≤ a3) (hΔ : Δ ≤ 18)
    (hS2def : S2 < 2 * M2)
    (hnlt : M2 * p3 ^ a3 < LIMIT)
    (hσ : S2 * sigmaPE p3 a3 = 2 * (M2 * p3 ^ a3) + Δ) :
    M2 * (S2 - 18) < (2 * M2 - S2) * LIMIT := by
  set D2 := 2 * M2 - S2
  have hge : p3 ^ a3 + 1 ≤ sigmaPE p3 a3 := sigmaPE_ge_pow_add_one ha3
  have h1 : S2 * (p3 ^ a3 + 1) ≤ S2 * sigmaPE p3 a3 := Nat.mul_le_mul_left S2 hge
  have h2 : S2 ≤ D2 * p3 ^ a3 + Δ := by
    have hD2 : D2 * p3 ^ a3 + S2 * p3 ^ a3 = 2 * M2 * p3 ^ a3 := by
      rw [← add_mul, show D2 + S2 = 2 * M2 by omega]
    have hmul : S2 * (p3 ^ a3 + 1) = S2 * p3 ^ a3 + S2 := by ring
    have hassoc : 2 * (M2 * p3 ^ a3) = 2 * M2 * p3 ^ a3 := by ring
    omega
  have h3 : S2 - 18 ≤ D2 * p3 ^ a3 := by omega
  have h4 : M2 * (S2 - 18) ≤ D2 * (M2 * p3 ^ a3) := by
    calc M2 * (S2 - 18) ≤ M2 * (D2 * p3 ^ a3) := Nat.mul_le_mul_left M2 h3
      _ = D2 * (M2 * p3 ^ a3) := by ring
  have hD2pos : 0 < D2 := by omega
  exact lt_of_le_of_lt h4 (Nat.mul_lt_mul_of_pos_left hnlt hD2pos)

private lemma bound_p2_quad {M1 S1 p2 a2 p3 a3 Δ : ℕ}
    (hM1pos : 0 < M1) (hp2 : 1 < p2) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (hΔ : Δ ≤ 18)
    (hS1def : S1 < 2 * M1)
    (hS2def : S1 * sigmaPE p2 a2 < 2 * (M1 * p2 ^ a2))
    (hnlt : M1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hσ : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (M1 * p2 ^ a2 * p3 ^ a3) + Δ) :
    S1 < (2 * M1 - S1) * p2 ∧
      M1 * p2 * (S1 * (p2 + 1) - 18) < ((2 * M1 - S1) * p2 - S1) * LIMIT := by
  set D1 := 2 * M1 - S1
  set M2 := M1 * p2 ^ a2
  set S2 := S1 * sigmaPE p2 a2
  have hM2pos : 0 < M2 := Nat.mul_pos hM1pos (Nat.pow_pos (by omega))
  have hM2 := bound_M2_S2_D2 hM2pos ha3 hΔ hS2def hnlt hσ
  have hp2_pow_pos : 0 < p2 ^ (a2 - 1) := Nat.pow_pos (by omega)
  have hpow_split : p2 ^ a2 = p2 * p2 ^ (a2 - 1) := by
    conv_lhs => rw [show a2 = (a2 - 1) + 1 by omega, pow_succ]
    ring
  have hsig_ge : (p2 + 1) * p2 ^ (a2 - 1) ≤ sigmaPE p2 a2 :=
    sigmaPE_ge_add_one_mul_pow_pred hp2 ha2
  have hS2_ge : S1 * (p2 + 1) * p2 ^ (a2 - 1) ≤ S2 := by
    calc S1 * (p2 + 1) * p2 ^ (a2 - 1) = S1 * ((p2 + 1) * p2 ^ (a2 - 1)) := by ring
      _ ≤ S1 * sigmaPE p2 a2 := Nat.mul_le_mul_left S1 hsig_ge
  have hD1_eq : D1 + S1 = 2 * M1 := by omega
  have hS1_lt : S1 < D1 * p2 := by
    have hlt1 : S1 * (p2 + 1) * p2 ^ (a2 - 1) < 2 * M1 * p2 * p2 ^ (a2 - 1) := by
      have h2M2 : 2 * M2 = 2 * M1 * p2 * p2 ^ (a2 - 1) := by
        dsimp [M2]; rw [hpow_split]; ring
      exact lt_of_le_of_lt hS2_ge (h2M2 ▸ hS2def)
    have hlt2 : S1 * (p2 + 1) < 2 * M1 * p2 := Nat.lt_of_mul_lt_mul_right hlt1
    have h1 : 2 * M1 * p2 = D1 * p2 + S1 * p2 := by rw [← hD1_eq]; ring
    have h2 : S1 * (p2 + 1) = S1 * p2 + S1 := by ring
    omega
  refine ⟨hS1_lt, ?_⟩
  have hD2_le : 2 * M2 - S2 ≤ (D1 * p2 - S1) * p2 ^ (a2 - 1) := by
    have h2M2 : 2 * M2 = (D1 * p2 + S1 * p2) * p2 ^ (a2 - 1) := by
      dsimp [M2]; rw [hpow_split, ← mul_assoc, ← mul_assoc, ← hD1_eq]; ring
    have hS1p : S1 * (p2 + 1) * p2 ^ (a2 - 1) = (S1 * p2 + S1) * p2 ^ (a2 - 1) := by ring
    have hdiff : (D1 * p2 - S1) * p2 ^ (a2 - 1) + (S1 * p2 + S1) * p2 ^ (a2 - 1) =
        (D1 * p2 + S1 * p2) * p2 ^ (a2 - 1) := by
      rw [← add_mul]
      have : D1 * p2 - S1 + (S1 * p2 + S1) = D1 * p2 + S1 * p2 := by omega
      rw [this]
    omega
  have hS2_sub_ge : (S1 * (p2 + 1) - 18) * p2 ^ (a2 - 1) ≤ S2 - 18 := by
    by_cases hle : 18 ≤ S1 * (p2 + 1)
    · have h18 : 18 ≤ 18 * p2 ^ (a2 - 1) := Nat.le_mul_of_pos_right 18 hp2_pow_pos
      have hmul : (S1 * (p2 + 1) - 18) * p2 ^ (a2 - 1) + 18 * p2 ^ (a2 - 1) =
          S1 * (p2 + 1) * p2 ^ (a2 - 1) := by rw [← add_mul, Nat.sub_add_cancel hle]
      omega
    · have h0 : S1 * (p2 + 1) - 18 = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0, zero_mul]
      exact Nat.zero_le _
  have hM2_ge : M1 * p2 ≤ M2 := by
    calc M1 * p2 ≤ M1 * p2 * p2 ^ (a2 - 1) := Nat.le_mul_of_pos_right (M1 * p2) hp2_pow_pos
      _ = M2 := by dsimp [M2]; rw [hpow_split]; ring
  have hchain : M1 * p2 * (S1 * (p2 + 1) - 18) * p2 ^ (a2 - 1) <
      (D1 * p2 - S1) * LIMIT * p2 ^ (a2 - 1) := by
    calc M1 * p2 * (S1 * (p2 + 1) - 18) * p2 ^ (a2 - 1)
        = (M1 * p2) * ((S1 * (p2 + 1) - 18) * p2 ^ (a2 - 1)) := by ring
      _ ≤ M2 * (S2 - 18) := Nat.mul_le_mul hM2_ge hS2_sub_ge
      _ < (2 * M2 - S2) * LIMIT := hM2
      _ ≤ ((D1 * p2 - S1) * p2 ^ (a2 - 1)) * LIMIT := Nat.mul_le_mul_right LIMIT hD2_le
      _ = (D1 * p2 - S1) * LIMIT * p2 ^ (a2 - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hchain

private lemma bound_4_M1_S1_sq {M1 S1 D1 p2 : ℕ}
    (hS1_ge : 18 ≤ S1) (hS1_lt : S1 < D1 * p2)
    (hquad : M1 * p2 * (S1 * (p2 + 1) - 18) < (D1 * p2 - S1) * LIMIT) :
    4 * M1 * S1 ^ 2 < D1 ^ 2 * LIMIT := by
  by_cases hM1z : M1 = 0
  · subst hM1z
    have hD1pos : 0 < D1 := by
      by_contra h0
      have : D1 = 0 := by omega
      subst this; simp at hS1_lt
    simp only [mul_zero, zero_mul]
    exact Nat.mul_pos (Nat.pow_pos hD1pos) (by norm_num [LIMIT])
  have hquad_z : (M1 : ℤ) * p2 * (S1 * (p2 + 1) - 18) < (D1 * p2 - S1) * LIMIT := by
    have h1 : 18 ≤ S1 * (p2 + 1) := le_trans hS1_ge (Nat.le_mul_of_pos_right S1 (by omega))
    zify [h1, hS1_lt.le] at hquad
    exact hquad
  have hsimp : (M1 : ℤ) * S1 * (p2 : ℤ) ^ 2 + S1 * LIMIT < D1 * LIMIT * p2 := by
    have hnonneg : (0 : ℤ) ≤ (M1 : ℤ) * p2 * (S1 - 18) := by
      have : (0 : ℤ) ≤ (S1 : ℤ) - 18 := by omega
      positivity
    nlinarith
  have hsq : 0 ≤ (2 * ((M1 : ℤ) * S1) * p2 - D1 * LIMIT) ^ 2 := sq_nonneg _
  have h4MS_pos : (0 : ℤ) < 4 * (M1 : ℤ) * S1 := by
    have : (0 : ℤ) < M1 := by omega
    have : (0 : ℤ) < S1 := by omega
    positivity
  have hmul := mul_lt_mul_of_pos_left hsimp h4MS_pos
  have hexp : (D1 : ℤ) ^ 2 * (LIMIT : ℤ) ^ 2 - 4 * M1 * S1 ^ 2 * LIMIT =
      (2 * ((M1 : ℤ) * S1) * p2 - D1 * LIMIT) ^ 2 +
      (4 * M1 * S1 * (D1 * LIMIT * p2) - 4 * M1 * S1 * (M1 * S1 * p2 ^ 2 + S1 * LIMIT)) := by ring
  have h4 : 4 * (M1 : ℤ) * (S1 : ℤ) ^ 2 * LIMIT < (D1 : ℤ) ^ 2 * (LIMIT : ℤ) ^ 2 := by
    linarith [hmul, hsq, hexp]
  have hLpos : (0 : ℤ) < (LIMIT : ℤ) := by norm_num [LIMIT]
  have hfin : 4 * (M1 : ℤ) * (S1 : ℤ) ^ 2 < (D1 : ℤ) ^ 2 * (LIMIT : ℤ) := by
    have h4' : 4 * (M1 : ℤ) * (S1 : ℤ) ^ 2 * LIMIT < (D1 : ℤ) ^ 2 * LIMIT * LIMIT := by
      simpa [pow_two, mul_assoc] using h4
    exact lt_of_mul_lt_mul_right h4' hLpos.le
  exact_mod_cast hfin

private lemma mod_eq_zero_a2_1_a3_1 {M1 S1 p2 p3 Δ : ℕ}
    (hS1def : S1 < 2 * M1) (hS1_ge : 18 ≤ S1) (hΔ : Δ ≤ 18)
    (hS1_lt : S1 < (2 * M1 - S1) * p2) (hp2_lt : p2 < p3)
    (hσ : S1 * (p2 + 1) * (p3 + 1) = 2 * (M1 * p2 * p3) + Δ) :
    (2 * M1 * S1 - (2 * M1 - S1) * Δ) % ((2 * M1 - S1) * p2 - S1) = 0 := by
  set D1 := 2 * M1 - S1
  have hD1_eq : D1 + S1 = 2 * M1 := by omega
  have hS1_lt3 : S1 < D1 * p3 := lt_of_lt_of_le hS1_lt (Nat.mul_le_mul_left D1 hp2_lt.le)
  have hsub : D1 * Δ ≤ 2 * M1 * S1 := Nat.mul_le_mul (by omega) (by omega)
  have hfact : (D1 * p2 - S1) * (D1 * p3 - S1) = 2 * M1 * S1 - D1 * Δ := by
    have hz : (((D1 * p2 - S1) * (D1 * p3 - S1) : ℕ) : ℤ) =
        ((2 * M1 * S1 - D1 * Δ : ℕ) : ℤ) := by
      push_cast [hS1_lt.le, hS1_lt3.le, hsub]
      have hσz : (S1 : ℤ) * (p2 + 1) * (p3 + 1) = 2 * ((M1 : ℤ) * p2 * p3) + Δ := by
        exact_mod_cast hσ
      have hD1z : (D1 : ℤ) + S1 = 2 * M1 := by exact_mod_cast hD1_eq
      have hD1_sub : (D1 : ℤ) = 2 * M1 - S1 := by linarith [hD1z]
      rw [hD1_sub]
      have hkey : ((2 * (M1 : ℤ) - S1) * p2 - S1) * ((2 * M1 - S1) * p3 - S1) -
          (2 * M1 * S1 - (2 * M1 - S1) * Δ) =
          (2 * M1 - S1) * (2 * ((M1 : ℤ) * p2 * p3) + Δ - S1 * (p2 + 1) * (p3 + 1)) := by ring
      rw [hσz] at hkey
      linarith
    exact_mod_cast hz
  rw [← hfact, Nat.mul_mod_right]

private lemma unique_p3_ge2 {M2 S2 p3 a3 Δ : ℕ}
    (hS2def : S2 < 2 * M2) (hS2_gt : 18 < S2) (hp3 : 1 < p3) (ha3 : 2 ≤ a3)
    (hΔpos : 0 < Δ) (hΔ : Δ ≤ 18)
    (hσ : S2 * sigmaPE p3 a3 = 2 * (M2 * p3 ^ a3) + Δ) :
    p3 = S2 / (2 * M2 - S2) + 1 := by
  set D2 := 2 * M2 - S2
  have hD2pos : 0 < D2 := by omega
  have hD2_eq : D2 + S2 = 2 * M2 := by omega
  have hupper : D2 * (p3 - 1) < S2 := by
    have hlt := sigmaPE_mul_pred_lt hp3 a3
    have hab : 2 * M2 * p3 ^ a3 < S2 * sigmaPE p3 a3 := by
      have : 2 * (M2 * p3 ^ a3) = 2 * M2 * p3 ^ a3 := by ring
      omega
    have h1 : 2 * M2 * p3 ^ a3 * (p3 - 1) < S2 * p3 ^ (a3 + 1) := by
      calc 2 * M2 * p3 ^ a3 * (p3 - 1)
          < S2 * sigmaPE p3 a3 * (p3 - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = S2 * (sigmaPE p3 a3 * (p3 - 1)) := by ring
        _ < S2 * p3 ^ (a3 + 1) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have hpow : p3 ^ (a3 + 1) = p3 * p3 ^ a3 := by rw [pow_succ]; ring
    have h2 : 2 * M2 * (p3 - 1) * p3 ^ a3 < S2 * p3 * p3 ^ a3 := by
      calc 2 * M2 * (p3 - 1) * p3 ^ a3 = 2 * M2 * p3 ^ a3 * (p3 - 1) := by ring
        _ < S2 * (p3 * p3 ^ a3) := hpow ▸ h1
        _ = S2 * p3 * p3 ^ a3 := by ring
    have h3 : 2 * M2 * (p3 - 1) < S2 * p3 := Nat.lt_of_mul_lt_mul_right h2
    have h4 : (D2 + S2) * (p3 - 1) = D2 * (p3 - 1) + S2 * (p3 - 1) := add_mul D2 S2 (p3 - 1)
    have h5 : S2 * (p3 - 1) + S2 = S2 * p3 := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p3)]
    rw [← hD2_eq] at h3
    omega
  have hlower : S2 < D2 * p3 := by
    have hge : 1 + p3 ^ (a3 - 1) + p3 ^ a3 ≤ sigmaPE p3 a3 := by
      cases a3 with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ m =>
          simp only [sigmaPE, show m + 1 + 1 - 1 = m + 1 by omega]
          have hpos : 1 ≤ sigmaPE p3 m := sigmaPE_pos p3 m
          omega
    have h1 : S2 * (1 + p3 ^ (a3 - 1) + p3 ^ a3) ≤ 2 * M2 * p3 ^ a3 + Δ := by
      calc S2 * (1 + p3 ^ (a3 - 1) + p3 ^ a3)
          ≤ S2 * sigmaPE p3 a3 := Nat.mul_le_mul_left S2 hge
        _ = 2 * M2 * p3 ^ a3 + Δ := by rw [hσ]; ring
    by_contra hle
    have hDp : D2 * p3 ≤ S2 := Nat.le_of_not_lt hle
    have hpow : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by
      conv_lhs => rw [show a3 = (a3 - 1) + 1 by omega, pow_succ]
      ring
    have h2 : D2 * p3 ^ a3 ≤ S2 * p3 ^ (a3 - 1) := by
      calc D2 * p3 ^ a3 = (D2 * p3) * p3 ^ (a3 - 1) := by rw [hpow]; ring
        _ ≤ S2 * p3 ^ (a3 - 1) := Nat.mul_le_mul_right _ hDp
    have h3 : 2 * M2 * p3 ^ a3 = D2 * p3 ^ a3 + S2 * p3 ^ a3 := by
      rw [← add_mul, hD2_eq]
    have h4 : S2 * (1 + p3 ^ (a3 - 1) + p3 ^ a3) = S2 + S2 * p3 ^ (a3 - 1) + S2 * p3 ^ a3 := by ring
    omega
  have hdiv1 : S2 / D2 < p3 := (Nat.div_lt_iff_lt_mul hD2pos).mpr (by rw [mul_comm]; exact hlower)
  have hdiv2 : p3 - 1 ≤ S2 / D2 := (Nat.le_div_iff_mul_le hD2pos).mpr (by rw [mul_comm]; exact hupper.le)
  omega

/- ### Part 4: Zero-`Nat.sqrt`, `gcd`-pruned finite elimination certificate -/

private def notDiv43 (n : ℕ) : Bool :=
  n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 && n % 13 != 0 &&
  n % 17 != 0 && n % 19 != 0 && n % 23 != 0 && n % 29 != 0 && n % 31 != 0 &&
  n % 37 != 0 && n % 41 != 0 && n % 43 != 0

private lemma notDiv43_of_prime_ge47 {p : ℕ} (hp : p.Prime) (hge : 47 ≤ p) :
    notDiv43 p = true := by
  have hnd : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := fun q hq hlt hmod => by
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2
    · exact hq.ne_one h1
    · omega
  simp only [notDiv43, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact hnd 3 (by decide) (by omega)
  · exact hnd 5 (by decide) (by omega)
  · exact hnd 7 (by decide) (by omega)
  · exact hnd 11 (by decide) (by omega)
  · exact hnd 13 (by decide) (by omega)
  · exact hnd 17 (by decide) (by omega)
  · exact hnd 19 (by decide) (by omega)
  · exact hnd 23 (by decide) (by omega)
  · exact hnd 29 (by decide) (by omega)
  · exact hnd 31 (by decide) (by omega)
  · exact hnd 37 (by decide) (by omega)
  · exact hnd 41 (by decide) (by omega)
  · exact hnd 43 (by decide) (by omega)

private def p1List : List ℕ :=
  [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
   149, 151, 157, 163, 167]

private lemma mem_p1List {p1 : ℕ} (hp1 : p1.Prime) (hodd : Odd p1) (hlo : 47 ≤ p1) (hhi : p1 ≤ 167) :
    p1 ∈ p1List := by
  have hnd := notDiv43_of_prime_ge47 hp1 hlo
  have hmod2 : p1 % 2 = 1 := Nat.odd_iff.mp hodd
  have hchk : (List.range 168).all
      (fun p => decide (p < 47 ∨ p % 2 = 0) || !notDiv43 p || p1List.contains p) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hchk p1 (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', hnd,
    List.contains_eq_mem] at h1
  rcases h1 with (hbad | hbad2) | hmem
  · omega
  · cases hbad2
  · exact hmem

private def checkMaskHit (mask lhs rhs : ℕ) : Bool :=
  (mask % 2 == 1 && lhs == rhs + 2) ||
  ((mask / 2) % 2 == 1 && lhs == rhs + 6) ||
  ((mask / 4) % 2 == 1 && lhs == rhs + 14) ||
  ((mask / 8) % 2 == 1 && lhs == rhs + 18)

private lemma checkMaskHit_of_eq {mask lhs rhs Δ : ℕ}
    (hm : maskHas mask Δ) (heq : lhs = rhs + Δ) :
    checkMaskHit mask lhs rhs = true := by
  simp only [checkMaskHit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases hm with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · exact Or.inl (Or.inl (Or.inl ⟨h1, heq⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨h1, heq⟩))
  · exact Or.inl (Or.inr ⟨h1, heq⟩)
  · exact Or.inr ⟨h1, heq⟩

private def checkA3Ge2Loop (M2 S2 p3 mask : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (LIMIT ≤ M2 * pe)
  | f + 1, pe, se =>
    if LIMIT ≤ M2 * pe then true
    else if checkMaskHit mask (S2 * se) (2 * (M2 * pe)) then false
    else checkA3Ge2Loop M2 S2 p3 mask f (pe * p3) (se * p3 + 1)

private lemma checkA3Ge2Loop_sound {M2 S2 p3 mask : ℕ} (hp3 : 0 < p3) :
    ∀ {f k : ℕ},
      checkA3Ge2Loop M2 S2 p3 mask f (p3 ^ k) (sigmaPE p3 k) = true →
      ∀ {a3 Δ : ℕ}, k ≤ a3 → M2 * p3 ^ a3 < LIMIT → maskHas mask Δ →
        S2 * sigmaPE p3 a3 = 2 * (M2 * p3 ^ a3) + Δ → False := by
  intro f
  induction f with
  | zero =>
    intro k hchk a3 Δ hka hnlt _ _
    simp only [checkA3Ge2Loop, decide_eq_true_eq] at hchk
    have hle : p3 ^ k ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3 hka
    have := Nat.mul_le_mul_left M2 hle
    omega
  | succ f ih =>
    intro k hchk a3 Δ hka hnlt hmask hσ
    simp only [checkA3Ge2Loop] at hchk
    by_cases hlim : LIMIT ≤ M2 * p3 ^ k
    · have hle : p3 ^ k ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3 hka
      have := Nat.mul_le_mul_left M2 hle
      omega
    rw [if_neg hlim] at hchk
    by_cases hhit : checkMaskHit mask (S2 * sigmaPE p3 k) (2 * (M2 * p3 ^ k)) = true
    · rw [if_pos hhit] at hchk; cases hchk
    rw [if_neg hhit] at hchk
    by_cases heq : a3 = k
    · subst heq
      exact hhit (checkMaskHit_of_eq hmask hσ)
    · have hstep_pe : p3 ^ k * p3 = p3 ^ (k + 1) := (pow_succ p3 k).symm
      rw [hstep_pe, sigmaPE_succ_eq] at hchk
      exact ih hchk (by omega : k + 1 ≤ a3) hnlt hmask hσ

private def checkA3Ge2 (M2 S2 D2 p2 mask : ℕ) : Bool :=
  let p3 := S2 / D2 + 1
  if p3 < p2 + 2 || LIMIT ≤ M2 * p3 * p3 || !notDiv43 p3 then true
  else checkA3Ge2Loop M2 S2 p3 mask 8 (p3 * p3) (p3 * p3 + p3 + 1)

private lemma checkA3Ge2_sound {M2 S2 p2 p3 a3 Δ mask : ℕ}
    (hS2def : S2 < 2 * M2) (hS2_gt : 18 < S2) (hp3 : p3.Prime)
    (hp2_ge : 47 ≤ p2) (hp2_lt : p2 + 2 ≤ p3) (ha3 : 2 ≤ a3)
    (hmask : maskHas mask Δ)
    (hnlt : M2 * p3 ^ a3 < LIMIT)
    (hσ : S2 * sigmaPE p3 a3 = 2 * (M2 * p3 ^ a3) + Δ)
    (hchk : checkA3Ge2 M2 S2 (2 * M2 - S2) p2 mask = true) : False := by
  have ⟨hΔpos, hΔle⟩ := maskHas_bounds hmask
  have hp3_eq : p3 = S2 / (2 * M2 - S2) + 1 :=
    unique_p3_ge2 hS2def hS2_gt hp3.one_lt ha3 hΔpos hΔle hσ
  have hnot43 : notDiv43 p3 = true := notDiv43_of_prime_ge47 hp3 (by omega)
  have hsq_lt : M2 * p3 * p3 < LIMIT := by
    have hpow : p3 ^ 2 ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3.pos ha3
    calc M2 * p3 * p3 = M2 * p3 ^ 2 := by ring
      _ ≤ M2 * p3 ^ a3 := Nat.mul_le_mul_left M2 hpow
      _ < LIMIT := hnlt
  simp only [checkA3Ge2, ← hp3_eq] at hchk
  have hnskip : ¬ (decide (p3 < p2 + 2) || decide (LIMIT ≤ M2 * p3 * p3) || !notDiv43 p3) = true := by
    simp only [hnot43, Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [if_neg hnskip] at hchk
  have hse : p3 * p3 + p3 + 1 = sigmaPE p3 2 := by simp [sigmaPE]; ring
  have hpe : p3 * p3 = p3 ^ 2 := by ring
  rw [hse, hpe] at hchk
  exact checkA3Ge2Loop_sound hp3.pos hchk ha3 hnlt hmask hσ

private def checkOneDeltaA3Eq1 (M2 S2 D2 p2 dlt : ℕ) : Bool :=
  if S2 ≤ dlt || (S2 - dlt) % D2 != 0 then true
  else
    let p3 := (S2 - dlt) / D2
    p3 < p2 + 2 || LIMIT ≤ M2 * p3 || !notDiv43 p3

private lemma checkOneDeltaA3Eq1_sound {M2 S2 p2 p3 dlt : ℕ}
    (hS2def : S2 < 2 * M2) (hS2_gt : dlt < S2) (hp3 : p3.Prime)
    (hp2_ge : 47 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hnlt : M2 * p3 < LIMIT)
    (hσ : S2 * (p3 + 1) = 2 * (M2 * p3) + dlt)
    (hchk : checkOneDeltaA3Eq1 M2 S2 (2 * M2 - S2) p2 dlt = true) : False := by
  set D2 := 2 * M2 - S2
  have hD2pos : 0 < D2 := by omega
  have hD2_eq : D2 * p3 = S2 - dlt := by
    have h1 : D2 * p3 + S2 * p3 = 2 * M2 * p3 := by
      rw [← add_mul, show D2 + S2 = 2 * M2 by omega]
    have h2 : S2 * (p3 + 1) = S2 * p3 + S2 := by ring
    have h3 : 2 * (M2 * p3) = 2 * M2 * p3 := by ring
    omega
  have hmod : (S2 - dlt) % D2 = 0 := by rw [← hD2_eq, Nat.mul_mod_right]
  have hdiv : (S2 - dlt) / D2 = p3 := by rw [← hD2_eq, Nat.mul_div_cancel_left p3 hD2pos]
  have hnot43 : notDiv43 p3 = true := notDiv43_of_prime_ge47 hp3 (by omega)
  simp only [checkOneDeltaA3Eq1] at hchk
  have hnskip : ¬ (decide (S2 ≤ dlt) || (S2 - dlt) % D2 != 0) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, hmod]
    omega
  rw [if_neg hnskip, hdiv] at hchk
  simp only [hnot43, Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hchk
  omega

private def checkMaskA3Eq1 (M2 S2 D2 p2 mask : ℕ) : Bool :=
  (mask % 2 == 0 || checkOneDeltaA3Eq1 M2 S2 D2 p2 2) &&
  ((mask / 2) % 2 == 0 || checkOneDeltaA3Eq1 M2 S2 D2 p2 6) &&
  ((mask / 4) % 2 == 0 || checkOneDeltaA3Eq1 M2 S2 D2 p2 14) &&
  ((mask / 8) % 2 == 0 || checkOneDeltaA3Eq1 M2 S2 D2 p2 18)

private lemma checkMaskA3Eq1_sound {M2 S2 p2 p3 Δ mask : ℕ}
    (hS2def : S2 < 2 * M2) (hS2_gt : 18 < S2) (hp3 : p3.Prime)
    (hp2_ge : 47 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hmask : maskHas mask Δ)
    (hnlt : M2 * p3 < LIMIT)
    (hσ : S2 * (p3 + 1) = 2 * (M2 * p3) + Δ)
    (hchk : checkMaskA3Eq1 M2 S2 (2 * M2 - S2) p2 mask = true) : False := by
  simp only [checkMaskA3Eq1, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨h2, h6⟩, h14⟩, h18⟩
  rcases hmask with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · rcases h2 with h0 | hc; · omega
    exact checkOneDeltaA3Eq1_sound hS2def (by omega) hp3 hp2_ge hp23 hnlt hσ hc
  · rcases h6 with h0 | hc; · omega
    exact checkOneDeltaA3Eq1_sound hS2def (by omega) hp3 hp2_ge hp23 hnlt hσ hc
  · rcases h14 with h0 | hc; · omega
    exact checkOneDeltaA3Eq1_sound hS2def (by omega) hp3 hp2_ge hp23 hnlt hσ hc
  · rcases h18 with h0 | hc; · omega
    exact checkOneDeltaA3Eq1_sound hS2def (by omega) hp3 hp2_ge hp23 hnlt hσ hc

private def checkA2Ge2Loop (M1 S1 p2 mask1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe2, _ => decide (LIMIT ≤ M1 * pe2 * (p2 + 2))
  | f + 1, pe2, se2 =>
    let M2 := M1 * pe2
    if LIMIT ≤ M2 * (p2 + 2) then true
    else
      let S2 := S1 * se2
      if 2 * M2 ≤ S2 then true
      else
        let mask2 := filterMask mask1 (Nat.gcd M2 S2)
        let ok :=
          if mask2 == 0 then true
          else
            let D2 := 2 * M2 - S2
            checkMaskA3Eq1 M2 S2 D2 p2 mask2 && checkA3Ge2 M2 S2 D2 p2 mask2
        ok && checkA2Ge2Loop M1 S1 p2 mask1 f (pe2 * p2) (se2 * p2 + 1)

private lemma checkA2Ge2Loop_sound {M1 S1 p2 mask1 : ℕ}
    (hS1_gt : 18 < S1) (hp2 : p2.Prime) (hp2_ge : 47 ≤ p2) :
    ∀ {f k : ℕ},
      checkA2Ge2Loop M1 S1 p2 mask1 f (p2 ^ k) (sigmaPE p2 k) = true →
      ∀ {a2 p3 a3 Δ : ℕ}, k ≤ a2 → p3.Prime → p2 + 2 ≤ p3 → 1 ≤ a3 →
        maskHas mask1 Δ →
        S1 * sigmaPE p2 a2 < 2 * (M1 * p2 ^ a2) →
        M1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
        S1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (M1 * p2 ^ a2 * p3 ^ a3) + Δ → False := by
  intro f
  induction f with
  | zero =>
    intro k hchk a2 p3 a3 Δ hka hp3 hp23 ha3 _ _ hnlt _
    simp only [checkA2Ge2Loop, decide_eq_true_eq] at hchk
    have hpow : p2 ^ k ≤ p2 ^ a2 := Nat.pow_le_pow_right hp2.pos hka
    have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow hp3.pos ha3)
    have hle : M1 * p2 ^ k * (p2 + 2) ≤ M1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M1 hpow) hp3_ge
    omega
  | succ f ih =>
    intro k hchk a2 p3 a3 Δ hka hp3 hp23 ha3 hmask1 hS2def hnlt hσ
    simp only [checkA2Ge2Loop] at hchk
    by_cases hlim : LIMIT ≤ M1 * p2 ^ k * (p2 + 2)
    · have hpow : p2 ^ k ≤ p2 ^ a2 := Nat.pow_le_pow_right hp2.pos hka
      have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow hp3.pos ha3)
      have hle : M1 * p2 ^ k * (p2 + 2) ≤ M1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 hpow) hp3_ge
      omega
    rw [if_neg hlim] at hchk
    by_cases hdef : 2 * (M1 * p2 ^ k) ≤ S1 * sigmaPE p2 k
    · have hratio : sigmaPE p2 k * p2 ^ a2 ≤ sigmaPE p2 a2 * p2 ^ k :=
        sigmaPE_ratio_mono hp2.one_lt hka
      have h1 : 2 * (M1 * p2 ^ a2) * p2 ^ k ≤ S1 * sigmaPE p2 a2 * p2 ^ k := by
        calc 2 * (M1 * p2 ^ a2) * p2 ^ k
            = (2 * (M1 * p2 ^ k)) * p2 ^ a2 := by ring
          _ ≤ (S1 * sigmaPE p2 k) * p2 ^ a2 := Nat.mul_le_mul_right _ hdef
          _ = S1 * (sigmaPE p2 k * p2 ^ a2) := by ring
          _ ≤ S1 * (sigmaPE p2 a2 * p2 ^ k) := Nat.mul_le_mul_left S1 hratio
          _ = S1 * sigmaPE p2 a2 * p2 ^ k := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hp2.pos)
      omega
    rw [if_neg hdef] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrest⟩
    by_cases heq : a2 = k
    · subst heq
      set M2 := M1 * p2 ^ a2
      set S2 := S1 * sigmaPE p2 a2
      have hgcd : Nat.gcd M2 S2 ∣ Δ :=
        gcd_dvd_delta (dvd_mul_right M2 (p3 ^ a3)) (dvd_mul_right S2 (sigmaPE p3 a3)) hσ
      have hmask2 : maskHas (filterMask mask1 (Nat.gcd M2 S2)) Δ :=
        maskHas_filterMask hmask1 hgcd
      have hne0 : (filterMask mask1 (Nat.gcd M2 S2) == 0) = false :=
        beq_false_of_ne (maskHas_ne_zero hmask2)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      have hS2_gt : 18 < S2 := lt_of_lt_of_le hS1_gt
        (Nat.le_mul_of_pos_right S1 (sigmaPE_pos p2 a2))
      by_cases ha3_1 : a3 = 1
      · subst ha3_1
        rw [pow_one] at hnlt
        rw [pow_one, sigmaPE_one] at hσ
        exact checkMaskA3Eq1_sound hS2def hS2_gt hp3 hp2_ge hp23 hmask2 hnlt hσ hok.1
      · exact checkA3Ge2_sound hS2def hS2_gt hp3 hp2_ge hp23 (by omega) hmask2 hnlt hσ hok.2
    · have hstep_pe : p2 ^ k * p2 = p2 ^ (k + 1) := (pow_succ p2 k).symm
      rw [hstep_pe, sigmaPE_succ_eq] at hrest
      exact ih hrest (by omega : k + 1 ≤ a2) hp3 hp23 ha3 hmask1 hS2def hnlt hσ

private def checkMaskMod (mask M1 S1 D1 d : ℕ) : Bool :=
  (mask % 2 == 0 || (2 * M1 * S1 - D1 * 2) % d != 0) &&
  ((mask / 2) % 2 == 0 || (2 * M1 * S1 - D1 * 6) % d != 0) &&
  ((mask / 4) % 2 == 0 || (2 * M1 * S1 - D1 * 14) % d != 0) &&
  ((mask / 8) % 2 == 0 || (2 * M1 * S1 - D1 * 18) % d != 0)

private lemma checkMaskMod_sound {M1 S1 p2 p3 Δ mask : ℕ}
    (hS1def : S1 < 2 * M1) (hS1_ge : 18 ≤ S1)
    (hS1_lt : S1 < (2 * M1 - S1) * p2) (hp23 : p2 < p3)
    (hmask : maskHas mask Δ)
    (hσ : S1 * (p2 + 1) * (p3 + 1) = 2 * (M1 * p2 * p3) + Δ)
    (hchk : checkMaskMod mask M1 S1 (2 * M1 - S1) ((2 * M1 - S1) * p2 - S1) = true) : False := by
  simp only [checkMaskMod, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨⟨h2, h6⟩, h14⟩, h18⟩
  rcases hmask with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · rcases h2 with h0 | hc; · omega
    exact hc (mod_eq_zero_a2_1_a3_1 hS1def hS1_ge (by omega) hS1_lt hp23 hσ)
  · rcases h6 with h0 | hc; · omega
    exact hc (mod_eq_zero_a2_1_a3_1 hS1def hS1_ge (by omega) hS1_lt hp23 hσ)
  · rcases h14 with h0 | hc; · omega
    exact hc (mod_eq_zero_a2_1_a3_1 hS1def hS1_ge (by omega) hS1_lt hp23 hσ)
  · rcases h18 with h0 | hc; · omega
    exact hc (mod_eq_zero_a2_1_a3_1 hS1def hS1_ge (by omega) hS1_lt hp23 hσ)

private def checkP2Body (M1 S1 D1 mask1 p2 d : ℕ) : Bool :=
  if !notDiv43 p2 then true
  else
    let M2 := M1 * p2
    let S2 := S1 * (p2 + 1)
    let mask2 := filterMask mask1 (Nat.gcd M2 S2)
    let ok1 :=
      if mask2 == 0 then true
      else
        checkMaskMod mask2 M1 S1 D1 d &&
          (if LIMIT ≤ M2 * p2 * p2 then true else checkA3Ge2 M2 S2 d p2 mask2)
    ok1 && (if LIMIT ≤ M2 * p2 * p2 then true
      else checkA2Ge2Loop M1 S1 p2 mask1 8 (p2 * p2) (p2 * p2 + p2 + 1))

private lemma checkP2Body_sound {M1 S1 p2 a2 p3 a3 Δ mask1 : ℕ}
    (hS1def : S1 < 2 * M1) (hS1_gt : 18 < S1)
    (hp2 : p2.Prime) (hp2_ge : 47 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3 : p3.Prime) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hS1_lt : S1 < (2 * M1 - S1) * p2)
    (hS2def : S1 * sigmaPE p2 a2 < 2 * (M1 * p2 ^ a2))
    (hmask1 : maskHas mask1 Δ)
    (hnlt : M1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hσ : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (M1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hchk : checkP2Body M1 S1 (2 * M1 - S1) mask1 p2 ((2 * M1 - S1) * p2 - S1) = true) :
    False := by
  have hnot43 : notDiv43 p2 = true := notDiv43_of_prime_ge47 hp2 hp2_ge
  simp only [checkP2Body, hnot43, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true] at hchk
  rcases hchk with ⟨hok1, hge2⟩
  set D1 := 2 * M1 - S1
  set d := D1 * p2 - S1
  by_cases ha2_1 : a2 = 1
  · subst ha2_1
    rw [pow_one] at hnlt
    rw [pow_one, sigmaPE_one] at hS2def hσ
    set M2 := M1 * p2
    set S2 := S1 * (p2 + 1)
    have hgcd : Nat.gcd M2 S2 ∣ Δ :=
      gcd_dvd_delta (dvd_mul_right M2 (p3 ^ a3)) (dvd_mul_right S2 (sigmaPE p3 a3)) hσ
    have hmask2 : maskHas (filterMask mask1 (Nat.gcd M2 S2)) Δ :=
      maskHas_filterMask hmask1 hgcd
    have hne0 : (filterMask mask1 (Nat.gcd M2 S2) == 0) = false :=
      beq_false_of_ne (maskHas_ne_zero hmask2)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok1
    rcases hok1 with ⟨hmod, ha3ge2⟩
    by_cases ha3_1 : a3 = 1
    · subst ha3_1
      rw [pow_one, sigmaPE_one] at hσ
      exact checkMaskMod_sound hS1def hS1_gt.le hS1_lt (by omega) hmask2 hσ hmod
    · have hcube : M2 * p2 * p2 < LIMIT := by
        have hp3_sq : p2 * p2 ≤ p3 ^ a3 := by
          calc p2 * p2 = p2 ^ 2 := by ring
            _ ≤ p3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3.pos (by omega)
        calc M2 * p2 * p2 = M2 * (p2 * p2) := by ring
          _ ≤ M2 * p3 ^ a3 := Nat.mul_le_mul_left M2 hp3_sq
          _ < LIMIT := hnlt
      rw [if_neg (by omega : ¬ LIMIT ≤ M2 * p2 * p2)] at ha3ge2
      have hS2_gt : 18 < S2 := lt_of_lt_of_le hS1_gt (Nat.le_mul_of_pos_right S1 (by omega))
      have hd_eq : 2 * M2 - S2 = d := by
        have hD1_eq : D1 + S1 = 2 * M1 := by omega
        have h1 : 2 * M2 = D1 * p2 + S1 * p2 := by dsimp [M2]; rw [← mul_assoc, ← hD1_eq]; ring
        have h2 : S2 = S1 * p2 + S1 := by dsimp [S2]; ring
        dsimp [d]; omega
      rw [← hd_eq] at ha3ge2
      exact checkA3Ge2_sound hS2def hS2_gt hp3 hp2_ge hp23 (by omega) hmask2 hnlt hσ ha3ge2
  · have hcube : M1 * p2 * p2 * p2 < LIMIT := by
      have hp2_sq : p2 ^ 2 ≤ p2 ^ a2 := Nat.pow_le_pow_right hp2.pos (by omega)
      have hp3_ge : p2 ≤ p3 ^ a3 := le_trans (by omega : p2 ≤ p3) (base_le_pow hp3.pos ha3)
      calc M1 * p2 * p2 * p2 = M1 * p2 ^ 2 * p2 := by ring
        _ ≤ M1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp2_sq) hp3_ge
        _ < LIMIT := hnlt
    rw [if_neg (by omega : ¬ LIMIT ≤ M1 * p2 * p2 * p2)] at hge2
    have hse : p2 * p2 + p2 + 1 = sigmaPE p2 2 := by simp [sigmaPE]; ring
    have hpe : p2 * p2 = p2 ^ 2 := by ring
    rw [hse, hpe] at hge2
    exact checkA2Ge2Loop_sound hS1_gt hp2 hp2_ge hge2 (by omega : 2 ≤ a2) hp3 hp23 ha3
      hmask1 hS2def hnlt hσ

private def checkP2Linear (M1 S1 D1 stepD mask1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, p2, d =>
    if LIMIT ≤ M1 * p2 * (p2 + 2) then true
    else checkP2Body M1 S1 D1 mask1 p2 d &&
      checkP2Linear M1 S1 D1 stepD mask1 f (p2 + 2) (d + stepD)

private lemma checkP2Linear_sound {M1 S1 D1 mask1 : ℕ} :
    ∀ {f p20 d0 k : ℕ},
      checkP2Linear M1 S1 D1 (2 * D1) mask1 f p20 d0 = true →
      k < f →
      M1 * (p20 + 2 * k) * (p20 + 2 * k + 2) < LIMIT →
      checkP2Body M1 S1 D1 mask1 (p20 + 2 * k) (d0 + 2 * D1 * k) = true := by
  intro f
  induction f with
  | zero => intro _ _ _ _ hk _; omega
  | succ f ih =>
    intro p20 d0 k hchk hk hlt
    simp only [checkP2Linear] at hchk
    by_cases hlim : LIMIT ≤ M1 * p20 * (p20 + 2)
    · have hle : M1 * p20 * (p20 + 2) ≤ M1 * (p20 + 2 * k) * (p20 + 2 * k + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 (by omega)) (by omega)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    cases k with
    | zero => simpa using hchk.1
    | succ k' =>
      have hp : p20 + 2 + 2 * k' = p20 + 2 * (k' + 1) := by ring
      have hd : d0 + 2 * D1 + 2 * D1 * k' = d0 + 2 * D1 * (k' + 1) := by ring
      have hih := ih hchk.2 (by omega : k' < f) (by rw [hp]; exact hlt)
      rwa [hp, hd] at hih

private def checkP2Tree (M1 S1 D1 stepD mask1 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, len, p2, d => checkP2Linear M1 S1 D1 stepD mask1 len p2 d
  | depth + 1, len, p2, d =>
    if LIMIT ≤ M1 * p2 * (p2 + 2) then true
    else if len ≤ 64 then checkP2Linear M1 S1 D1 stepD mask1 len p2 d
    else
      let half := len / 2
      checkP2Tree M1 S1 D1 stepD mask1 depth half p2 d &&
        checkP2Tree M1 S1 D1 stepD mask1 depth (len - half) (p2 + 2 * half) (d + stepD * half)

private lemma checkP2Tree_sound {M1 S1 D1 mask1 : ℕ} :
    ∀ {depth len p20 d0 k : ℕ},
      checkP2Tree M1 S1 D1 (2 * D1) mask1 depth len p20 d0 = true →
      k < len →
      M1 * (p20 + 2 * k) * (p20 + 2 * k + 2) < LIMIT →
      checkP2Body M1 S1 D1 mask1 (p20 + 2 * k) (d0 + 2 * D1 * k) = true := by
  intro depth
  induction depth with
  | zero =>
    intro len p20 d0 k hchk hk hlt
    exact checkP2Linear_sound hchk hk hlt
  | succ depth ih =>
    intro len p20 d0 k hchk hk hlt
    simp only [checkP2Tree] at hchk
    by_cases hlim : LIMIT ≤ M1 * p20 * (p20 + 2)
    · have hle : M1 * p20 * (p20 + 2) ≤ M1 * (p20 + 2 * k) * (p20 + 2 * k + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 (by omega)) (by omega)
      omega
    rw [if_neg hlim] at hchk
    by_cases hle64 : len ≤ 64
    · rw [if_pos hle64] at hchk
      exact checkP2Linear_sound hchk hk hlt
    rw [if_neg hle64, Bool.and_eq_true] at hchk
    set half := len / 2
    by_cases hkh : k < half
    · exact ih hchk.1 hkh hlt
    · have hp : p20 + 2 * half + 2 * (k - half) = p20 + 2 * k := by omega
      have hd : d0 + 2 * D1 * half + 2 * D1 * (k - half) = d0 + 2 * D1 * k := by
        rw [add_assoc, ← mul_add, Nat.add_sub_cancel' (by omega)]
      have hih := ih hchk.2 (by omega : k - half < len - half) (by rw [hp]; exact hlt)
      rwa [hp, hd] at hih

private def checkP2Range (M1 S1 D1 p1 mask1 : ℕ) : Bool :=
  let hiAb := (2 * S1) / D1 + 3
  if !decide (2 ≤ hiAb ∧ S1 * hiAb * (hiAb + 2) ≤ 2 * M1 * (hiAb - 1) * (hiAb + 1)) then false
  else
    let rawStart := max (p1 + 2) (S1 / D1 + 1)
    let p2Start := rawStart + (1 - rawStart % 2)
    if hiAb ≤ p2Start then true
    else
      let count := (hiAb - p2Start + 1) / 2
      checkP2Tree M1 S1 D1 (2 * D1) mask1 6 count p2Start (D1 * p2Start - S1)

private lemma checkP2Range_sound {M1 S1 p1 p2 a2 p3 a3 Δ mask1 : ℕ}
    (hM1pos : 0 < M1) (hS1def : S1 < 2 * M1) (hS1_gt : 18 < S1)
    (hp2 : p2.Prime) (hp2_odd : Odd p2) (hp2_ge : 47 ≤ p2) (hp12 : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3 : p3.Prime) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hS2def : S1 * sigmaPE p2 a2 < 2 * (M1 * p2 ^ a2))
    (hmask1 : maskHas mask1 Δ)
    (hnlt : M1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hσ : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (M1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hchk : checkP2Range M1 S1 (2 * M1 - S1) p1 mask1 = true) : False := by
  set D1 := 2 * M1 - S1
  have hD1pos : 0 < D1 := by omega
  have ⟨hΔpos, hΔle⟩ := maskHas_bounds hmask1
  have ⟨hS1_lt, _⟩ := bound_p2_quad hM1pos hp2.one_lt ha2 ha3 hΔle hS1def hS2def hnlt hσ
  set hiAb := (2 * S1) / D1 + 3
  set rawStart := max (p1 + 2) (S1 / D1 + 1)
  set p2Start := rawStart + (1 - rawStart % 2)
  set cert := decide (2 ≤ hiAb ∧ S1 * hiAb * (hiAb + 2) ≤ 2 * M1 * (hiAb - 1) * (hiAb + 1))
  change (if !cert then false else if hiAb ≤ p2Start then true else
    checkP2Tree M1 S1 D1 (2 * D1) mask1 6 ((hiAb - p2Start + 1) / 2)
      p2Start (D1 * p2Start - S1)) = true at hchk
  by_cases hcert : cert = true
  swap
  · have hcf : cert = false := Bool.eq_false_iff.mpr hcert
    simp [hcf] at hchk
  have hcert_p : 2 ≤ hiAb ∧ S1 * hiAb * (hiAb + 2) ≤ 2 * M1 * (hiAb - 1) * (hiAb + 1) := by
    simpa [cert] using hcert
  rcases hcert_p with ⟨hhiAb_ge2, hhiAb_ab⟩
  have hhiAb_gt : p2 < hiAb := by
    by_contra hle
    have hc2 : hiAb ≤ p2 := Nat.le_of_not_lt hle
    have hc3 : hiAb + 2 ≤ p3 := by omega
    have hr2 := sigmaPE_ratio_lt_of_ge (by omega : 1 < hiAb) hc2 a2
    have hr3 := sigmaPE_ratio_lt_of_ge (by omega : 1 < hiAb + 2) hc3 a3
    have hab : 2 * (M1 * p2 ^ a2 * p3 ^ a3) < S1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
    have hmul : 2 * (M1 * p2 ^ a2 * p3 ^ a3) * ((hiAb - 1) * (hiAb + 1)) <
        S1 * (hiAb * p2 ^ a2) * ((hiAb + 2) * p3 ^ a3) := by
      have hpos_r : 0 < (hiAb - 1) * (hiAb + 1) := Nat.mul_pos (by omega) (by omega)
      have h1 : 2 * (M1 * p2 ^ a2 * p3 ^ a3) * ((hiAb - 1) * (hiAb + 1)) <
          S1 * (sigmaPE p2 a2 * (hiAb - 1)) * (sigmaPE p3 a3 * (hiAb + 1)) := by
        have : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((hiAb - 1) * (hiAb + 1)) =
            S1 * (sigmaPE p2 a2 * (hiAb - 1)) * (sigmaPE p3 a3 * (hiAb + 1)) := by ring
        rw [← this]
        exact Nat.mul_lt_mul_of_pos_right hab hpos_r
      have h2 : S1 * (sigmaPE p2 a2 * (hiAb - 1)) * (sigmaPE p3 a3 * (hiAb + 1)) <
          S1 * (hiAb * p2 ^ a2) * ((hiAb + 2) * p3 ^ a3) :=
        nat_mul_lt_mul (Nat.mul_lt_mul_of_pos_left hr2 (by omega))
          (by simpa [show hiAb + 2 - 1 = hiAb + 1 by omega] using hr3)
      exact lt_trans h1 h2
    have hcontra : 2 * M1 * (hiAb - 1) * (hiAb + 1) * (p2 ^ a2 * p3 ^ a3) <
        S1 * hiAb * (hiAb + 2) * (p2 ^ a2 * p3 ^ a3) := by
      calc 2 * M1 * (hiAb - 1) * (hiAb + 1) * (p2 ^ a2 * p3 ^ a3)
          = 2 * (M1 * p2 ^ a2 * p3 ^ a3) * ((hiAb - 1) * (hiAb + 1)) := by ring
        _ < S1 * (hiAb * p2 ^ a2) * ((hiAb + 2) * p3 ^ a3) := hmul
        _ = S1 * hiAb * (hiAb + 2) * (p2 ^ a2 * p3 ^ a3) := by ring
    have hlt_c := Nat.lt_of_mul_lt_mul_right hcontra
    omega
  have hdiv_lt : S1 / D1 < p2 := (Nat.div_lt_iff_lt_mul hD1pos).mpr (by rw [mul_comm]; exact hS1_lt)
  have hp2_mod2 : p2 % 2 = 1 := Nat.odd_iff.mp hp2_odd
  have hp2Start_odd : p2Start % 2 = 1 := by omega
  have hp2Start_le : p2Start ≤ p2 := by omega
  have hnot_hi_le : ¬ hiAb ≤ p2Start := by omega
  simp only [hcert, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_hi_le] at hchk
  set k := (p2 - p2Start) / 2
  have hk_lt : k < (hiAb - p2Start + 1) / 2 := by omega
  have hp2_eq : p2Start + 2 * k = p2 := by omega
  have hS1_lt_start : S1 < D1 * p2Start := by
    have hst : S1 / D1 + 1 ≤ p2Start := by
      have h1 : S1 / D1 + 1 ≤ rawStart := le_max_right _ _
      omega
    have h1 := (Nat.div_lt_iff_lt_mul hD1pos).mp (by omega : S1 / D1 < p2Start)
    rw [mul_comm] at h1; exact h1
  have hd_eq : (D1 * p2Start - S1) + 2 * D1 * k = D1 * p2 - S1 := by
    have h1 : D1 * p2 = D1 * p2Start + 2 * D1 * k := by rw [← hp2_eq]; ring
    omega
  have hlt_p2 : M1 * p2 * (p2 + 2) < LIMIT := by
    have hp2_le : p2 ≤ p2 ^ a2 := base_le_pow hp2.pos ha2
    have hp3_le : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow hp3.pos ha3)
    calc M1 * p2 * (p2 + 2) ≤ M1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp2_le) hp3_le
      _ < LIMIT := hnlt
  have hbody := checkP2Tree_sound hchk hk_lt (by rw [hp2_eq]; exact hlt_p2)
  rw [hp2_eq, hd_eq] at hbody
  exact checkP2Body_sound hS1def hS1_gt hp2 hp2_ge ha2 hp3 hp23 ha3 hS1_lt hS2def hmask1
    hnlt hσ hbody

private def checkA1Loop (M S p1 maskM : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe1, _ => decide (LIMIT ≤ M * pe1 * (p1 + 2) * (p1 + 4))
  | f + 1, pe1, se1 =>
    let M1 := M * pe1
    if LIMIT ≤ M1 * (p1 + 2) * (p1 + 4) then true
    else
      let S1 := S * se1
      if 2 * M1 ≤ S1 then true
      else
        let mask1 := filterMask maskM (Nat.gcd M1 S1)
        let ok :=
          if mask1 == 0 then true
          else
            let D1 := 2 * M1 - S1
            if D1 * D1 * LIMIT ≤ 4 * M1 * S1 * S1 then true
            else checkP2Range M1 S1 D1 p1 mask1
        ok && checkA1Loop M S p1 maskM f (pe1 * p1) (se1 * p1 + 1)

private lemma checkA1Loop_sound {M S p1 maskM : ℕ}
    (hMpos : 0 < M) (hS_gt : 18 < S) (hp1 : p1.Prime) (hp1_ge : 47 ≤ p1) :
    ∀ {f k : ℕ},
      checkA1Loop M S p1 maskM f (p1 ^ k) (sigmaPE p1 k) = true →
      ∀ {a1 p2 a2 p3 a3 Δ : ℕ}, k ≤ a1 →
        p2.Prime → Odd p2 → p1 + 2 ≤ p2 → 1 ≤ a2 →
        p3.Prime → p2 + 2 ≤ p3 → 1 ≤ a3 →
        maskHas maskM Δ →
        S * sigmaPE p1 a1 < 2 * (M * p1 ^ a1) →
        S * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2) →
        M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
        S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
          2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ → False := by
  intro f
  induction f with
  | zero =>
    intro k hchk a1 p2 a2 p3 a3 Δ hka hp2 _ hp12 ha2 hp3 hp23 ha3 _ _ _ hnlt _
    simp only [checkA1Loop, decide_eq_true_eq] at hchk
    have hpow : p1 ^ k ≤ p1 ^ a1 := Nat.pow_le_pow_right hp1.pos hka
    have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow hp2.pos ha2)
    have hp3_ge : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow hp3.pos ha3)
    have hle : M * p1 ^ k * (p1 + 2) * (p1 + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hpow) hp2_ge) hp3_ge
    omega
  | succ f ih =>
    intro k hchk a1 p2 a2 p3 a3 Δ hka hp2 hp2_odd hp12 ha2 hp3 hp23 ha3
      hmaskM hS1def hS2def hnlt hσ
    simp only [checkA1Loop] at hchk
    by_cases hlim : LIMIT ≤ M * p1 ^ k * (p1 + 2) * (p1 + 4)
    · have hpow : p1 ^ k ≤ p1 ^ a1 := Nat.pow_le_pow_right hp1.pos hka
      have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow hp2.pos ha2)
      have hp3_ge : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow hp3.pos ha3)
      have hle : M * p1 ^ k * (p1 + 2) * (p1 + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hpow) hp2_ge) hp3_ge
      omega
    rw [if_neg hlim] at hchk
    by_cases hdef : 2 * (M * p1 ^ k) ≤ S * sigmaPE p1 k
    · have hratio : sigmaPE p1 k * p1 ^ a1 ≤ sigmaPE p1 a1 * p1 ^ k :=
        sigmaPE_ratio_mono hp1.one_lt hka
      have h1 : 2 * (M * p1 ^ a1) * p1 ^ k ≤ S * sigmaPE p1 a1 * p1 ^ k := by
        calc 2 * (M * p1 ^ a1) * p1 ^ k
            = (2 * (M * p1 ^ k)) * p1 ^ a1 := by ring
          _ ≤ (S * sigmaPE p1 k) * p1 ^ a1 := Nat.mul_le_mul_right _ hdef
          _ = S * (sigmaPE p1 k * p1 ^ a1) := by ring
          _ ≤ S * (sigmaPE p1 a1 * p1 ^ k) := Nat.mul_le_mul_left S hratio
          _ = S * sigmaPE p1 a1 * p1 ^ k := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hp1.pos)
      omega
    rw [if_neg hdef] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrest⟩
    by_cases heq : a1 = k
    · subst heq
      set M1 := M * p1 ^ a1
      set S1 := S * sigmaPE p1 a1
      set D1 := 2 * M1 - S1
      have hM1pos : 0 < M1 := Nat.mul_pos hMpos (Nat.pow_pos hp1.pos)
      have hS1_gt : 18 < S1 := lt_of_lt_of_le hS_gt (Nat.le_mul_of_pos_right S (sigmaPE_pos p1 a1))
      have hgcd : Nat.gcd M1 S1 ∣ Δ :=
        gcd_dvd_delta
          (dvd_mul_of_dvd_left (dvd_mul_right M1 (p2 ^ a2)) (p3 ^ a3))
          (dvd_mul_of_dvd_left (dvd_mul_right S1 (sigmaPE p2 a2)) (sigmaPE p3 a3)) hσ
      have hmask1 : maskHas (filterMask maskM (Nat.gcd M1 S1)) Δ :=
        maskHas_filterMask hmaskM hgcd
      have hne0 : (filterMask maskM (Nat.gcd M1 S1) == 0) = false :=
        beq_false_of_ne (maskHas_ne_zero hmask1)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hok
      have ⟨_, hΔle⟩ := maskHas_bounds hmask1
      by_cases h4le : D1 * D1 * LIMIT ≤ 4 * M1 * S1 * S1
      · have ⟨hS1_lt, hquad⟩ :=
          bound_p2_quad hM1pos hp2.one_lt ha2 ha3 hΔle hS1def hS2def hnlt hσ
        have h4 := bound_4_M1_S1_sq hS1_gt.le hS1_lt hquad
        have h4' : 4 * M1 * S1 * S1 < D1 * D1 * LIMIT := by
          simpa [pow_two, mul_assoc] using h4
        omega
      rw [if_neg h4le] at hok
      exact checkP2Range_sound hM1pos hS1def hS1_gt hp2 hp2_odd (by omega) hp12 ha2
        hp3 hp23 ha3 hS2def hmask1 hnlt hσ hok
    · have hstep_pe : p1 ^ k * p1 = p1 ^ (k + 1) := (pow_succ p1 k).symm
      rw [hstep_pe, sigmaPE_succ_eq] at hrest
      exact ih hrest (by omega : k + 1 ≤ a1) hp2 hp2_odd hp12 ha2 hp3 hp23 ha3
        hmaskM hS1def hS2def hnlt hσ

private def checkPrefixBody (M S : ℕ) : Bool :=
  if 2 * M ≤ S then true
  else
    let maskM := filterMask 15 (Nat.gcd M S)
    if maskM == 0 then true
    else
      p1List.all (fun p1 =>
        if LIMIT ≤ M * p1 * (p1 + 2) * (p1 + 4) then true
        else if S * p1 * (p1 + 2) * (p1 + 4) ≤ 2 * M * (p1 - 1) * (p1 + 1) * (p1 + 3) then true
        else checkA1Loop M S p1 maskM 7 p1 (p1 + 1))

private lemma checkPrefixBody_sound {M S p1 a1 p2 a2 p3 a3 Δ : ℕ}
    (hMpos : 0 < M) (hS_gt : 18 < S) (hSdef : S < 2 * M)
    (hp1 : p1.Prime) (hp1_odd : Odd p1) (hp1_lo : 47 ≤ p1) (hp1_hi : p1 ≤ 167) (ha1 : 1 ≤ a1)
    (hp2 : p2.Prime) (hp2_odd : Odd p2) (hp12 : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3 : p3.Prime) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hS1def : S * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hS2def : S * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnlt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hσ : S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hchk : checkPrefixBody M S = true) : False := by
  simp only [checkPrefixBody, show ¬ 2 * M ≤ S by omega, ↓reduceIte] at hchk
  have hgcd : Nat.gcd M S ∣ Δ :=
    gcd_dvd_delta
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M (p1 ^ a1)) (p2 ^ a2)) (p3 ^ a3))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right S (sigmaPE p1 a1)) (sigmaPE p2 a2)) (sigmaPE p3 a3)) hσ
  have hmaskM : maskHas (filterMask 15 (Nat.gcd M S)) Δ :=
    maskHas_filterMask (maskHas_15 hΔ) hgcd
  have hne0 : (filterMask 15 (Nat.gcd M S) == 0) = false :=
    beq_false_of_ne (maskHas_ne_zero hmaskM)
  simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hchk
  have hmem : p1 ∈ p1List := mem_p1List hp1 hp1_odd hp1_lo hp1_hi
  have hp1_chk := List.all_eq_true.mp hchk p1 hmem
  have hlt_sz : M * p1 * (p1 + 2) * (p1 + 4) < LIMIT := by
    have h1 : p1 ≤ p1 ^ a1 := base_le_pow hp1.pos ha1
    have h2 : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow hp2.pos ha2)
    have h3 : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow hp3.pos ha3)
    calc M * p1 * (p1 + 2) * (p1 + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M h1) h2) h3
      _ < LIMIT := hnlt
  rw [if_neg (by omega : ¬ LIMIT ≤ M * p1 * (p1 + 2) * (p1 + 4))] at hp1_chk
  have hab_gt : 2 * M * (p1 - 1) * (p1 + 1) * (p1 + 3) < S * p1 * (p1 + 2) * (p1 + 4) := by
    have ⟨hΔpos, _⟩ := maskHas_bounds hmaskM
    have hr1 := sigmaPE_ratio_lt_of_ge hp1.one_lt (le_refl p1) a1
    have hr2 := sigmaPE_ratio_lt_of_ge (by omega : 1 < p1 + 2) hp12 a2
    have hr3 := sigmaPE_ratio_lt_of_ge (by omega : 1 < p1 + 4) (by omega : p1 + 4 ≤ p3) a3
    have hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
        S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
    have hpos_r : 0 < (p1 - 1) * (p1 + 1) * (p1 + 3) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have h1 : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * ((p1 - 1) * (p1 + 1) * (p1 + 3)) <
        S * (sigmaPE p1 a1 * (p1 - 1)) * (sigmaPE p2 a2 * (p1 + 1)) * (sigmaPE p3 a3 * (p1 + 3)) := by
      have : S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((p1 - 1) * (p1 + 1) * (p1 + 3)) =
          S * (sigmaPE p1 a1 * (p1 - 1)) * (sigmaPE p2 a2 * (p1 + 1)) * (sigmaPE p3 a3 * (p1 + 3)) := by ring
      rw [← this]
      exact Nat.mul_lt_mul_of_pos_right hab hpos_r
    have h2 : S * (sigmaPE p1 a1 * (p1 - 1)) * (sigmaPE p2 a2 * (p1 + 1)) * (sigmaPE p3 a3 * (p1 + 3)) <
        S * (p1 * p1 ^ a1) * ((p1 + 2) * p2 ^ a2) * ((p1 + 4) * p3 ^ a3) :=
      nat_mul_lt_mul
        (nat_mul_lt_mul (Nat.mul_lt_mul_of_pos_left hr1 (by omega))
          (by simpa [show p1 + 2 - 1 = p1 + 1 by omega] using hr2))
        (by simpa [show p1 + 4 - 1 = p1 + 3 by omega] using hr3)
    have h3 := lt_trans h1 h2
    have h4 : 2 * M * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
        S * p1 * (p1 + 2) * (p1 + 4) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      calc 2 * M * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
          = 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * ((p1 - 1) * (p1 + 1) * (p1 + 3)) := by ring
        _ < S * (p1 * p1 ^ a1) * ((p1 + 2) * p2 ^ a2) * ((p1 + 4) * p3 ^ a3) := h3
        _ = S * p1 * (p1 + 2) * (p1 + 4) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
    exact Nat.lt_of_mul_lt_mul_right h4
  rw [if_neg (by omega : ¬ S * p1 * (p1 + 2) * (p1 + 4) ≤ 2 * M * (p1 - 1) * (p1 + 1) * (p1 + 3))] at hp1_chk
  have hp1_chk' : checkA1Loop M S p1 (filterMask 15 (Nat.gcd M S)) 7 (p1 ^ 1) (sigmaPE p1 1) = true := by
    simpa [pow_one, sigmaPE_one] using hp1_chk
  exact checkA1Loop_sound hMpos hS_gt hp1 hp1_lo hp1_chk' ha1 hp2 hp2_odd hp12 ha2
    hp3 hp23 ha3 hmaskM hS1def hS2def hnlt hσ

/- ### Part 5: Generic exponent loop and 3 balanced `decide +kernel` shards -/

private def checkExpLoop (q remMin : ℕ) (cont : ℕ → ℕ → Bool) (M0 S0 : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (LIMIT ≤ M0 * pe * remMin)
  | f + 1, pe, se =>
    if LIMIT ≤ M0 * pe * remMin then true
    else cont (M0 * pe) (S0 * se) && checkExpLoop q remMin cont M0 S0 f (pe * q) (se * q + 1)

private lemma checkExpLoop_sound {q remMin M0 S0 : ℕ} {cont : ℕ → ℕ → Bool}
    (hq : 1 ≤ q) :
    ∀ {f k : ℕ},
      checkExpLoop q remMin cont M0 S0 f (q ^ k) (sigmaPE q k) = true →
      ∀ {e : ℕ}, k ≤ e → M0 * q ^ e * remMin < LIMIT →
        cont (M0 * q ^ e) (S0 * sigmaPE q e) = true := by
  intro f
  induction f with
  | zero =>
    intro k hchk e hke hlt
    simp only [checkExpLoop, decide_eq_true_eq] at hchk
    have hpow : q ^ k ≤ q ^ e := Nat.pow_le_pow_right hq hke
    have hle : M0 * q ^ k * remMin ≤ M0 * q ^ e * remMin :=
      Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left M0 hpow)
    omega
  | succ f ih =>
    intro k hchk e hke hlt
    simp only [checkExpLoop] at hchk
    by_cases hlim : LIMIT ≤ M0 * q ^ k * remMin
    · have hpow : q ^ k ≤ q ^ e := Nat.pow_le_pow_right hq hke
      have hle : M0 * q ^ k * remMin ≤ M0 * q ^ e * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left M0 hpow)
      omega
    rw [if_neg hlim, Bool.and_eq_true] at hchk
    by_cases heq : e = k
    · subst heq; exact hchk.1
    · have hstep_pe : q ^ k * q = q ^ (k + 1) := (pow_succ q k).symm
      rw [hstep_pe, sigmaPE_succ_eq] at hchk
      exact ih hchk.2 (by omega : k + 1 ≤ e) hlt

private def checkE43 (M4 S4 : ℕ) : Bool :=
  checkExpLoop 43 (47 * 49 * 51) checkPrefixBody M4 S4 6 43 44

private def checkE37 (M3 S3 : ℕ) : Bool :=
  checkExpLoop 37 (43 * 47 * 49 * 51) checkE43 M3 S3 6 37 38

private def checkE31 (M2 S2 : ℕ) : Bool :=
  checkExpLoop 31 (37 * 43 * 47 * 49 * 51) checkE37 M2 S2 7 31 32

private def checkE23 (M1 S1 : ℕ) : Bool :=
  checkExpLoop 23 (31 * 37 * 43 * 47 * 49 * 51) checkE31 M1 S1 7 23 24

private lemma shard_e7_1 :
    checkE23 (27 * 7 ^ 1) (40 * sigmaPE 7 1) = true := by decide +kernel

private lemma shard_e7_2 :
    checkE23 (27 * 7 ^ 2) (40 * sigmaPE 7 2) = true := by decide +kernel

private lemma shard_e7_3 :
    checkE23 (27 * 7 ^ 3) (40 * sigmaPE 7 3) = true := by decide +kernel

private lemma shard_e7_ge4 :
    checkExpLoop 7 (23 * 31 * 37 * 43 * 47 * 49 * 51) checkE23 27 40 7 (7 ^ 4) (sigmaPE 7 4) = true := by
  decide +kernel

private lemma checkAllE7_sound {e7 e23 e31 e37 e43 : ℕ}
    (he7 : 1 ≤ e7) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he37 : 1 ≤ e37) (he43 : 1 ≤ e43)
    (hsz : 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 * (47 * 49 * 51) < LIMIT) :
    checkPrefixBody
      (27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43)
      (40 * sigmaPE 7 e7 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 37 e37 * sigmaPE 43 e43) = true := by
  have h1 : checkE23 (27 * 7 ^ e7) (40 * sigmaPE 7 e7) = true := by
    by_cases c1 : e7 = 1
    · subst c1; exact shard_e7_1
    by_cases c2 : e7 = 2
    · subst c2; exact shard_e7_2
    by_cases c3 : e7 = 3
    · subst c3; exact shard_e7_3
    have hge4 : 4 ≤ e7 := by omega
    have hlt1 : 27 * 7 ^ e7 * (23 * 31 * 37 * 43 * 47 * 49 * 51) < LIMIT := by
      have h23 : 23 ≤ 23 ^ e23 := base_le_pow (by norm_num) he23
      have h31 : 31 ≤ 31 ^ e31 := base_le_pow (by norm_num) he31
      have h37 : 37 ≤ 37 ^ e37 := base_le_pow (by norm_num) he37
      have h43 : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
      have hmul : 27 * 7 ^ e7 * (23 * 31 * 37 * 43 * 47 * 49 * 51) ≤
          27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 * (47 * 49 * 51) := by
        calc 27 * 7 ^ e7 * (23 * 31 * 37 * 43 * 47 * 49 * 51)
            = 27 * 7 ^ e7 * 23 * 31 * 37 * 43 * (47 * 49 * 51) := by ring
          _ ≤ 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 * (47 * 49 * 51) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul_left _ h23) h31) h37) h43)
      exact lt_of_le_of_lt hmul hsz
    exact checkExpLoop_sound (by norm_num) shard_e7_ge4 hge4 hlt1
  have h2 : checkE31 (27 * 7 ^ e7 * 23 ^ e23) (40 * sigmaPE 7 e7 * sigmaPE 23 e23) = true := by
    have hlt2 : 27 * 7 ^ e7 * 23 ^ e23 * (31 * 37 * 43 * 47 * 49 * 51) < LIMIT := by
      have h31 : 31 ≤ 31 ^ e31 := base_le_pow (by norm_num) he31
      have h37 : 37 ≤ 37 ^ e37 := base_le_pow (by norm_num) he37
      have h43 : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
      have hmul : 27 * 7 ^ e7 * 23 ^ e23 * (31 * 37 * 43 * 47 * 49 * 51) ≤
          27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 * (47 * 49 * 51) := by
        calc 27 * 7 ^ e7 * 23 ^ e23 * (31 * 37 * 43 * 47 * 49 * 51)
            = 27 * 7 ^ e7 * 23 ^ e23 * 31 * 37 * 43 * (47 * 49 * 51) := by ring
          _ ≤ 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 * (47 * 49 * 51) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul_left _ h31) h37) h43)
      exact lt_of_le_of_lt hmul hsz
    have h1' : checkExpLoop 23 (31 * 37 * 43 * 47 * 49 * 51) checkE31
        (27 * 7 ^ e7) (40 * sigmaPE 7 e7) 7 (23 ^ 1) (sigmaPE 23 1) = true := h1
    exact checkExpLoop_sound (by norm_num) h1' he23 hlt2
  have h3 : checkE37 (27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31)
      (40 * sigmaPE 7 e7 * sigmaPE 23 e23 * sigmaPE 31 e31) = true := by
    have hlt3 : 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * (37 * 43 * 47 * 49 * 51) < LIMIT := by
      have h37 : 37 ≤ 37 ^ e37 := base_le_pow (by norm_num) he37
      have h43 : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
      have hmul : 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * (37 * 43 * 47 * 49 * 51) ≤
          27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 * (47 * 49 * 51) := by
        calc 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * (37 * 43 * 47 * 49 * 51)
            = 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 * 43 * (47 * 49 * 51) := by ring
          _ ≤ 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 * (47 * 49 * 51) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h37) h43)
      exact lt_of_le_of_lt hmul hsz
    have h2' : checkExpLoop 31 (37 * 43 * 47 * 49 * 51) checkE37
        (27 * 7 ^ e7 * 23 ^ e23) (40 * sigmaPE 7 e7 * sigmaPE 23 e23) 7 (31 ^ 1) (sigmaPE 31 1) = true := h2
    exact checkExpLoop_sound (by norm_num) h2' he31 hlt3
  have h4 : checkE43 (27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37)
      (40 * sigmaPE 7 e7 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 37 e37) = true := by
    have hlt4 : 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * (43 * 47 * 49 * 51) < LIMIT := by
      have h43 : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
      have hmul : 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * (43 * 47 * 49 * 51) ≤
          27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 * (47 * 49 * 51) := by
        calc 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * (43 * 47 * 49 * 51)
            = 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 * (47 * 49 * 51) := by ring
          _ ≤ 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 * (47 * 49 * 51) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h43)
      exact lt_of_le_of_lt hmul hsz
    have h3' : checkExpLoop 37 (43 * 47 * 49 * 51) checkE43
        (27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31)
        (40 * sigmaPE 7 e7 * sigmaPE 23 e23 * sigmaPE 31 e31) 6 (37 ^ 1) (sigmaPE 37 1) = true := h3
    exact checkExpLoop_sound (by norm_num) h3' he37 hlt4
  have h4' : checkExpLoop 43 (47 * 49 * 51) checkPrefixBody
      (27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37)
      (40 * sigmaPE 7 e7 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 37 e37) 6 (43 ^ 1) (sigmaPE 43 1) = true := h4
  exact checkExpLoop_sound (by norm_num) h4' he43 hsz

/- ### Part 6: Main closure theorem -/

private lemma h2_main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2]
  intro xs ys hstruct _hpw hlt hweird hprim
  rcases hstruct with ⟨hF, hfold, hlen⟩
  -- Unpack xs (6 slots) and ys (3 tail primes)
  rcases xs with _ | ⟨⟨q3, e3⟩, xs1⟩; · cases hF
  rcases xs1 with _ | ⟨⟨q7, e7⟩, xs2⟩; · cases hF with | cons _ hF => cases hF
  rcases xs2 with _ | ⟨⟨q23, e23⟩, xs3⟩; · cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF
  rcases xs3 with _ | ⟨⟨q31, e31⟩, xs4⟩; · cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF
  rcases xs4 with _ | ⟨⟨q37, e37⟩, xs5⟩; · cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF
  rcases xs5 with _ | ⟨⟨q43, e43⟩, xs6⟩; · cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF
  rcases xs6 with _ | ⟨_, _⟩; swap; · cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF with | cons _ hF => cases hF
  rcases hF with _ | ⟨h3, hF⟩
  rcases hF with _ | ⟨h7, hF⟩
  rcases hF with _ | ⟨h23, hF⟩
  rcases hF with _ | ⟨h31, hF⟩
  rcases hF with _ | ⟨h37, hF⟩
  rcases hF with _ | ⟨h43, hF⟩
  cases hF
  dsimp only at h3 h7 h23 h31 h37 h43
  rcases h3 with ⟨_, hq3, _, he3_fix⟩; subst hq3
  have he3_eq : e3 = 3 := (he3_fix rfl).symm
  subst he3_eq
  rcases h7 with ⟨_, hq7, he7, _⟩; subst hq7
  rcases h23 with ⟨_, hq23, he23, _⟩; subst hq23
  rcases h31 with ⟨_, hq31, he31, _⟩; subst hq31
  rcases h37 with ⟨_, hq37, he37, _⟩; subst hq37
  rcases h43 with ⟨_, hq43, he43, _⟩; subst hq43
  rcases ys with _ | ⟨y1, ys1⟩; · simp at hlen
  rcases ys1 with _ | ⟨y2, ys2⟩; · simp at hlen
  rcases ys2 with _ | ⟨y3, ys3⟩; · simp at hlen
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hlen
  rcases y1 with ⟨p1, a1⟩
  rcases y2 with ⟨p2, a2⟩
  rcases y3 with ⟨p3, a3⟩
  dsimp only [List.foldr] at hfold
  rcases hfold with ⟨hp1_ge45, _, hp1_prime, hp1_odd, ha1,
    hp12, _, hp2_prime, hp2_odd, ha2,
    hp23, _, hp3_prime, hp3_odd, ha3, _⟩
  -- 45 is composite and p1 is odd prime, so 47 ≤ p1, 49 ≤ p2, 51 ≤ p3
  have hp1_ge47 : 47 ≤ p1 := by
    have h45 : ¬ Nat.Prime 45 := by decide
    have h46 : ¬ Nat.Prime 46 := by decide
    by_contra hlt47
    have hcases : p1 = 45 ∨ p1 = 46 := by omega
    rcases hcases with rfl | rfl
    · exact h45 hp1_prime
    · exact h46 hp1_prime
  have hp2_ge49 : 49 ≤ p2 := by omega
  have hp3_ge51 : 51 ≤ p3 := by omega
  set M := 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43
  set n := M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hn_eq : (([(3, 3), (7, e7), (23, e23), (31, e31), (37, e37), (43, e43)] ++
      [(p1, a1), (p2, a2), (p3, a3)]).map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod = n := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, n, M]
    ring
  rw [hn_eq] at hlt hweird hprim
  have hn_lt : n < LIMIT := hlt
  have hM_pos : 0 < M := by positivity
  have hp1_pow_gt1 : 1 < p1 ^ a1 := Nat.one_lt_pow (by omega) hp1_prime.one_lt
  have hp2_pow_gt1 : 1 < p2 ^ a2 := Nat.one_lt_pow (by omega) hp2_prime.one_lt
  have hp3_pow_gt1 : 1 < p3 ^ a3 := Nat.one_lt_pow (by omega) hp3_prime.one_lt
  have hn_pos : 0 < n := by positivity
  have hdef_of_prop : ∀ d : ℕ, d ∣ n → d < n → ∑ x ∈ d.divisors, x < 2 * d := by
    intro d hdvd hlt_d
    have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt_d⟩
    have hdef : d.Deficient := hprim d hmem
    rw [Nat.Deficient] at hdef
    have hprop := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
    omega
  -- Coprimality and exact divisor sums
  have hcop_pref : ∀ {q : ℕ}, q.Prime → 47 ≤ q → ∀ e : ℕ, Nat.Coprime M (q ^ e) := by
    intro q hq hq47 e
    have h1 : Nat.Coprime 27 q :=
      show Nat.Coprime (3 ^ 3) q from ((coprime_of_prime_gt hq (by decide) (by omega)).symm).pow_left 3
    have h2 : Nat.Coprime 7 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h3 : Nat.Coprime 23 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h4 : Nat.Coprime 31 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h5 : Nat.Coprime 37 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    have h6 : Nat.Coprime 43 q := (coprime_of_prime_gt hq (by decide) (by omega)).symm
    exact (((((h1.pow_right e).mul_left (h2.pow _ _)).mul_left (h3.pow _ _)).mul_left
      (h4.pow _ _)).mul_left (h5.pow _ _)).mul_left (h6.pow _ _)
  have hcop_M_p1 : Nat.Coprime M (p1 ^ a1) := hcop_pref hp1_prime hp1_ge47 a1
  have hcop_M_p2 : Nat.Coprime M (p2 ^ a2) := hcop_pref hp2_prime (by omega) a2
  have hcop_M_p3 : Nat.Coprime M (p3 ^ a3) := hcop_pref hp3_prime (by omega) a3
  have hcop_p1_p2 : Nat.Coprime (p1 ^ a1) (p2 ^ a2) :=
    ((coprime_of_prime_gt hp2_prime hp1_prime (by omega)).symm).pow _ _
  have hcop_p1_p3 : Nat.Coprime (p1 ^ a1) (p3 ^ a3) :=
    ((coprime_of_prime_gt hp3_prime hp1_prime (by omega)).symm).pow _ _
  have hcop_p2_p3 : Nat.Coprime (p2 ^ a2) (p3 ^ a3) :=
    ((coprime_of_prime_gt hp3_prime hp2_prime (by omega)).symm).pow _ _
  have hcop_M1_p2 : Nat.Coprime (M * p1 ^ a1) (p2 ^ a2) := hcop_M_p2.mul_left hcop_p1_p2
  have hcop_M2_p3 : Nat.Coprime (M * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (hcop_M_p3.mul_left hcop_p1_p3).mul_left hcop_p2_p3
  set S := 40 * sigmaPE 7 e7 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 37 e37 * sigmaPE 43 e43
  have hS_eq : ∑ d ∈ M.divisors, d = S := by
    have hc1 : Nat.Coprime (3 ^ 3) (7 ^ e7) := (by decide : Nat.Coprime 3 7).pow _ _
    have hc2 : Nat.Coprime (3 ^ 3 * 7 ^ e7) (23 ^ e23) :=
      ((by decide : Nat.Coprime 3 23).pow _ _).mul_left ((by decide : Nat.Coprime 7 23).pow _ _)
    have hc3 : Nat.Coprime (3 ^ 3 * 7 ^ e7 * 23 ^ e23) (31 ^ e31) :=
      (((by decide : Nat.Coprime 3 31).pow _ _).mul_left ((by decide : Nat.Coprime 7 31).pow _ _)).mul_left
        ((by decide : Nat.Coprime 23 31).pow _ _)
    have hc4 : Nat.Coprime (3 ^ 3 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31) (37 ^ e37) :=
      ((((by decide : Nat.Coprime 3 37).pow _ _).mul_left ((by decide : Nat.Coprime 7 37).pow _ _)).mul_left
        ((by decide : Nat.Coprime 23 37).pow _ _)).mul_left ((by decide : Nat.Coprime 31 37).pow _ _)
    have hc5 : Nat.Coprime (3 ^ 3 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37) (43 ^ e43) :=
      (((((by decide : Nat.Coprime 3 43).pow _ _).mul_left ((by decide : Nat.Coprime 7 43).pow _ _)).mul_left
        ((by decide : Nat.Coprime 23 43).pow _ _)).mul_left ((by decide : Nat.Coprime 31 43).pow _ _)).mul_left
        ((by decide : Nat.Coprime 37 43).pow _ _)
    have hM3 : M = 3 ^ 3 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 := rfl
    rw [hM3, sum_divisors_mul_coprime hc5, sum_divisors_mul_coprime hc4,
      sum_divisors_mul_coprime hc3, sum_divisors_mul_coprime hc2, sum_divisors_mul_coprime hc1,
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3),
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 7),
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 23),
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 31),
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 37),
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 43)]
    have h3 : sigmaPE 3 3 = 40 := by decide
    rw [h3]
  have hσ_n : ∑ d ∈ n.divisors, d = S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [show n = M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 from rfl,
      sum_divisors_mul_coprime hcop_M2_p3, sum_divisors_mul_coprime hcop_M1_p2,
      sum_divisors_mul_coprime hcop_M_p1, hS_eq,
      sum_divisors_prime_pow_eq_sigmaPE hp1_prime,
      sum_divisors_prime_pow_eq_sigmaPE hp2_prime,
      sum_divisors_prime_pow_eq_sigmaPE hp3_prime]
  have hab_n : 2 * n < ∑ d ∈ n.divisors, d := by
    have hab := hweird.1
    rw [Nat.Abundant] at hab
    have hprop := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  -- Uniform upper bound p1 ≤ 167 from monotone divisor-sum ratios
  have hp1_le167 : p1 ≤ 167 := by
    by_contra hgt
    have hc1 : 168 ≤ p1 := by omega
    have hc2 : 170 ≤ p2 := by omega
    have hc3 : 172 ≤ p3 := by omega
    have hr7 := sigmaPE_ratio_lt_of_ge (by omega : 1 < 7) (le_refl 7) e7
    have hr23 := sigmaPE_ratio_lt_of_ge (by omega : 1 < 23) (le_refl 23) e23
    have hr31 := sigmaPE_ratio_lt_of_ge (by omega : 1 < 31) (le_refl 31) e31
    have hr37 := sigmaPE_ratio_lt_of_ge (by omega : 1 < 37) (le_refl 37) e37
    have hr43 := sigmaPE_ratio_lt_of_ge (by omega : 1 < 43) (le_refl 43) e43
    have hrp1 := sigmaPE_ratio_lt_of_ge (by omega : 1 < 168) hc1 a1
    have hrp2 := sigmaPE_ratio_lt_of_ge (by omega : 1 < 170) hc2 a2
    have hrp3 := sigmaPE_ratio_lt_of_ge (by omega : 1 < 172) hc3 a3
    set D := 6 * 22 * 30 * 36 * 42 * 167 * 169 * 171
    have hmul : (∑ d ∈ n.divisors, d) * D <
        40 * (7 * 23 * 31 * 37 * 43 * 168 * 170 * 172) *
          (7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      have h1 : sigmaPE 7 e7 * 6 * (sigmaPE 23 e23 * 22) * (sigmaPE 31 e31 * 30) *
          (sigmaPE 37 e37 * 36) * (sigmaPE 43 e43 * 42) *
          (sigmaPE p1 a1 * 167) * (sigmaPE p2 a2 * 169) * (sigmaPE p3 a3 * 171) <
          (7 * 7 ^ e7) * (23 * 23 ^ e23) * (31 * 31 ^ e31) * (37 * 37 ^ e37) *
          (43 * 43 ^ e43) * (168 * p1 ^ a1) * (170 * p2 ^ a2) * (172 * p3 ^ a3) :=
        nat_mul_lt_mul
          (nat_mul_lt_mul
            (nat_mul_lt_mul
              (nat_mul_lt_mul
                (nat_mul_lt_mul
                  (nat_mul_lt_mul
                    (nat_mul_lt_mul hr7 hr23) hr31) hr37) hr43) hrp1) hrp2) hrp3
      have h2 := Nat.mul_lt_mul_of_pos_left h1 (by norm_num : 0 < 40)
      calc (∑ d ∈ n.divisors, d) * D
          = 40 * (sigmaPE 7 e7 * 6 * (sigmaPE 23 e23 * 22) * (sigmaPE 31 e31 * 30) *
              (sigmaPE 37 e37 * 36) * (sigmaPE 43 e43 * 42) *
              (sigmaPE p1 a1 * 167) * (sigmaPE p2 a2 * 169) * (sigmaPE p3 a3 * 171)) := by
            rw [hσ_n]; dsimp [S, D]; ring
        _ < 40 * ((7 * 7 ^ e7) * (23 * 23 ^ e23) * (31 * 31 ^ e31) * (37 * 37 ^ e37) *
              (43 * 43 ^ e43) * (168 * p1 ^ a1) * (170 * p2 ^ a2) * (172 * p3 ^ a3)) := h2
        _ = 40 * (7 * 23 * 31 * 37 * 43 * 168 * 170 * 172) *
              (7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
    have hlt_ab : 2 * n * D < (∑ d ∈ n.divisors, d) * D :=
      Nat.mul_lt_mul_of_pos_right hab_n (by positivity)
    have hcontra := lt_trans hlt_ab hmul
    have h2n : 2 * n * D = (2 * 27 * D) *
        (7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      dsimp [n, M]; ring
    rw [h2n] at hcontra
    have hnum := Nat.lt_of_mul_lt_mul_right hcontra
    have hbad : 40 * (7 * 23 * 31 * 37 * 43 * 168 * 170 * 172) ≤ 2 * 27 * D := by decide
    omega
  -- Size upper bounds on p2, p3 from n < 10^21
  have hM_ge_base : 214398387 ≤ M := by
    have h7 : 7 ≤ 7 ^ e7 := base_le_pow (by norm_num) he7
    have h23 : 23 ≤ 23 ^ e23 := base_le_pow (by norm_num) he23
    have h31 : 31 ≤ 31 ^ e31 := base_le_pow (by norm_num) he31
    have h37 : 37 ≤ 37 ^ e37 := base_le_pow (by norm_num) he37
    have h43 : 43 ≤ 43 ^ e43 := base_le_pow (by norm_num) he43
    have h1 : 27 * 7 * 23 * 31 * 37 * 43 ≤ M :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 27 h7) h23) h31) h37) h43
    omega
  have hp2_le_sz : p2 ≤ 315021 := by
    have h1 : 214398387 * 47 * p2 * p2 < LIMIT := by
      have hp1_le : 47 ≤ p1 ^ a1 := le_trans hp1_ge47 (base_le_pow hp1_prime.pos ha1)
      have hp2_le : p2 ≤ p2 ^ a2 := base_le_pow hp2_prime.pos ha2
      have hp3_le : p2 ≤ p3 ^ a3 := le_trans (by omega : p2 ≤ p3) (base_le_pow hp3_prime.pos ha3)
      calc 214398387 * 47 * p2 * p2 ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_base hp1_le) hp2_le) hp3_le
        _ < LIMIT := hn_lt
    by_contra hgt
    have hge : 315022 ≤ p2 := by omega
    have hsq : 214398387 * 47 * 315022 * 315022 ≤ 214398387 * 47 * p2 * p2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hge) hge
    have hbad : LIMIT ≤ 214398387 * 47 * 315022 * 315022 := by norm_num [LIMIT]
    omega
  have hp3_le_sz : p3 ≤ 2025471599 := by
    have h1 : 214398387 * 47 * 49 * p3 < LIMIT := by
      have hp1_le : 47 ≤ p1 ^ a1 := le_trans hp1_ge47 (base_le_pow hp1_prime.pos ha1)
      have hp2_le : 49 ≤ p2 ^ a2 := le_trans hp2_ge49 (base_le_pow hp2_prime.pos ha2)
      have hp3_le : p3 ≤ p3 ^ a3 := base_le_pow hp3_prime.pos ha3
      calc 214398387 * 47 * 49 * p3 ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge_base hp1_le) hp2_le) hp3_le
        _ < LIMIT := hn_lt
    norm_num [LIMIT] at h1; omega
  -- Step 2: 8-step GoodCov lift from 4347 = 27 * 7 * 23 to n
  have hcov1 : GoodCov (4347 * 7 ^ (e7 - 1)).divisors (3314 * 7 ^ (e7 - 1)) :=
    goodCov_mul_res_pow (by norm_num) (by decide) (by norm_num : (621 : ℕ) ∣ 4347)
      (by decide : ¬ (7 : ℕ) ∣ 621) res7_cover base4347_goodCov (by norm_num) (e7 - 1)
  have hm1_eq : 4347 * 7 ^ (e7 - 1) = 27 * 7 ^ e7 * 23 := by
    have h7 : 7 * 7 ^ (e7 - 1) = 7 ^ e7 := by
      conv_rhs => rw [show e7 = (e7 - 1) + 1 by omega, pow_succ]
      ring
    calc 4347 * 7 ^ (e7 - 1) = 27 * (7 * 7 ^ (e7 - 1)) * 23 := by ring
      _ = 27 * 7 ^ e7 * 23 := by rw [h7]
  rw [hm1_eq] at hcov1
  set U1 := 3314 * 7 ^ (e7 - 1)
  have hU1_ge : 3314 ≤ U1 := Nat.le_mul_of_pos_right 3314 (Nat.pow_pos (by norm_num))
  have h189_dvd : 189 ∣ 27 * 7 ^ e7 * 23 := by
    have h7 : 7 ∣ 7 ^ e7 := dvd_pow_self 7 (by omega)
    rcases h7 with ⟨k, hk⟩
    exact ⟨k * 23, by rw [hk]; ring⟩
  have hcov2 : GoodCov (27 * 7 ^ e7 * 23 * 23 ^ (e23 - 1)).divisors (U1 * 23 ^ (e23 - 1)) :=
    goodCov_mul_res_pow (by positivity) (by decide) h189_dvd
      (by decide : ¬ (23 : ℕ) ∣ 189) res23_cover hcov1 (by omega) (e23 - 1)
  have hm2_eq : 27 * 7 ^ e7 * 23 * 23 ^ (e23 - 1) = 27 * 7 ^ e7 * 23 ^ e23 := by
    have h23 : 23 * 23 ^ (e23 - 1) = 23 ^ e23 := by
      conv_rhs => rw [show e23 = (e23 - 1) + 1 by omega, pow_succ]
      ring
    calc 27 * 7 ^ e7 * 23 * 23 ^ (e23 - 1) = 27 * 7 ^ e7 * (23 * 23 ^ (e23 - 1)) := by ring
      _ = 27 * 7 ^ e7 * 23 ^ e23 := by rw [h23]
  rw [hm2_eq] at hcov2
  set U2 := U1 * 23 ^ (e23 - 1)
  have hU2_ge : 3314 ≤ U2 := le_trans hU1_ge (Nat.le_mul_of_pos_right U1 (Nat.pow_pos (by norm_num)))
  have hnd31 : ¬ (31 : ℕ) ∣ 27 * 7 ^ e7 * 23 ^ e23 :=
    not_dvd_of_coprime_prime (by decide)
      ((((by decide : Nat.Coprime 27 31)).mul_left ((by decide : Nat.Coprime 7 31).pow_left e7)).mul_left
        ((by decide : Nat.Coprime 23 31).pow_left e23))
  have hcov3 := goodCov_mul_prime_pow (by positivity) (by decide) hnd31 hcov2 (by omega) e31
  set U3 := U2 * 31 ^ e31
  have hU3_ge : 3314 * 31 ≤ U3 := Nat.mul_le_mul hU2_ge (base_le_pow (by norm_num) he31)
  have hnd37 : ¬ (37 : ℕ) ∣ 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 :=
    not_dvd_of_coprime_prime (by decide)
      (((((by decide : Nat.Coprime 27 37)).mul_left ((by decide : Nat.Coprime 7 37).pow_left e7)).mul_left
        ((by decide : Nat.Coprime 23 37).pow_left e23)).mul_left ((by decide : Nat.Coprime 31 37).pow_left e31))
  have hcov4 := goodCov_mul_prime_pow (by positivity) (by decide) hnd37 hcov3 (by omega) e37
  set U4 := U3 * 37 ^ e37
  have hU4_ge : 3314 * 31 * 37 ≤ U4 := Nat.mul_le_mul hU3_ge (base_le_pow (by norm_num) he37)
  have hnd43 : ¬ (43 : ℕ) ∣ 27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 :=
    not_dvd_of_coprime_prime (by decide)
      ((((((by decide : Nat.Coprime 27 43)).mul_left ((by decide : Nat.Coprime 7 43).pow_left e7)).mul_left
        ((by decide : Nat.Coprime 23 43).pow_left e23)).mul_left ((by decide : Nat.Coprime 31 43).pow_left e31)).mul_left
        ((by decide : Nat.Coprime 37 43).pow_left e37))
  have hcov5 := goodCov_mul_prime_pow (by positivity) (by decide) hnd43 hcov4 (by omega) e43
  set U5 := U4 * 43 ^ e43
  have hU5_ge : 3314 * 31 * 37 * 43 ≤ U5 := Nat.mul_le_mul hU4_ge (base_le_pow (by norm_num) he43)
  have hnd_p1 : ¬ p1 ∣ M :=
    not_dvd_of_coprime_prime hp1_prime (by simpa [pow_one] using hcop_pref hp1_prime hp1_ge47 1)
  have hcov6 := goodCov_mul_prime_pow hM_pos hp1_prime hnd_p1 hcov5 (by omega) a1
  set U6 := U5 * p1 ^ a1
  have hU6_ge : 3314 * 31 * 37 * 43 * 47 ≤ U6 :=
    Nat.mul_le_mul hU5_ge (le_trans hp1_ge47 (base_le_pow hp1_prime.pos ha1))
  have hnd_p2 : ¬ p2 ∣ M * p1 ^ a1 := by
    have hc1 : Nat.Coprime M p2 := by simpa [pow_one] using hcop_pref hp2_prime (by omega) 1
    exact not_dvd_of_coprime_prime hp2_prime
      (hc1.mul_left (((coprime_of_prime_gt hp2_prime hp1_prime (by omega)).symm).pow_left a1))
  have hcov7 := goodCov_mul_prime_pow (by positivity) hp2_prime hnd_p2 hcov6 (by omega) a2
  set U7 := U6 * p2 ^ a2
  have hU7_ge : 3314 * 31 * 37 * 43 * 47 * 49 ≤ U7 :=
    Nat.mul_le_mul hU6_ge (le_trans hp2_ge49 (base_le_pow hp2_prime.pos ha2))
  have hnd_p3 : ¬ p3 ∣ M * p1 ^ a1 * p2 ^ a2 := by
    have hc1 : Nat.Coprime M p3 := by simpa [pow_one] using hcop_pref hp3_prime (by omega) 1
    exact not_dvd_of_coprime_prime hp3_prime
      ((hc1.mul_left (((coprime_of_prime_gt hp3_prime hp1_prime (by omega)).symm).pow_left a1)).mul_left
        (((coprime_of_prime_gt hp3_prime hp2_prime (by omega)).symm).pow_left a2))
  have hcov8 := goodCov_mul_prime_pow (by positivity) hp3_prime hnd_p3 hcov7 (by omega) a3
  set U8 := U7 * p3 ^ a3
  have hU8_eq : 4347 * U8 = 3314 * n := by
    have h7 : 7 * 7 ^ (e7 - 1) = 7 ^ e7 := by
      conv_rhs => rw [show e7 = (e7 - 1) + 1 by omega, pow_succ]
      ring
    have h23 : 23 * 23 ^ (e23 - 1) = 23 ^ e23 := by
      conv_rhs => rw [show e23 = (e23 - 1) + 1 by omega, pow_succ]
      ring
    dsimp [U8, U7, U6, U5, U4, U3, U2, U1, n, M]
    calc 4347 * (3314 * 7 ^ (e7 - 1) * 23 ^ (e23 - 1) * 31 ^ e31 * 37 ^ e37 * 43 ^ e43 *
            p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
        = 3314 * (27 * (7 * 7 ^ (e7 - 1)) * (23 * 23 ^ (e23 - 1)) * 31 ^ e31 * 37 ^ e37 *
            43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
      _ = 3314 * (27 * 7 ^ e7 * 23 ^ e23 * 31 ^ e31 * 37 ^ e37 *
            43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by rw [h7, h23]
  -- Proper-divisor deficiencies and Δ ∈ {2, 6, 14, 18}
  have hM_def : S < 2 * M := by
    have hdvd : M ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M _) _) _
    have hlt_M : M < n := by
      have hgt : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        calc 1 < p1 ^ a1 := hp1_pow_gt1
          _ ≤ p1 ^ a1 * (p2 ^ a2 * p3 ^ a3) := Nat.le_mul_of_pos_right _ (by positivity)
          _ = p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by ring
      calc M < M * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := lt_mul_of_one_lt_right hM_pos hgt
        _ = n := by dsimp [n]; ring
    exact hS_eq ▸ hdef_of_prop M hdvd hlt_M
  have hS1_def : S * sigmaPE p1 a1 < 2 * (M * p1 ^ a1) := by
    have hdvd : M * p1 ^ a1 ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hlt_M1 : M * p1 ^ a1 < n := by
      have hgt : 1 < p2 ^ a2 * p3 ^ a3 :=
        lt_of_lt_of_le hp2_pow_gt1 (Nat.le_mul_of_pos_right _ (by positivity))
      calc M * p1 ^ a1 < (M * p1 ^ a1) * (p2 ^ a2 * p3 ^ a3) :=
            lt_mul_of_one_lt_right (by positivity) hgt
        _ = n := by dsimp [n]; ring
    have h := hdef_of_prop (M * p1 ^ a1) hdvd hlt_M1
    rwa [sum_divisors_mul_coprime hcop_M_p1, hS_eq, sum_divisors_prime_pow_eq_sigmaPE hp1_prime] at h
  have hS2_def : S * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2) := by
    have hdvd : M * p1 ^ a1 * p2 ^ a2 ∣ n := dvd_mul_right _ _
    have hlt_M2 : M * p1 ^ a1 * p2 ^ a2 < n :=
      lt_mul_of_one_lt_right (by positivity) hp3_pow_gt1
    have h := hdef_of_prop (M * p1 ^ a1 * p2 ^ a2) hdvd hlt_M2
    rwa [sum_divisors_mul_coprime hcop_M1_p2, sum_divisors_mul_coprime hcop_M_p1, hS_eq,
      sum_divisors_prime_pow_eq_sigmaPE hp1_prime,
      sum_divisors_prime_pow_eq_sigmaPE hp2_prime] at h
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hΔ_eq : ∑ d ∈ n.divisors, d = 2 * n + Δ := (Nat.add_sub_of_le hab_n.le).symm
  have hΔ_mul : 50 * Δ < 2 * n := by
    have hr3 := sigmaPE_ratio_lt_of_ge (by omega : 1 < 51) hp3_ge51 a3
    have h1 : (∑ d ∈ n.divisors, d) * 50 < 2 * n * 51 := by
      have hmul := nat_mul_lt_mul hS2_def hr3
      calc (∑ d ∈ n.divisors, d) * 50
          = (S * sigmaPE p1 a1 * sigmaPE p2 a2) * (sigmaPE p3 a3 * (51 - 1)) := by rw [hσ_n]; ring
        _ < 2 * (M * p1 ^ a1 * p2 ^ a2) * (51 * p3 ^ a3) := hmul
        _ = 2 * n * 51 := by dsimp [n]; ring
    exact delta_mul50_of_sigma_lt hΔ_eq h1
  have ⟨hΔ_le_U8, hΔ_lt_n⟩ := delta_le_of_mul_50_4347 hU8_eq hΔ_mul
  have hΔ_gap : isGap Δ = true := by
    by_contra hng
    have hf : isGap Δ = false := Bool.eq_false_iff.mpr hng
    rcases hcov8 Δ hΔ_le_U8 hf with ⟨T, hTsub, hTsum⟩
    have hTprop : T ⊆ n.properDivisors :=
      subset_properDivisors_of_sum_lt hTsub (hTsum.trans_lt hΔ_lt_n)
    exact hweird.2 (pseudoperfect_of_sub_eq hn_pos hab_n hTprop hTsum)
  have h4_dvd_σ : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hσ_n]
    refine ⟨10 * sigmaPE 7 e7 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 37 e37 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by dsimp [S]; ring⟩
  have hodd_n : Odd n := by
    dsimp [n, M]
    exact ((((((((by decide : Odd 27).mul ((by decide : Odd 7).pow)).mul
      ((by decide : Odd 23).pow)).mul ((by decide : Odd 31).pow)).mul
      ((by decide : Odd 37).pow)).mul ((by decide : Odd 43).pow)).mul
      hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow
  have hΔ_mod4 : Δ % 4 = 2 := delta_mod4_eq_two h4_dvd_σ hodd_n hΔ_eq
  have hΔ_four : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 := eq_of_isGap_mod4 hΔ_gap hΔ_mod4
  -- Step 3: Discharge via the 4 compact decide +kernel shards
  have hS_gt18 : 18 < S := by
    have h1 := sigmaPE_pos 7 e7
    have h2 := sigmaPE_pos 23 e23
    have h3 := sigmaPE_pos 31 e31
    have h4 := sigmaPE_pos 37 e37
    have h5 := sigmaPE_pos 43 e43
    have hprod : 1 ≤ sigmaPE 7 e7 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 37 e37 * sigmaPE 43 e43 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4) h5
    dsimp [S]
    calc 18 < 40 := by norm_num
      _ ≤ 40 * (sigmaPE 7 e7 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 37 e37 * sigmaPE 43 e43) :=
          Nat.le_mul_of_pos_right 40 hprod
      _ = 40 * sigmaPE 7 e7 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 37 e37 * sigmaPE 43 e43 := by ring
  have hsz_pref : M * (47 * 49 * 51) < LIMIT := by
    have h1 : 47 ≤ p1 ^ a1 := le_trans hp1_ge47 (base_le_pow hp1_prime.pos ha1)
    have h2 : 49 ≤ p2 ^ a2 := le_trans hp2_ge49 (base_le_pow hp2_prime.pos ha2)
    have h3 : 51 ≤ p3 ^ a3 := le_trans hp3_ge51 (base_le_pow hp3_prime.pos ha3)
    calc M * (47 * 49 * 51) = M * 47 * 49 * 51 := by ring
      _ ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M h1) h2) h3
      _ < LIMIT := hn_lt
  have hchk := checkAllE7_sound he7 he23 he31 he37 he43 hsz_pref
  have hσ_eq : S * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ := by
    rw [← hσ_n]; exact hΔ_eq
  exact checkPrefixBody_sound hM_pos hS_gt18 hM_def hp1_prime hp1_odd hp1_ge47 hp1_le167 ha1
    hp2_prime hp2_odd hp12 ha2 hp3_prime hp23 ha3 hΔ_four hS1_def hS2_def hn_lt hσ_eq hchk

end Erdos470Cutoff45H2_3_7_23_31_37_43

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 :=
  Erdos470Cutoff45H2_3_7_23_31_37_43.h2_main
