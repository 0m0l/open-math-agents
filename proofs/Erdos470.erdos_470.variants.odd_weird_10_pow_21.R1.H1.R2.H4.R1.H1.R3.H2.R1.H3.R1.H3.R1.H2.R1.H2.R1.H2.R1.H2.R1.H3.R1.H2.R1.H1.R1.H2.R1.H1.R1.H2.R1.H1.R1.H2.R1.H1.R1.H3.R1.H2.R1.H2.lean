import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- establishes a new 3591 = 3³·7·19 GoodCov interval-lifting base and multi-delta exact-excess
-- refutation, adapting the audited lifting and 4-shard 3-tail architecture from @bdolan02's
-- accepted cutoffs 63 H3, 61 H3, 63 H2, 69 H4, 73 H4, 75 H4, and 81 H4.

/-!
# Closure of `[(3,3,false),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(59,1,false),(67,1,false)]`, Cutoff 69, 3 Tails (`n < 10^21`)

Proves `H2`: no primitive abundant odd weird number `n < 10^21` has prime factorization
`7 · 3^a · 19^b · 29^c · 31^d · 59^e · 67^f · q₁^e₁ · q₂^e₂ · q₃^e₃` with
`a ≥ 3`, `b, c, d, e, f, e₁, e₂, e₃ ≥ 1`, and odd primes `69 ≤ q₁ < q₂ < q₃` (so `71 ≤ q₁`).

1. **Abundance upper bound:** Deficiency of `n / q₃^e₃` and `75 ≤ q₃` give `37 · Δ < n`,
   where `Δ = σ(n) - 2n`.
2. **Unified `GoodCov` divisor-sum lifting from `3591 = 27 · 7 · 19`:**
   - Certifies `GoodCov (3591).divisors 2763` with gap set `{2, 5, 6, 14, 15, 18, 42, 45}`.
   - Lifts raised powers `3^(a-3)` (`res3_cover` on `133`, `B = 8`) and `19^(b-1)`
     (`res19_cover` on `189`, `B = 37`) via `goodCov_mul_res_pow`, then coprime prime powers
     `29^c, 31^d, 59^e, 67^f, q₁^e₁, q₂^e₂, q₃^e₃` via `goodCov_mul_prime_pow` (`47 · p + 44 ≤ U`)
     to `GoodCov n.divisors Uₙ` with `3591 · Uₙ = 2763 · n > 3591 · Δ`, forcing `isGap Δ = true`.
3. **Five-value excess set `Δ ∈ {2, 6, 14, 18, 42}` and modular exclusions:**
   - `8 = σ(7) ∣ σ(n)` and `Odd n` give `Δ % 4 = 2`, isolating `Δ ∈ {2, 6, 14, 18, 42}`.
   - Since `19, 29, 31, 59, 67, 27, 63 ∣ n` and none divides any `Δ ∈ {2, 6, 14, 18, 42}`,
     none of `{19, 29, 31, 59, 67}` divides any `sigmaPE p k` (`badSE`), and neither `27` nor
     `63` divides any prefix product of `σ(n)` (`badS`). Furthermore, `9 ∣ S₂ → Δ = 18`,
     `3 ∣ S₂ → Δ ∈ {6, 18, 42}`, and `7 ∣ S₂ → Δ ∈ {14, 42}`.
4. **Nested sound refutation:**
   - Nested `checkExpMod` over `3, 19, 29, 31, 59, 67` into `checkQ1Blocks` (`40 × 8`),
     `checkTailQ2` / `checkQ2Blocks` (`70 × 32`), and O(1) `checkQ3_all`, verified via four pure
     `decide +kernel` shards (`cert_a3`, `cert_a4`, `cert_a5`, `cert_a6p`; `3,836` calls total).
-/

namespace Erdos470Cutoff69H2

private abbrev LIMIT : ℕ := 10 ^ 21

/- ### 1. Pure-ℕ divisor-sum and arithmetic helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    rw [sigmaPE_succ_eq]
    have h1 : (1 + p * sigmaPE p e) * (p - 1) = (p - 1) + p * (sigmaPE p e * (p - 1)) := by ring
    rw [h1, pow_succ']
    have h2 : p * (sigmaPE p e * (p - 1)) + p ≤ p * (p * p ^ e) := by
      have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt ih)
      simpa [Nat.mul_succ] using this
    omega

private lemma sigmaPE_bound_step {p q e : ℕ} (hp : 2 ≤ p) (hq : p ≤ q) :
    sigmaPE q e * (p - 1) < p * q ^ e := by
  have h0 := sigmaPE_mul_sub_lt (p := q) (by omega) e
  have h1 : q * (p - 1) ≤ p * (q - 1) := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    nlinarith
  have h2 := Nat.mul_lt_mul_of_pos_right h0 (by omega : 0 < p - 1)
  have h3 := Nat.mul_le_mul_right (q ^ e) h1
  have h4 : sigmaPE q e * (p - 1) * (q - 1) < p * q ^ e * (q - 1) := by
    calc sigmaPE q e * (p - 1) * (q - 1)
        = sigmaPE q e * (q - 1) * (p - 1) := by ring
      _ < q * q ^ e * (p - 1) := h2
      _ = q * (p - 1) * q ^ e := by ring
      _ ≤ p * (q - 1) * q ^ e := h3
      _ = p * q ^ e * (q - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h4

private lemma sigmaPE_ratio_step (p k : ℕ) :
    sigmaPE p k * p ^ (k + 1) ≤ sigmaPE p (k + 1) * p ^ k := by
  rw [sigmaPE_succ_eq, pow_succ]
  calc sigmaPE p k * (p ^ k * p)
      = p * sigmaPE p k * p ^ k := by ring
    _ ≤ (1 + p * sigmaPE p k) * p ^ k := Nat.mul_le_mul_right _ (by omega)

private lemma sigmaPE_ratio_mono {p : ℕ} (hp : 0 < p) {k e : ℕ} (hke : k ≤ e) :
    sigmaPE p k * p ^ e ≤ sigmaPE p e * p ^ k := by
  induction e with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact le_refl _
  | succ e ih =>
    rcases eq_or_lt_of_le hke with rfl | hlt
    · exact le_refl _
    · have hk_le : k ≤ e := by omega
      have h1 := ih hk_le
      have h2 := sigmaPE_ratio_step p e
      have hpe : 0 < p ^ e := pow_pos hp e
      have h3 : sigmaPE p k * p ^ (e + 1) * p ^ e ≤ sigmaPE p (e + 1) * p ^ k * p ^ e := by
        calc sigmaPE p k * p ^ (e + 1) * p ^ e
            = (sigmaPE p k * p ^ e) * p ^ (e + 1) := by ring
          _ ≤ (sigmaPE p e * p ^ k) * p ^ (e + 1) := Nat.mul_le_mul_right _ h1
          _ = (sigmaPE p e * p ^ (e + 1)) * p ^ k := by ring
          _ ≤ (sigmaPE p (e + 1) * p ^ e) * p ^ k := Nat.mul_le_mul_right _ h2
          _ = sigmaPE p (e + 1) * p ^ k * p ^ e := by ring
      exact Nat.le_of_mul_le_mul_right h3 hpe

private lemma le_pow_of_pos (q : ℕ) {e : ℕ} (he : 0 < e) : q ≤ q ^ e :=
  Nat.le_self_pow he.ne' q

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sig_mul_pow {m q : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ m) (e : ℕ) :
    ∑ d ∈ (m * q ^ e).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE q e := by
  have hcop : Nat.Coprime m (q ^ e) := ((hq.coprime_iff_not_dvd.mpr hnd).symm).pow_right e
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hq]

private lemma ndvd_pow {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) (e : ℕ) :
    ¬ q ∣ p ^ e := by
  intro h
  have h1 := hq.dvd_of_dvd_pow h
  exact hne ((hp.eq_one_or_self_of_dvd q h1).resolve_left hq.ne_one)

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (ha : ¬ q ∣ a) (hb : ¬ q ∣ b) :
    ¬ q ∣ a * b := fun h => (hq.dvd_mul.mp h).elim ha hb

private lemma def_of_proper {n d : ℕ} (hdef : ∀ x ∈ n.properDivisors, x.Deficient)
    (hdvd : d ∣ n) (hlt : d < n) : ∑ x ∈ d.divisors, x < 2 * d := by
  have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  have hd := hdef d hmem
  rw [Nat.Deficient] at hd
  have hsplit : ∑ x ∈ d.divisors, x = (∑ x ∈ d.properDivisors, x) + d := by
    have hdpos : d ≠ 0 := by
      intro h0; subst h0; simp at hd
    rw [← Nat.insert_self_properDivisors hdpos, Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  omega

private lemma one_lt_mul_of_ge {a b : ℕ} (ha : 2 ≤ a) (hb : 0 < b) : 1 < a * b := by
  have h1 : 2 * 1 ≤ a * b := Nat.mul_le_mul ha (Nat.succ_le_of_lt hb)
  omega

private lemma def_of_mul_factor {n d k : ℕ} (hdef : ∀ x ∈ n.properDivisors, x.Deficient)
    (hd : 0 < d) (hk : 1 < k) (heq : d * k = n) : ∑ x ∈ d.divisors, x < 2 * d :=
  def_of_proper hdef ⟨k, heq.symm⟩ (heq ▸ lt_mul_of_one_lt_right hd hk)

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private lemma abundant_lt_sigma {n : ℕ} (hAb : n.Abundant) :
    2 * n < ∑ d ∈ n.divisors, d := by
  have hn : 0 < n := by
    by_contra h0
    have hzero : n = 0 := by omega
    subst hzero
    simp [Nat.Abundant] at hAb
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  rw [Nat.Abundant] at hAb
  omega

/- ### 2. Subset-sum coverage `GoodCov` from `3591 = 27 * 7 * 19` and lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 5 || s == 6 || s == 14 || s == 15 || s == 18 || s == 42 || s == 45

private lemma isGap_false_of_ge46 {s : ℕ} (hs : 46 ≤ s) : isGap s = false := by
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
  [[], [1], [21], [3], [1, 3], [3, 21], [1, 3, 21], [7], [1, 7], [9], [3, 7], [1, 3, 7],
   [3, 9], [1, 3, 9], [3, 9, 21], [1, 3, 9, 21], [7, 9], [1, 7, 9], [7, 9, 21]]

private lemma res3_cover :
    ∀ j < 3, ∃ s ≤ 8, s % 3 = j ∧ HasSum (133 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 133 3 8 res3Tbl = true)

private lemma res19_cover :
    ∀ j < 19, ∃ s ≤ 37, s % 19 = j ∧ HasSum (189 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 189 19 37 res19Tbl = true)

/- ### 3. Prime facts, divisor-sum formula, and reduction to `Δ ∈ {2, 6, 14, 18, 42}` -/

private lemma prime_3 : (3 : ℕ).Prime := by norm_num
private lemma prime_7 : (7 : ℕ).Prime := by norm_num
private lemma prime_19 : (19 : ℕ).Prime := by norm_num
private lemma prime_29 : (29 : ℕ).Prime := by norm_num
private lemma prime_31 : (31 : ℕ).Prime := by norm_num
private lemma prime_59 : (59 : ℕ).Prime := by norm_num
private lemma prime_67 : (67 : ℕ).Prime := by norm_num

private lemma sig_7 : ∑ d ∈ (7 : ℕ).divisors, d = 8 := by decide

private lemma ndvd_7_of_ne7 {p : ℕ} (hp : p.Prime) (hne : p ≠ 7) : ¬ p ∣ 7 := by
  simpa using ndvd_pow hp prime_7 hne 1

private lemma sig_prefix6 {a b c d e f : ℕ} :
    ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f := by
  have h3 : ¬ 3 ∣ 7 := ndvd_7_of_ne7 prime_3 (by omega)
  have h19 : ¬ 19 ∣ 7 * 3 ^ a :=
    ndvd_mul2 prime_19 (ndvd_7_of_ne7 prime_19 (by omega)) (ndvd_pow prime_19 prime_3 (by omega) a)
  have h29 : ¬ 29 ∣ 7 * 3 ^ a * 19 ^ b :=
    ndvd_mul2 prime_29
      (ndvd_mul2 prime_29 (ndvd_7_of_ne7 prime_29 (by omega)) (ndvd_pow prime_29 prime_3 (by omega) a))
      (ndvd_pow prime_29 prime_19 (by omega) b)
  have h31 : ¬ 31 ∣ 7 * 3 ^ a * 19 ^ b * 29 ^ c :=
    ndvd_mul2 prime_31
      (ndvd_mul2 prime_31
        (ndvd_mul2 prime_31 (ndvd_7_of_ne7 prime_31 (by omega)) (ndvd_pow prime_31 prime_3 (by omega) a))
        (ndvd_pow prime_31 prime_19 (by omega) b))
      (ndvd_pow prime_31 prime_29 (by omega) c)
  have h59 : ¬ 59 ∣ 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d :=
    ndvd_mul2 prime_59
      (ndvd_mul2 prime_59
        (ndvd_mul2 prime_59
          (ndvd_mul2 prime_59 (ndvd_7_of_ne7 prime_59 (by omega)) (ndvd_pow prime_59 prime_3 (by omega) a))
          (ndvd_pow prime_59 prime_19 (by omega) b))
        (ndvd_pow prime_59 prime_29 (by omega) c))
      (ndvd_pow prime_59 prime_31 (by omega) d)
  have h67 : ¬ 67 ∣ 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e :=
    ndvd_mul2 prime_67
      (ndvd_mul2 prime_67
        (ndvd_mul2 prime_67
          (ndvd_mul2 prime_67
            (ndvd_mul2 prime_67 (ndvd_7_of_ne7 prime_67 (by omega)) (ndvd_pow prime_67 prime_3 (by omega) a))
            (ndvd_pow prime_67 prime_19 (by omega) b))
          (ndvd_pow prime_67 prime_29 (by omega) c))
        (ndvd_pow prime_67 prime_31 (by omega) d))
      (ndvd_pow prime_67 prime_59 (by omega) e)
  rw [sig_mul_pow prime_67 h67 f, sig_mul_pow prime_59 h59 e, sig_mul_pow prime_31 h31 d,
      sig_mul_pow prime_29 h29 c, sig_mul_pow prime_19 h19 b, sig_mul_pow prime_3 h3 a, sig_7]

private lemma ndvd_prefix6_of_gt67 {a b c d e f q : ℕ} (hq : q.Prime) (hgt : 67 < q) :
    ¬ q ∣ 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f :=
  ndvd_mul2 hq
    (ndvd_mul2 hq
      (ndvd_mul2 hq
        (ndvd_mul2 hq
          (ndvd_mul2 hq
            (ndvd_mul2 hq (ndvd_7_of_ne7 hq (by omega)) (ndvd_pow hq prime_3 (by omega) a))
            (ndvd_pow hq prime_19 (by omega) b))
          (ndvd_pow hq prime_29 (by omega) c))
        (ndvd_pow hq prime_31 (by omega) d))
      (ndvd_pow hq prime_59 (by omega) e))
    (ndvd_pow hq prime_67 (by omega) f)

private lemma mod4_sub_two_mul_odd {s n : ℕ} (hs : s % 4 = 0) (hn : Odd n) (hlt : 2 * n < s) :
    (s - 2 * n) % 4 = 2 := by
  rcases hn with ⟨k, rfl⟩
  omega

private lemma gap_mod4_eq_2 {Δ : ℕ} (hgap : isGap Δ = true) (h4 : Δ % 4 = 2) :
    Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 42 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with ((((((h | h) | h) | h) | h) | h) | h) | h <;> omega

private lemma goodCov_n_of_box {a b c d e f q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 71 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hn_lt : 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT) :
    ∃ U, 3591 * U = 2763 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∧
      GoodCov (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors U := by
  have ha_eq : 3 ^ a = 27 * 3 ^ (a - 3) := by
    have h : a = 3 + (a - 3) := by omega
    conv_lhs => rw [h, pow_add]; norm_num
  have hb_eq : 19 ^ b = 19 * 19 ^ (b - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  have hM2_eq : 7 * 3 ^ a * 19 ^ b = 3591 * 3 ^ (a - 3) * 19 ^ (b - 1) := by
    rw [ha_eq, hb_eq]; ring
  have h3p : 1 ≤ 3 ^ (a - 3) := Nat.one_le_pow _ _ (by norm_num)
  have h19p : 1 ≤ 19 ^ (b - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h29p : 29 ≤ 29 ^ c := le_pow_of_pos 29 hc
  have h31p : 31 ≤ 31 ^ d := le_pow_of_pos 31 hd
  have h59p : 59 ≤ 59 ^ e := le_pow_of_pos 59 he
  have h67p : 67 ≤ 67 ^ f := le_pow_of_pos 67 hf
  have hq1_pow : q1 ≤ q1 ^ e1 := le_pow_of_pos q1 he1
  have hq2_pow : q2 ≤ q2 ^ e2 := le_pow_of_pos q2 he2
  have hq3_pow : q3 ≤ q3 ^ e3 := le_pow_of_pos q3 he3
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  -- Lift 3^(a-3)
  have hcov1 : GoodCov (3591 * 3 ^ (a - 3)).divisors (2763 * 3 ^ (a - 3)) :=
    goodCov_mul_res_pow (by norm_num) prime_3 (by norm_num : 133 ∣ 3591)
      (by norm_num : ¬ 3 ∣ 133) res3_cover base3591_goodCov (by norm_num) (a - 3)
  -- Lift 19^(b-1)
  have hU1_ge : 2763 ≤ 2763 * 3 ^ (a - 3) := Nat.le_mul_of_pos_right _ (by omega)
  have hcov2 : GoodCov (3591 * 3 ^ (a - 3) * 19 ^ (b - 1)).divisors
      (2763 * 3 ^ (a - 3) * 19 ^ (b - 1)) :=
    goodCov_mul_res_pow (by positivity) prime_19
      (dvd_mul_of_dvd_left (by norm_num : 189 ∣ 3591) _)
      (by norm_num : ¬ 19 ∣ 189) res19_cover hcov1 (by omega) (b - 1)
  rw [← hM2_eq] at hcov2
  set M2 := 7 * 3 ^ a * 19 ^ b
  set U2 := 2763 * 3 ^ (a - 3) * 19 ^ (b - 1)
  have hU2_ge : 2763 ≤ U2 := by
    have : 2763 * 1 ≤ 2763 * 3 ^ (a - 3) * 19 ^ (b - 1) := by nlinarith
    omega
  have hM2_pos : 0 < M2 := by positivity
  -- Lift 29^c
  have hnd29 : ¬ 29 ∣ M2 :=
    ndvd_mul2 prime_29
      (ndvd_mul2 prime_29 (ndvd_7_of_ne7 prime_29 (by omega)) (ndvd_pow prime_29 prime_3 (by omega) a))
      (ndvd_pow prime_29 prime_19 (by omega) b)
  have hcov3 : GoodCov (M2 * 29 ^ c).divisors (U2 * 29 ^ c) :=
    goodCov_mul_prime_pow hM2_pos prime_29 hnd29 hcov2 (by omega) c
  have hU3_ge : 80127 ≤ U2 * 29 ^ c := by
    have := Nat.mul_le_mul hU2_ge h29p; omega
  -- Lift 31^d
  have hnd31 : ¬ 31 ∣ M2 * 29 ^ c :=
    ndvd_mul2 prime_31
      (ndvd_mul2 prime_31
        (ndvd_mul2 prime_31 (ndvd_7_of_ne7 prime_31 (by omega)) (ndvd_pow prime_31 prime_3 (by omega) a))
        (ndvd_pow prime_31 prime_19 (by omega) b))
      (ndvd_pow prime_31 prime_29 (by omega) c)
  have hcov4 : GoodCov (M2 * 29 ^ c * 31 ^ d).divisors (U2 * 29 ^ c * 31 ^ d) :=
    goodCov_mul_prime_pow (by positivity) prime_31 hnd31 hcov3 (by omega) d
  have hU4_ge : 2483937 ≤ U2 * 29 ^ c * 31 ^ d := by
    have := Nat.mul_le_mul hU3_ge h31p; omega
  -- Lift 59^e
  have hnd59 : ¬ 59 ∣ M2 * 29 ^ c * 31 ^ d :=
    ndvd_mul2 prime_59
      (ndvd_mul2 prime_59
        (ndvd_mul2 prime_59
          (ndvd_mul2 prime_59 (ndvd_7_of_ne7 prime_59 (by omega)) (ndvd_pow prime_59 prime_3 (by omega) a))
          (ndvd_pow prime_59 prime_19 (by omega) b))
        (ndvd_pow prime_59 prime_29 (by omega) c))
      (ndvd_pow prime_59 prime_31 (by omega) d)
  have hcov5 : GoodCov (M2 * 29 ^ c * 31 ^ d * 59 ^ e).divisors (U2 * 29 ^ c * 31 ^ d * 59 ^ e) :=
    goodCov_mul_prime_pow (by positivity) prime_59 hnd59 hcov4 (by omega) e
  have hU5_ge : 146552283 ≤ U2 * 29 ^ c * 31 ^ d * 59 ^ e := by
    have := Nat.mul_le_mul hU4_ge h59p; omega
  -- Lift 67^f
  have hnd67 : ¬ 67 ∣ M2 * 29 ^ c * 31 ^ d * 59 ^ e :=
    ndvd_mul2 prime_67
      (ndvd_mul2 prime_67
        (ndvd_mul2 prime_67
          (ndvd_mul2 prime_67
            (ndvd_mul2 prime_67 (ndvd_7_of_ne7 prime_67 (by omega)) (ndvd_pow prime_67 prime_3 (by omega) a))
            (ndvd_pow prime_67 prime_19 (by omega) b))
          (ndvd_pow prime_67 prime_29 (by omega) c))
        (ndvd_pow prime_67 prime_31 (by omega) d))
      (ndvd_pow prime_67 prime_59 (by omega) e)
  have hcov6 : GoodCov (M2 * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f).divisors
      (U2 * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f) :=
    goodCov_mul_prime_pow (by positivity) prime_67 hnd67 hcov5 (by omega) f
  set P := M2 * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f
  set U6 := U2 * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f
  have hU6_ge : 9819002961 ≤ U6 := by
    dsimp only [U6]
    have := Nat.mul_le_mul hU5_ge h67p; omega
  have hP_ge : 12761505477 ≤ P := by
    have h1 : 7 * 27 ≤ 7 * 3 ^ a := Nat.mul_le_mul_left 7 (by rw [ha_eq]; exact Nat.le_mul_of_pos_right 27 (by omega))
    have h2 : 7 * 27 * 19 ≤ M2 := Nat.mul_le_mul h1 (le_pow_of_pos 19 hb)
    have h3 : 7 * 27 * 19 * 29 ≤ M2 * 29 ^ c := Nat.mul_le_mul h2 h29p
    have h4 : 7 * 27 * 19 * 29 * 31 ≤ M2 * 29 ^ c * 31 ^ d := Nat.mul_le_mul h3 h31p
    have h5 : 7 * 27 * 19 * 29 * 31 * 59 ≤ M2 * 29 ^ c * 31 ^ d * 59 ^ e := Nat.mul_le_mul h4 h59p
    have h6 : 7 * 27 * 19 * 29 * 31 * 59 * 67 ≤ P := Nat.mul_le_mul h5 h67p
    omega
  -- Size bound on q1
  have hq1_le : q1 ≤ 4277 := by
    by_contra h
    have h1 : 4278 ≤ q1 ^ e1 := le_trans (by omega) hq1_pow
    have h2 : 4280 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 4282 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hbig : LIMIT ≤ 12761505477 * 4278 * 4280 * 4282 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT := hn_lt
    omega
  -- Lift q1^e1
  have hndq1 : ¬ q1 ∣ P := ndvd_prefix6_of_gt67 hq1p (by omega)
  have hcov7 : GoodCov (P * q1 ^ e1).divisors (U6 * q1 ^ e1) :=
    goodCov_mul_prime_pow (by positivity) hq1p hndq1 hcov6 (by omega) e1
  have hU7_ge : 697149210231 ≤ U6 * q1 ^ e1 := by
    have := Nat.mul_le_mul hU6_ge (le_trans hq1_lo hq1_pow); omega
  -- Size bound on q2
  have hq2_le : q2 ≤ 33220 := by
    by_contra h
    have h1 : 71 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 33221 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 33223 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hbig : LIMIT ≤ 12761505477 * 71 * 33221 * 33223 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT := hn_lt
    omega
  -- Lift q2^e2
  have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix6_of_gt67 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hcov8 : GoodCov (P * q1 ^ e1 * q2 ^ e2).divisors (U6 * q1 ^ e1 * q2 ^ e2) :=
    goodCov_mul_prime_pow (by positivity) hq2p hndq2 hcov7 (by omega) e2
  have hU8_ge : 50891892346863 ≤ U6 * q1 ^ e1 * q2 ^ e2 := by
    have := Nat.mul_le_mul hU7_ge (le_trans (by omega : 73 ≤ q2) hq2_pow); omega
  -- Size bound on q3
  have hq3_le : q3 ≤ 15118784 := by
    by_contra h
    have h1 : 71 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 73 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 15118785 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hbig : LIMIT ≤ 12761505477 * 71 * 73 * 15118785 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT := hn_lt
    omega
  -- Lift q3^e3
  have hndq3 : ¬ q3 ∣ P * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix6_of_gt67 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hcov9 : GoodCov (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors (U6 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    goodCov_mul_prime_pow (by positivity) hq3p hndq3 hcov8 (by omega) e3
  refine ⟨U6 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3, ?_, hcov9⟩
  have hM2U2 : 3591 * U2 = 2763 * M2 := by
    dsimp only [U2, M2]; rw [ha_eq, hb_eq]; ring
  dsimp only [U6, P]
  calc 3591 * (U2 * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
      = (3591 * U2) * (29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by ring
    _ = (2763 * M2) * (29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by rw [hM2U2]
    _ = 2763 * (M2 * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by ring

private lemma delta_in_five_of_box {a b c d e f q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 71 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq1_odd : Odd q1) (hq2_odd : Odd q2) (hq3_odd : Odd q3)
    (hn_lt : 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hw : (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).Weird)
    (hdef : ∀ x ∈ (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors,
      x.Deficient) :
    let n := 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3
    ∃ Δ, (Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 42) ∧ ∑ x ∈ n.divisors, x = 2 * n + Δ := by
  set P := 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f
  set M2 := P * q1 ^ e1 * q2 ^ e2
  set n := M2 * q3 ^ e3
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hM2_pos : 0 < M2 := by positivity
  have hn_pos : 0 < n := by positivity
  have hAb : 2 * n < ∑ x ∈ n.divisors, x := abundant_lt_sigma hw.1
  have hndq3 : ¬ q3 ∣ M2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix6_of_gt67 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hsig_n : ∑ x ∈ n.divisors, x = (∑ x ∈ M2.divisors, x) * sigmaPE q3 e3 :=
    sig_mul_pow hq3p hndq3 e3
  have hM2_lt : M2 < n := by
    have hq3g : 1 < q3 ^ e3 := lt_of_lt_of_le (by omega) (le_pow_of_pos q3 he3)
    exact lt_mul_of_one_lt_right hM2_pos hq3g
  have hM2_def : ∑ x ∈ M2.divisors, x < 2 * M2 := def_of_proper hdef (dvd_mul_right M2 _) hM2_lt
  have hsig_bound : (∑ x ∈ n.divisors, x) * (q3 - 1) < 2 * n * q3 := by
    rw [hsig_n]
    have h1 := sigmaPE_mul_sub_lt (p := q3) (by omega) e3
    have h2 : (∑ x ∈ M2.divisors, x) * (sigmaPE q3 e3 * (q3 - 1)) < (2 * M2) * (q3 * q3 ^ e3) :=
      Nat.mul_lt_mul'' hM2_def h1
    calc (∑ x ∈ M2.divisors, x) * sigmaPE q3 e3 * (q3 - 1)
        = (∑ x ∈ M2.divisors, x) * (sigmaPE q3 e3 * (q3 - 1)) := by ring
      _ < 2 * M2 * (q3 * q3 ^ e3) := h2
      _ = 2 * n * q3 := by dsimp only [n]; ring
  set Δ := (∑ x ∈ n.divisors, x) - 2 * n
  have hΔ_lt : 37 * Δ < n := by
    have hq3_75 : 75 ≤ q3 := by omega
    have h1 : Δ * (q3 - 1) < 2 * n := by
      have hsub : (∑ x ∈ n.divisors, x) = 2 * n + Δ := by omega
      rw [hsub] at hsig_bound
      have hmul : (2 * n + Δ) * (q3 - 1) + 2 * n = 2 * n * q3 + Δ * (q3 - 1) := by
        zify [show 1 ≤ q3 by omega]; ring
      omega
    have h2 : 74 * Δ ≤ Δ * (q3 - 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Δ (by omega)
    omega
  rcases goodCov_n_of_box ha hb hc hd he hf he1 he2 he3 hq1p hq2p hq3p hq1_lo hq12 hq23 hn_lt with ⟨U, hUeq, hcov⟩
  have hUeq' : 3591 * U = 2763 * n := hUeq
  have hΔ_le_U : Δ ≤ U := by
    have : 3591 * Δ < 3591 * U := by omega
    omega
  have hgap : isGap Δ = true := by
    by_contra hfalse
    have hf' : isGap Δ = false := by cases h : isGap Δ <;> simp_all
    rcases hcov Δ hΔ_le_U hf' with ⟨S, hSsub, hSsum⟩
    have hSprop : S ⊆ n.properDivisors := by
      intro x hx
      have hxdiv := hSsub hx
      have hxle : x ≤ Δ := by
        calc x ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hx
          _ = Δ := hSsum
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hxdiv, by omega⟩
    exact hw.2 (pseudoperfect_of_complement hn_pos hAb hSprop hSsum)
  have hsig_full : ∑ x ∈ n.divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
      ndvd_mul2 hq2p (ndvd_prefix6_of_gt67 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
    rw [hsig_n, sig_mul_pow hq2p hndq2 e2, sig_mul_pow hq1p (ndvd_prefix6_of_gt67 hq1p (by omega)) e1,
      sig_prefix6]
  have h4_sig : (∑ x ∈ n.divisors, x) % 4 = 0 := by
    have h4 : 4 ∣ ∑ x ∈ n.divisors, x := by
      rw [hsig_full]
      refine ⟨2 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3, by ring⟩
    exact Nat.mod_eq_zero_of_dvd h4
  have hn_odd : Odd n := by
    dsimp only [n, M2, P]
    have o7 : Odd (7 : ℕ) := by decide
    have o3 : Odd (3 ^ a) := Odd.pow (by decide)
    have o19 : Odd (19 ^ b) := Odd.pow (by decide)
    have o29 : Odd (29 ^ c) := Odd.pow (by decide)
    have o31 : Odd (31 ^ d) := Odd.pow (by decide)
    have o59 : Odd (59 ^ e) := Odd.pow (by decide)
    have o67 : Odd (67 ^ f) := Odd.pow (by decide)
    exact ((((((((o7.mul o3).mul o19).mul o29).mul o31).mul o59).mul o67).mul (Odd.pow hq1_odd)).mul
      (Odd.pow hq2_odd)).mul (Odd.pow hq3_odd)
  have h4_Δ : Δ % 4 = 2 := mod4_sub_two_mul_odd h4_sig hn_odd hAb
  refine ⟨Δ, gap_mod4_eq_2 hgap h4_Δ, ?_⟩
  omega

/- ### 4. Generic sound nested multi-delta refutation of `σ(n) = 2 * n + Δ` -/

private def badQ (q : ℕ) : Bool :=
  q % 3 == 0 || q % 5 == 0 || q % 7 == 0 || q % 11 == 0 || q % 13 == 0 ||
  q % 17 == 0 || q % 19 == 0 || q % 23 == 0 || q % 29 == 0 || q % 31 == 0

private lemma badQ_false_of_prime {q : ℕ} (hq : q.Prime) (hgt : 31 < q) : badQ q = false := by
  have nd : ∀ p, 1 < p → p ≤ 31 → q % p ≠ 0 := by
    intro p hp1 hp2 h0
    rcases hq.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  simp only [badQ, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨nd 3 (by omega) (by omega), nd 5 (by omega) (by omega)⟩,
    nd 7 (by omega) (by omega)⟩, nd 11 (by omega) (by omega)⟩,
    nd 13 (by omega) (by omega)⟩, nd 17 (by omega) (by omega)⟩,
    nd 19 (by omega) (by omega)⟩, nd 23 (by omega) (by omega)⟩,
    nd 29 (by omega) (by omega)⟩, nd 31 (by omega) (by omega)⟩


private def badSE (se : ℕ) : Bool :=
  se % 19 == 0 || se % 29 == 0 || se % 31 == 0 || se % 59 == 0 || se % 67 == 0

private lemma badSE_false_of_ndvd {se : ℕ}
    (h19 : ¬ 19 ∣ se) (h29 : ¬ 29 ∣ se) (h31 : ¬ 31 ∣ se) (h59 : ¬ 59 ∣ se) (h67 : ¬ 67 ∣ se) :
    badSE se = false := by
  simp only [badSE, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨⟨fun h => h19 (Nat.dvd_of_mod_eq_zero h), fun h => h29 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h31 (Nat.dvd_of_mod_eq_zero h)⟩, fun h => h59 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h67 (Nat.dvd_of_mod_eq_zero h)⟩

private def badS (S : ℕ) : Bool :=
  S % 27 == 0 || S % 63 == 0

private lemma badS_false_of_ndvd {S : ℕ} (h27 : ¬ 27 ∣ S) (h63 : ¬ 63 ∣ S) : badS S = false := by
  simp only [badS, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨fun h => h27 (Nat.dvd_of_mod_eq_zero h), fun h => h63 (Nat.dvd_of_mod_eq_zero h)⟩

private def checkQ3_delta (Δ q2 M2 S2 : ℕ) : Bool :=
  let D2 := 2 * M2 - S2
  let bad1 :=
    Δ < S2 && (S2 - Δ) % D2 == 0 &&
    (let q3 := (S2 - Δ) / D2
     q2 + 2 ≤ q3 && q3 % 2 == 1 && q3 % 3 != 0 && q3 % 5 != 0 && q3 % 7 != 0 && M2 * q3 < LIMIT)
  let q3b := S2 / D2 + 1
  let bad2 :=
    q2 + 2 ≤ q3b && q3b % 2 == 1 && q3b % 3 != 0 && q3b % 5 != 0 && q3b % 7 != 0 &&
    M2 * q3b * q3b < LIMIT && Δ < S2 && (S2 - Δ) % q3b == 0 &&
    (M2 * q3b * q3b * q3b * q3b < LIMIT ||
      S2 * (1 + q3b + q3b * q3b) == 2 * (M2 * q3b * q3b) + Δ ||
      S2 * (1 + q3b + q3b * q3b + q3b * q3b * q3b) == 2 * (M2 * q3b * q3b * q3b) + Δ)
  !bad1 && !bad2

private lemma checkQ3_delta_sound {Δ q2 M2 S2 q3 e3 : ℕ}
    (hΔ_pos : 0 < Δ) (hq2_lo : 71 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq3p : q3.Prime) (hq3_odd : Odd q3) (he3 : 1 ≤ e3)
    (hS2_gt : Δ < S2) (hM2_def : S2 < 2 * M2)
    (hsize : M2 * q3 ^ e3 < LIMIT)
    (hM2q3_def : 2 ≤ e3 → S2 * (q3 + 1) < 2 * (M2 * q3))
    (heq : S2 * sigmaPE q3 e3 = 2 * (M2 * q3 ^ e3) + Δ)
    (hchk : checkQ3_delta Δ q2 M2 S2 = true) : False := by
  set D2 := 2 * M2 - S2
  have hD2_pos : 0 < D2 := by omega
  have hq3_odd_mod : q3 % 2 = 1 := by rcases hq3_odd with ⟨k, hk⟩; omega
  have hq3_mod3 : q3 % 3 ≠ 0 := by
    intro h0
    rcases hq3p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hq3_mod5 : q3 % 5 ≠ 0 := by
    intro h0
    rcases hq3p.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hq3_mod7 : q3 % 7 ≠ 0 := by
    intro h0
    rcases hq3p.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  simp only [checkQ3_delta, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨hnot1, hnot2⟩
  by_cases he3_1 : e3 = 1
  · subst he3_1
    rw [sigmaPE_one, pow_one] at heq
    have hD2q3 : D2 * q3 = S2 - Δ := by
      have hsum : D2 * q3 + Δ = S2 := by
        have : 2 * M2 = S2 + D2 := by omega
        nlinarith
      omega
    have hmod : (S2 - Δ) % D2 = 0 := by rw [← hD2q3, Nat.mul_mod_right]
    have hdiv : (S2 - Δ) / D2 = q3 := by rw [← hD2q3, Nat.mul_div_right q3 hD2_pos]
    have hsize1 : M2 * q3 < LIMIT := by simpa [pow_one] using hsize
    have hbad1_true :
        (Δ < S2 && (S2 - Δ) % D2 == 0 &&
          (let q3' := (S2 - Δ) / D2
           q2 + 2 ≤ q3' && q3' % 2 == 1 && q3' % 3 != 0 && q3' % 5 != 0 && q3' % 7 != 0 && M2 * q3' < LIMIT)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, hdiv]
      exact ⟨⟨hS2_gt, hmod⟩, ⟨⟨⟨⟨⟨hq23, hq3_odd_mod⟩, hq3_mod3⟩, hq3_mod5⟩, hq3_mod7⟩, hsize1⟩⟩
    exact Bool.false_ne_true (hnot1.symm.trans hbad1_true)
  · have he3_ge2 : 2 ≤ e3 := by omega
    have hdef2 : S2 * (q3 + 1) < 2 * (M2 * q3) := hM2q3_def he3_ge2
    have hlo : S2 < D2 * q3 := by
      have : 2 * M2 = S2 + D2 := by omega
      nlinarith
    have hhi : D2 * q3 < S2 + D2 := by
      have h1 := sigmaPE_mul_sub_lt (p := q3) (by omega) e3
      have h2 : 2 * (M2 * q3 ^ e3) * (q3 - 1) < S2 * (q3 * q3 ^ e3) := by
        calc 2 * (M2 * q3 ^ e3) * (q3 - 1)
            < (2 * (M2 * q3 ^ e3) + Δ) * (q3 - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = S2 * sigmaPE q3 e3 * (q3 - 1) := by rw [heq]
          _ = S2 * (sigmaPE q3 e3 * (q3 - 1)) := by ring
          _ < S2 * (q3 * q3 ^ e3) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have h3 : 2 * M2 * (q3 - 1) < S2 * q3 := by
        apply Nat.lt_of_mul_lt_mul_right (a := q3 ^ e3)
        calc 2 * M2 * (q3 - 1) * q3 ^ e3 = 2 * (M2 * q3 ^ e3) * (q3 - 1) := by ring
          _ < S2 * (q3 * q3 ^ e3) := h2
          _ = S2 * q3 * q3 ^ e3 := by ring
      have : 2 * M2 = S2 + D2 := by omega
      zify [show 1 ≤ q3 by omega] at h3
      nlinarith
    have hq3_eq : q3 = S2 / D2 + 1 := by
      have hdm := Nat.div_add_mod S2 D2
      have hmlt := Nat.mod_lt S2 hD2_pos
      have h1 : D2 * (S2 / D2) < D2 * q3 := by omega
      have h2 : S2 / D2 < q3 := Nat.lt_of_mul_lt_mul_left h1
      have h3 : D2 * q3 < D2 * (S2 / D2 + 2) := by rw [Nat.mul_add]; omega
      have h4 : q3 < S2 / D2 + 2 := Nat.lt_of_mul_lt_mul_left h3
      omega
    have hsz2 : M2 * q3 * q3 < LIMIT := by
      have hsq : q3 * q3 ≤ q3 ^ e3 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) he3_ge2
      have : M2 * (q3 * q3) ≤ M2 * q3 ^ e3 := Nat.mul_le_mul_left M2 hsq
      nlinarith
    have hq3_dvd : (S2 - Δ) % q3 = 0 := by
      have he3_sub : e3 = (e3 - 1) + 1 := by omega
      rw [he3_sub, sigmaPE_succ_eq, pow_succ'] at heq
      have hmul : S2 - Δ = q3 * (2 * M2 * q3 ^ (e3 - 1) - S2 * sigmaPE q3 (e3 - 1)) := by
        zify [show Δ ≤ S2 by omega]
        have h1 : (S2 : ℤ) * (1 + (q3 : ℤ) * (sigmaPE q3 (e3 - 1) : ℤ)) =
            2 * ((M2 : ℤ) * ((q3 : ℤ) * (q3 ^ (e3 - 1) : ℤ))) + (Δ : ℤ) := by exact_mod_cast heq
        have h2 : (S2 : ℤ) - (Δ : ℤ) =
            (q3 : ℤ) * (2 * (M2 : ℤ) * (q3 ^ (e3 - 1) : ℤ) - (S2 : ℤ) * (sigmaPE q3 (e3 - 1) : ℤ)) := by
          linarith
        have hge : S2 * sigmaPE q3 (e3 - 1) ≤ 2 * M2 * q3 ^ (e3 - 1) := by
          have : (0 : ℤ) ≤ (q3 : ℤ) * (2 * (M2 : ℤ) * (q3 ^ (e3 - 1) : ℤ) - (S2 : ℤ) * (sigmaPE q3 (e3 - 1) : ℤ)) := by
            linarith
          have hq3z : (0 : ℤ) < (q3 : ℤ) := by omega
          have hnn := nonneg_of_mul_nonneg_right this hq3z
          exact_mod_cast (show (S2 : ℤ) * (sigmaPE q3 (e3 - 1) : ℤ) ≤ 2 * (M2 : ℤ) * (q3 ^ (e3 - 1) : ℤ) by linarith)
        zify [hge]
        exact h2
      rw [hmul, Nat.mul_mod_right]
    have htail_e3 :
        (M2 * q3 * q3 * q3 * q3 < LIMIT ∨
          S2 * (1 + q3 + q3 * q3) = 2 * (M2 * q3 * q3) + Δ) ∨
        S2 * (1 + q3 + q3 * q3 + q3 * q3 * q3) = 2 * (M2 * q3 * q3 * q3) + Δ := by
      by_cases he3_2 : e3 = 2
      · left; right
        subst he3_2
        have hsq : q3 ^ 2 = q3 * q3 := sq q3
        have hsig2 : sigmaPE q3 2 = 1 + q3 + q3 * q3 := by simp [sigmaPE, sq]
        rw [hsq, hsig2] at heq
        calc S2 * (1 + q3 + q3 * q3) = 2 * (M2 * (q3 * q3)) + Δ := heq
          _ = 2 * (M2 * q3 * q3) + Δ := by ring
      · by_cases he3_3 : e3 = 3
        · right
          subst he3_3
          have hcb : q3 ^ 3 = q3 * q3 * q3 := by ring
          have hsig3 : sigmaPE q3 3 = 1 + q3 + q3 * q3 + q3 * q3 * q3 := by
            simp [sigmaPE]; ring
          rw [hcb, hsig3] at heq
          calc S2 * (1 + q3 + q3 * q3 + q3 * q3 * q3) = 2 * (M2 * (q3 * q3 * q3)) + Δ := heq
            _ = 2 * (M2 * q3 * q3 * q3) + Δ := by ring
        · left; left
          have he3_ge4 : 4 ≤ e3 := by omega
          have hq4 : q3 * q3 * q3 * q3 ≤ q3 ^ e3 := by
            have : q3 * q3 * q3 * q3 = q3 ^ 4 := by ring
            rw [this]; exact Nat.pow_le_pow_right (by omega) he3_ge4
          have hmul : M2 * (q3 * q3 * q3 * q3) ≤ M2 * q3 ^ e3 := Nat.mul_le_mul_left M2 hq4
          have hassoc : M2 * (q3 * q3 * q3 * q3) = M2 * q3 * q3 * q3 * q3 := by ring
          rw [hassoc] at hmul
          exact lt_of_le_of_lt hmul hsize
    have hbad2_true :
        (let q3b := S2 / D2 + 1
         q2 + 2 ≤ q3b && q3b % 2 == 1 && q3b % 3 != 0 && q3b % 5 != 0 && q3b % 7 != 0 &&
         M2 * q3b * q3b < LIMIT && Δ < S2 && (S2 - Δ) % q3b == 0 &&
         (M2 * q3b * q3b * q3b * q3b < LIMIT ||
           S2 * (1 + q3b + q3b * q3b) == 2 * (M2 * q3b * q3b) + Δ ||
           S2 * (1 + q3b + q3b * q3b + q3b * q3b * q3b) == 2 * (M2 * q3b * q3b * q3b) + Δ)) = true := by
      simp only [← hq3_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨hq23, hq3_odd_mod⟩, hq3_mod3⟩, hq3_mod5⟩, hq3_mod7⟩, hsz2⟩, hS2_gt⟩, hq3_dvd⟩, htail_e3⟩
    exact Bool.false_ne_true (hnot2.symm.trans hbad2_true)

private def checkQ3_all (q2 M2 S2 : ℕ) : Bool :=
  if S2 % 9 == 0 then checkQ3_delta 18 q2 M2 S2
  else if S2 % 3 == 0 then
    if S2 % 7 == 0 then checkQ3_delta 42 q2 M2 S2
    else checkQ3_delta 6 q2 M2 S2 && checkQ3_delta 18 q2 M2 S2 && checkQ3_delta 42 q2 M2 S2
  else if S2 % 7 == 0 then
    checkQ3_delta 14 q2 M2 S2 && checkQ3_delta 42 q2 M2 S2
  else
    checkQ3_delta 2 q2 M2 S2 && checkQ3_delta 6 q2 M2 S2 && checkQ3_delta 14 q2 M2 S2 &&
    checkQ3_delta 18 q2 M2 S2 && checkQ3_delta 42 q2 M2 S2

private lemma checkQ3_all_sound {Δ q2 M2 S2 q3 e3 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 42)
    (h9 : 9 ∣ S2 → Δ = 18)
    (h3 : 3 ∣ S2 → Δ = 6 ∨ Δ = 18 ∨ Δ = 42)
    (h7 : 7 ∣ S2 → Δ = 14 ∨ Δ = 42)
    (hq2_lo : 71 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq3p : q3.Prime) (hq3_odd : Odd q3) (he3 : 1 ≤ e3)
    (hS2_gt : 42 < S2) (hM2_def : S2 < 2 * M2)
    (hsize : M2 * q3 ^ e3 < LIMIT)
    (hM2q3_def : 2 ≤ e3 → S2 * (q3 + 1) < 2 * (M2 * q3))
    (heq : S2 * sigmaPE q3 e3 = 2 * (M2 * q3 ^ e3) + Δ)
    (hchk : checkQ3_all q2 M2 S2 = true) : False := by
  have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega
  have hΔ_lt : Δ < S2 := by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega
  have hgo : checkQ3_delta Δ q2 M2 S2 = true → False :=
    checkQ3_delta_sound hΔ_pos hq2_lo hq23 hq3p hq3_odd he3 hΔ_lt hM2_def hsize hM2q3_def heq
  simp only [checkQ3_all] at hchk
  by_cases h9m : S2 % 9 == 0
  · rw [if_pos h9m] at hchk
    have hd : Δ = 18 := h9 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h9m))
    subst hd; exact hgo hchk
  · rw [if_neg h9m] at hchk
    by_cases h3m : S2 % 3 == 0
    · rw [if_pos h3m] at hchk
      have hd3 := h3 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3m))
      by_cases h7m : S2 % 7 == 0
      · rw [if_pos h7m] at hchk
        have hd7 := h7 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7m))
        have hd : Δ = 42 := by rcases hd3 with rfl | rfl | rfl <;> rcases hd7 with h | h <;> omega
        subst hd; exact hgo hchk
      · rw [if_neg h7m] at hchk
        simp only [Bool.and_eq_true] at hchk
        rcases hd3 with rfl | rfl | rfl
        · exact hgo hchk.1.1
        · exact hgo hchk.1.2
        · exact hgo hchk.2
    · rw [if_neg h3m] at hchk
      by_cases h7m : S2 % 7 == 0
      · rw [if_pos h7m] at hchk
        simp only [Bool.and_eq_true] at hchk
        rcases h7 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7m)) with rfl | rfl
        · exact hgo hchk.1
        · exact hgo hchk.2
      · rw [if_neg h7m] at hchk
        simp only [Bool.and_eq_true] at hchk
        rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl
        · exact hgo hchk.1.1.1.1
        · exact hgo hchk.1.1.1.2
        · exact hgo hchk.1.1.2
        · exact hgo hchk.1.2
        · exact hgo hchk.2

private def checkExpMod (p rp : ℕ) (cont : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, S, pe, se => decide (LIMIT ≤ P * pe * rp) || decide (2 * (P * pe) ≤ S * se)
  | fuel + 1, P, S, pe, se =>
      if LIMIT ≤ P * pe * rp then true
      else if 2 * (P * pe) ≤ S * se then true
      else
        (badSE se || badS (S * se) || cont (P * pe) (S * se)) &&
        checkExpMod p rp cont fuel P S (pe * p) (se + pe * p)

private lemma checkExpMod_sound {p rp : ℕ} {cont : ℕ → ℕ → Bool} {Bad : ℕ → ℕ → Prop}
    (hp : 2 ≤ p)
    (hcont : ∀ P' S', cont P' S' = true → Bad P' S')
    {fuel P S k : ℕ}
    (hchk : checkExpMod p rp cont fuel P S (p ^ k) (sigmaPE p k) = true) :
    ∀ e, k ≤ e → P * p ^ e * rp < LIMIT → S * sigmaPE p e < 2 * (P * p ^ e) →
      badSE (sigmaPE p e) = false → badS (S * sigmaPE p e) = false →
      Bad (P * p ^ e) (S * sigmaPE p e) := by
  induction fuel generalizing k with
  | zero =>
    intro e hke hsz hdef _ _
    simp only [checkExpMod, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have hpow : p ^ k ≤ p ^ e := Nat.pow_le_pow_right (by omega) hke
      have : P * p ^ k * rp ≤ P * p ^ e * rp :=
        Nat.mul_le_mul_right rp (Nat.mul_le_mul_left P hpow)
      omega
    · have hmono := sigmaPE_ratio_mono (p := p) (by omega) hke
      have h1 : 2 * (P * p ^ e) * p ^ k ≤ S * sigmaPE p e * p ^ k := by
        calc 2 * (P * p ^ e) * p ^ k
            = 2 * (P * p ^ k) * p ^ e := by ring
          _ ≤ (S * sigmaPE p k) * p ^ e := Nat.mul_le_mul_right _ hab
          _ = S * (sigmaPE p k * p ^ e) := by ring
          _ ≤ S * (sigmaPE p e * p ^ k) := Nat.mul_le_mul_left S hmono
          _ = S * sigmaPE p e * p ^ k := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 (pow_pos (by omega : 0 < p) k)
      omega
  | succ fuel ih =>
    intro e hke hsz hdef hnd hSnd
    simp only [checkExpMod] at hchk
    by_cases hlim : LIMIT ≤ P * p ^ k * rp
    · have hpow : p ^ k ≤ p ^ e := Nat.pow_le_pow_right (by omega) hke
      have : P * p ^ k * rp ≤ P * p ^ e * rp :=
        Nat.mul_le_mul_right rp (Nat.mul_le_mul_left P hpow)
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : 2 * (P * p ^ k) ≤ S * sigmaPE p k
      · have hmono := sigmaPE_ratio_mono (p := p) (by omega) hke
        have h1 : 2 * (P * p ^ e) * p ^ k ≤ S * sigmaPE p e * p ^ k := by
          calc 2 * (P * p ^ e) * p ^ k
              = 2 * (P * p ^ k) * p ^ e := by ring
            _ ≤ (S * sigmaPE p k) * p ^ e := Nat.mul_le_mul_right _ hab
            _ = S * (sigmaPE p k * p ^ e) := by ring
            _ ≤ S * (sigmaPE p e * p ^ k) := Nat.mul_le_mul_left S hmono
            _ = S * sigmaPE p e * p ^ k := by ring
        have h2 := Nat.le_of_mul_le_mul_right h1 (pow_pos (by omega : 0 < p) k)
        omega
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hhere, hnext⟩
        rcases eq_or_lt_of_le hke with rfl | hlt
        · simp only [Bool.or_eq_true] at hhere
          rcases hhere with (hbad | hbadS) | hc
          · exact absurd (hnd.symm.trans hbad) Bool.false_ne_true
          · exact absurd (hSnd.symm.trans hbadS) Bool.false_ne_true
          · exact hcont _ _ hc
        · have hpe : p ^ k * p = p ^ (k + 1) := by rw [pow_succ]
          rw [hpe] at hnext
          have hnext' : checkExpMod p rp cont fuel P S (p ^ (k + 1)) (sigmaPE p (k + 1)) = true := by
            simpa [sigmaPE] using hnext
          exact ih hnext' e (by omega) hsz hdef hnd hSnd

private lemma q2_abund_ineq {M1 S1 q2 e2 q3 e3 : ℕ}
    (hS_lt : S1 < 2 * M1) (hq2 : 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hab : 2 * (M1 * q2 ^ e2 * q3 ^ e3) < S1 * sigmaPE q2 e2 * sigmaPE q3 e3) :
    (2 * M1 - S1) * q2 * q2 < 2 * S1 * q2 + 2 * M1 := by
  have h1 := sigmaPE_mul_sub_lt (p := q2) hq2 e2
  have h2 := sigmaPE_mul_sub_lt (p := q3) (by omega) e3
  have h3 : 2 * M1 * (q2 - 1) * (q3 - 1) < S1 * q2 * q3 := by
    apply Nat.lt_of_mul_lt_mul_right (a := q2 ^ e2 * q3 ^ e3)
    have hprod : sigmaPE q2 e2 * (q2 - 1) * (sigmaPE q3 e3 * (q3 - 1)) <
        (q2 * q2 ^ e2) * (q3 * q3 ^ e3) := Nat.mul_lt_mul'' h1 h2
    have hmul : 2 * (M1 * q2 ^ e2 * q3 ^ e3) * ((q2 - 1) * (q3 - 1)) <
        S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * ((q2 - 1) * (q3 - 1)) :=
      Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega) (by omega))
    have hSpos : 0 < S1 := by
      by_contra h0; have : S1 = 0 := by omega
      subst this; simp at hab
    have hmul2 : S1 * (sigmaPE q2 e2 * (q2 - 1) * (sigmaPE q3 e3 * (q3 - 1))) <
        S1 * ((q2 * q2 ^ e2) * (q3 * q3 ^ e3)) := Nat.mul_lt_mul_of_pos_left hprod hSpos
    calc 2 * M1 * (q2 - 1) * (q3 - 1) * (q2 ^ e2 * q3 ^ e3)
        = 2 * (M1 * q2 ^ e2 * q3 ^ e3) * ((q2 - 1) * (q3 - 1)) := by ring
      _ < S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * ((q2 - 1) * (q3 - 1)) := hmul
      _ = S1 * (sigmaPE q2 e2 * (q2 - 1) * (sigmaPE q3 e3 * (q3 - 1))) := by ring
      _ < S1 * ((q2 * q2 ^ e2) * (q3 * q3 ^ e3)) := hmul2
      _ = S1 * q2 * q3 * (q2 ^ e2 * q3 ^ e3) := by ring
  have hq3_ratio : q3 * (q2 + 1) ≤ (q3 - 1) * (q2 + 2) := by
    zify [show 1 ≤ q3 by omega]; nlinarith
  have h4 : 2 * M1 * (q2 - 1) * (q2 + 1) * (q3 - 1) < S1 * q2 * (q2 + 2) * (q3 - 1) := by
    calc 2 * M1 * (q2 - 1) * (q2 + 1) * (q3 - 1)
        = (2 * M1 * (q2 - 1) * (q3 - 1)) * (q2 + 1) := by ring
      _ < (S1 * q2 * q3) * (q2 + 1) := Nat.mul_lt_mul_of_pos_right h3 (by omega)
      _ = S1 * q2 * (q3 * (q2 + 1)) := by ring
      _ ≤ S1 * q2 * ((q3 - 1) * (q2 + 2)) := Nat.mul_le_mul_left _ hq3_ratio
      _ = S1 * q2 * (q2 + 2) * (q3 - 1) := by ring
  have h5 : 2 * M1 * (q2 - 1) * (q2 + 1) < S1 * q2 * (q2 + 2) :=
    Nat.lt_of_mul_lt_mul_right h4
  set D1 := 2 * M1 - S1
  have h2M1 : 2 * M1 = S1 + D1 := by omega
  zify [show 1 ≤ q2 by omega] at h5
  have h6 : (2 * (M1 : ℤ)) * ((q2 : ℤ) - 1) * ((q2 : ℤ) + 1) < (S1 : ℤ) * (q2 : ℤ) * ((q2 : ℤ) + 2) := h5
  have h2M1z : (2 * (M1 : ℤ)) = (S1 : ℤ) + (D1 : ℤ) := by exact_mod_cast h2M1
  have h7 : (D1 : ℤ) * (q2 : ℤ) * (q2 : ℤ) < 2 * (S1 : ℤ) * (q2 : ℤ) + 2 * (M1 : ℤ) := by
    have hlhs : ((S1 : ℤ) + (D1 : ℤ)) * ((q2 : ℤ) - 1) * ((q2 : ℤ) + 1) =
        (S1 : ℤ) * (q2 : ℤ) * (q2 : ℤ) + (D1 : ℤ) * (q2 : ℤ) * (q2 : ℤ) - ((S1 : ℤ) + (D1 : ℤ)) := by ring
    have hrhs : (S1 : ℤ) * (q2 : ℤ) * ((q2 : ℤ) + 2) =
        (S1 : ℤ) * (q2 : ℤ) * (q2 : ℤ) + 2 * (S1 : ℤ) * (q2 : ℤ) := by ring
    rw [h2M1z, hlhs, hrhs] at h6
    linarith
  exact_mod_cast h7

private lemma q2_stop_mono {M1 S1 q0 q : ℕ}
    (hlo : S1 < (2 * M1 - S1) * q0) (hle : q0 ≤ q)
    (hstop : 2 * S1 * q0 + 2 * M1 ≤ (2 * M1 - S1) * q0 * q0) :
    2 * S1 * q + 2 * M1 ≤ (2 * M1 - S1) * q * q := by
  set D1 := 2 * M1 - S1
  have hdz : (S1 : ℤ) < (D1 : ℤ) * (q0 : ℤ) := by exact_mod_cast hlo
  have hlez : (q0 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hle
  have hsz : 2 * (S1 : ℤ) * (q0 : ℤ) + 2 * (M1 : ℤ) ≤ (D1 : ℤ) * (q0 : ℤ) * (q0 : ℤ) := by
    exact_mod_cast hstop
  have hdiff : (0 : ℤ) ≤ ((q : ℤ) - (q0 : ℤ)) *
      ((D1 : ℤ) * ((q : ℤ) + (q0 : ℤ)) - 2 * (S1 : ℤ)) := by
    have h1 : (0 : ℤ) ≤ (q : ℤ) - (q0 : ℤ) := by linarith
    have h2 : (0 : ℤ) ≤ (D1 : ℤ) * ((q : ℤ) + (q0 : ℤ)) - 2 * (S1 : ℤ) := by
      have : (D1 : ℤ) * (q0 : ℤ) ≤ (D1 : ℤ) * (q : ℤ) :=
        mul_le_mul_of_nonneg_left hlez (by omega)
      linarith
    exact mul_nonneg h1 h2
  have hres : 2 * (S1 : ℤ) * (q : ℤ) + 2 * (M1 : ℤ) ≤ (D1 : ℤ) * (q : ℤ) * (q : ℤ) := by nlinarith
  exact_mod_cast hres



private def checkQ2Inner (M1 S1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, q2 =>
      (badQ q2 ||
        decide (LIMIT ≤ M1 * q2 * (q2 + 2)) ||
        checkExpMod q2 (q2 + 2) (checkQ3_all q2) 4 M1 S1 q2 (1 + q2)) &&
      checkQ2Inner M1 S1 k (q2 + 2)

private lemma checkQ2Inner_sound {M1 S1 k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkQ2Inner M1 S1 k qStart = true) :
    ∀ q2, qStart ≤ q2 → q2 < qStart + 2 * k → q2 % 2 = 1 →
      (badQ q2 ||
        decide (LIMIT ≤ M1 * q2 * (q2 + 2)) ||
        checkExpMod q2 (q2 + 2) (checkQ3_all q2) 4 M1 S1 q2 (1 + q2)) = true := by
  induction k generalizing qStart with
  | zero => intro q2 h1 h2; omega
  | succ k ih =>
    intro q2 hlo hhi hodd
    simp only [checkQ2Inner, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hchk.1
    · exact ih (by omega) hchk.2 q2 (by omega) (by omega) hodd

private def checkQ2Blocks (M1 S1 : ℕ) : ℕ → ℕ → Bool
  | 0, q2 =>
      let D1 := 2 * M1 - S1
      decide (LIMIT ≤ M1 * q2 * (q2 + 2)) || decide (2 * S1 * q2 + 2 * M1 ≤ D1 * q2 * q2)
  | b + 1, q2 =>
      let D1 := 2 * M1 - S1
      if LIMIT ≤ M1 * q2 * (q2 + 2) then true
      else if 2 * S1 * q2 + 2 * M1 ≤ D1 * q2 * q2 then true
      else checkQ2Inner M1 S1 32 q2 && checkQ2Blocks M1 S1 b (q2 + 64)

private lemma checkQ2Blocks_sound {Δ M1 S1 b qStart : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 42)
    (hS_gt : 42 < S1) (hS_lt : S1 < 2 * M1)
    (hqS_odd : qStart % 2 = 1) (hqS_lo : S1 < (2 * M1 - S1) * qStart)
    (hchk : checkQ2Blocks M1 S1 b qStart = true) :
    ∀ q2 e2 q3 e3, qStart ≤ q2 → 71 ≤ q2 → q2 + 2 ≤ q3 →
      q2.Prime → q3.Prime → Odd q2 → Odd q3 → 1 ≤ e2 → 1 ≤ e3 →
      M1 * q2 ^ e2 * q3 ^ e3 < LIMIT →
      S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2) →
      (2 ≤ e3 → S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3)) →
      badSE (sigmaPE q2 e2) = false → badS (S1 * sigmaPE q2 e2) = false →
      (9 ∣ S1 * sigmaPE q2 e2 → Δ = 18) →
      (3 ∣ S1 * sigmaPE q2 e2 → Δ = 6 ∨ Δ = 18 ∨ Δ = 42) →
      (7 ∣ S1 * sigmaPE q2 e2 → Δ = 14 ∨ Δ = 42) →
      S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2 * q3 ^ e3) + Δ →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q2 e2 q3 e3 hle _ hq23 _ _ _ _ he2 he3 hsz _ _ _ _ _ _ _ heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [checkQ2Blocks, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have h1 : qStart ≤ q2 ^ e2 := le_trans hle (le_pow_of_pos q2 he2)
      have h2 : qStart + 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have : M1 * qStart * (qStart + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2
      omega
    · have hab_n : 2 * (M1 * q2 ^ e2 * q3 ^ e3) < S1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by omega
      have hab_q2 : (2 * M1 - S1) * q2 * q2 < 2 * S1 * q2 + 2 * M1 :=
        q2_abund_ineq hS_lt (by omega) hq23 hab_n
      have hmono := q2_stop_mono hqS_lo hle hab
      omega
  | succ b ih =>
    intro q2 e2 q3 e3 hle h71 hq23 hq2p hq3p hq2o hq3o he2 he3 hsz hdef2 hdef3 h2nd hS2nd h9 h3 h7 heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [checkQ2Blocks] at hchk
    by_cases hlim : LIMIT ≤ M1 * qStart * (qStart + 2)
    · have h1 : qStart ≤ q2 ^ e2 := le_trans hle (le_pow_of_pos q2 he2)
      have h2 : qStart + 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have : M1 * qStart * (qStart + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : 2 * S1 * qStart + 2 * M1 ≤ (2 * M1 - S1) * qStart * qStart
      · have hab_n : 2 * (M1 * q2 ^ e2 * q3 ^ e3) < S1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by omega
        have hab_q2 : (2 * M1 - S1) * q2 * q2 < 2 * S1 * q2 + 2 * M1 :=
          q2_abund_ineq hS_lt (by omega) hq23 hab_n
        have hmono := q2_stop_mono hqS_lo hle hab
        omega
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hblk, hnext⟩
        by_cases hin : q2 < qStart + 64
        · have hq2_odd_mod : q2 % 2 = 1 := by rcases hq2o with ⟨k, hk⟩; omega
          have hstep := checkQ2Inner_sound hqS_odd hblk q2 hle (by omega) hq2_odd_mod
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
          have hbq : badQ q2 = false := badQ_false_of_prime hq2p (by omega)
          have hsz_q2 : M1 * q2 * (q2 + 2) < LIMIT := by
            have h1 : q2 ≤ q2 ^ e2 := le_pow_of_pos q2 he2
            have h2 : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (le_pow_of_pos q3 he3)
            have : M1 * q2 * (q2 + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2
            omega
          have hce : checkExpMod q2 (q2 + 2) (checkQ3_all q2) 4 M1 S1 (q2 ^ 1) (sigmaPE q2 1) = true := by
            rcases hstep with (h | h) | h
            · exact absurd (hbq.symm.trans h) Bool.false_ne_true
            · omega
            · simpa [pow_one, sigmaPE_one, Nat.add_comm] using h
          have hsz_e2 : M1 * q2 ^ e2 * (q2 + 2) < LIMIT := by
            have h2 : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (le_pow_of_pos q3 he3)
            have : M1 * q2 ^ e2 * (q2 + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
              Nat.mul_le_mul_left _ h2
            omega
          have hBad : ∀ M2 S2, checkQ3_all q2 M2 S2 = true →
              (M2 = M1 * q2 ^ e2 ∧ S2 = S1 * sigmaPE q2 e2 → False) := by
            intro M2 S2 hcq ⟨hM, hS⟩
            subst hM; subst hS
            have hS2_gt42 : 42 < S1 * sigmaPE q2 e2 := by
              have := sigmaPE_pos q2 e2; nlinarith
            exact checkQ3_all_sound hΔ_mem h9 h3 h7 h71 hq23 hq3p hq3o he3 hS2_gt42 hdef2 hsz hdef3 heq hcq
          exact checkExpMod_sound (p := q2) (rp := q2 + 2) (by omega) hBad hce e2 he2
            hsz_e2 hdef2 h2nd hS2nd ⟨rfl, rfl⟩
        · have hlo2 : S1 < (2 * M1 - S1) * (qStart + 64) := by
            have := Nat.mul_le_mul_left (2 * M1 - S1) (by omega : qStart ≤ qStart + 64)
            omega
          exact ih (by omega) hlo2 hnext q2 e2 q3 e3 (by omega) h71 hq23 hq2p hq3p hq2o hq3o
            he2 he3 hsz hdef2 hdef3 h2nd hS2nd h9 h3 h7 heq

private def checkTailQ2 (q1 M1 S1 : ℕ) : Bool :=
  if LIMIT ≤ M1 * (q1 + 2) * (q1 + 4) then true
  else if 2 * M1 ≤ S1 then true
  else
    let D1 := 2 * M1 - S1
    let q0 := max (q1 + 2) (S1 / D1 + 1)
    let qStart := if q0 % 2 == 0 then q0 + 1 else q0
    checkQ2Blocks M1 S1 70 qStart

private lemma checkTailQ2_sound {Δ q1 M1 S1 q2 e2 q3 e3 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 42)
    (hS_gt : 42 < S1) (hS_lt : S1 < 2 * M1)
    (hq1_lo : 71 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq2p : q2.Prime) (hq3p : q3.Prime) (hq2o : Odd q2) (hq3o : Odd q3)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hsz : M1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hdef_q2 : S1 * (q2 + 1) < 2 * (M1 * q2))
    (hdef2 : S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2))
    (hdef3 : 2 ≤ e3 → S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3))
    (h2nd : badSE (sigmaPE q2 e2) = false) (hS2nd : badS (S1 * sigmaPE q2 e2) = false)
    (h9 : 9 ∣ S1 * sigmaPE q2 e2 → Δ = 18)
    (h3 : 3 ∣ S1 * sigmaPE q2 e2 → Δ = 6 ∨ Δ = 18 ∨ Δ = 42)
    (h7 : 7 ∣ S1 * sigmaPE q2 e2 → Δ = 14 ∨ Δ = 42)
    (heq : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2 * q3 ^ e3) + Δ)
    (hchk : checkTailQ2 q1 M1 S1 = true) : False := by
  simp only [checkTailQ2] at hchk
  by_cases hlim : LIMIT ≤ M1 * (q1 + 2) * (q1 + 4)
  · have h1 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
    have h2 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have : M1 * (q1 + 2) * (q1 + 4) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2
    omega
  · rw [if_neg hlim, if_neg (by omega : ¬ 2 * M1 ≤ S1)] at hchk
    set D1 := 2 * M1 - S1
    have hD1_pos : 0 < D1 := by omega
    set q0 := max (q1 + 2) (S1 / D1 + 1)
    set qStart := if q0 % 2 == 0 then q0 + 1 else q0
    have hq2_gt_SD : S1 / D1 + 1 ≤ q2 := by
      have hSq2 : S1 < D1 * q2 := by
        have : 2 * M1 = S1 + D1 := by omega
        nlinarith
      have hdm := Nat.div_add_mod S1 D1
      have h1 : D1 * (S1 / D1) < D1 * q2 := by omega
      have h2 : S1 / D1 < q2 := Nat.lt_of_mul_lt_mul_left h1
      omega
    have hq0_le : q0 ≤ q2 := max_le hq12 hq2_gt_SD
    have hq2_odd_mod : q2 % 2 = 1 := by rcases hq2o with ⟨k, hk⟩; omega
    have hqStart_le : qStart ≤ q2 := by
      dsimp only [qStart]; split_ifs with h
      · simp only [beq_iff_eq] at h; omega
      · omega
    have hqStart_odd : qStart % 2 = 1 := by
      dsimp only [qStart]; split_ifs with h
      · simp only [beq_iff_eq] at h; omega
      · simp only [beq_iff_eq] at h; omega
    have hqStart_lo : S1 < D1 * qStart := by
      have h1 : S1 / D1 + 1 ≤ qStart := by
        have : S1 / D1 + 1 ≤ q0 := le_max_right _ _
        dsimp only [qStart]; split_ifs <;> omega
      have hdm := Nat.div_add_mod S1 D1
      have hmlt := Nat.mod_lt S1 hD1_pos
      have h2 := Nat.mul_le_mul_left D1 h1
      rw [Nat.mul_add, mul_one] at h2
      omega
    exact checkQ2Blocks_sound hΔ_mem hS_gt hS_lt hqStart_odd hqStart_lo hchk
      q2 e2 q3 e3 hqStart_le (by omega) hq23 hq2p hq3p hq2o hq3o he2 he3 hsz
      hdef2 hdef3 h2nd hS2nd h9 h3 h7 heq

private lemma q1_stop_3_contra {P S qCap q1 e1 q2 e2 q3 e3 : ℕ}
    (hS_pos : 0 < S) (hqCap_lo : 2 ≤ qCap)
    (hq1_ge : qCap ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hcap : S * qCap * (qCap + 2) * (qCap + 4) ≤ 2 * P * (qCap - 1) * (qCap + 1) * (qCap + 3))
    (hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) : False := by
  have hb1 := sigmaPE_bound_step (p := qCap) (q := q1) (e := e1) hqCap_lo hq1_ge
  have hb2 := sigmaPE_bound_step (p := qCap + 2) (q := q2) (e := e2) (by omega) (by omega)
  have hb3 := sigmaPE_bound_step (p := qCap + 4) (q := q3) (e := e3) (by omega) (by omega)
  have hsub2 : qCap + 2 - 1 = qCap + 1 := by omega
  have hsub3 : qCap + 4 - 1 = qCap + 3 := by omega
  rw [hsub2] at hb2
  rw [hsub3] at hb3
  have hprod12 := Nat.mul_lt_mul'' hb1 hb2
  have hprod123 := Nat.mul_lt_mul'' hprod12 hb3
  have hmul : S * ((sigmaPE q1 e1 * (qCap - 1)) * (sigmaPE q2 e2 * (qCap + 1)) * (sigmaPE q3 e3 * (qCap + 3))) <
      S * ((qCap * q1 ^ e1) * ((qCap + 2) * q2 ^ e2) * ((qCap + 4) * q3 ^ e3)) :=
    Nat.mul_lt_mul_of_pos_left hprod123 hS_pos
  have hpos_den : 0 < (qCap - 1) * (qCap + 1) * (qCap + 3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hlt_rhs : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * ((qCap - 1) * (qCap + 1) * (qCap + 3)) <
      (S * qCap * (qCap + 2) * (qCap + 4)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by
    calc 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * ((qCap - 1) * (qCap + 1) * (qCap + 3))
        < (S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) * ((qCap - 1) * (qCap + 1) * (qCap + 3)) :=
          Nat.mul_lt_mul_of_pos_right hAb hpos_den
      _ = S * ((sigmaPE q1 e1 * (qCap - 1)) * (sigmaPE q2 e2 * (qCap + 1)) * (sigmaPE q3 e3 * (qCap + 3))) := by ring
      _ < S * ((qCap * q1 ^ e1) * ((qCap + 2) * q2 ^ e2) * ((qCap + 4) * q3 ^ e3)) := hmul
      _ = (S * qCap * (qCap + 2) * (qCap + 4)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by ring
  have hle_rhs : (S * qCap * (qCap + 2) * (qCap + 4)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ≤
      2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * ((qCap - 1) * (qCap + 1) * (qCap + 3)) := by
    have := Nat.mul_le_mul_right (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) hcap
    calc (S * qCap * (qCap + 2) * (qCap + 4)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
        ≤ (2 * P * (qCap - 1) * (qCap + 1) * (qCap + 3)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := this
      _ = 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * ((qCap - 1) * (qCap + 1) * (qCap + 3)) := by ring
  omega


private def checkQ1Inner (P S : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, q1 =>
      (badQ q1 ||
        decide (LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4)) ||
        checkExpMod q1 ((q1 + 2) * (q1 + 4)) (checkTailQ2 q1) 4 P S q1 (1 + q1)) &&
      checkQ1Inner P S k (q1 + 2)

private lemma checkQ1Inner_sound {P S k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkQ1Inner P S k qStart = true) :
    ∀ q1, qStart ≤ q1 → q1 < qStart + 2 * k → q1 % 2 = 1 →
      (badQ q1 ||
        decide (LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4)) ||
        checkExpMod q1 ((q1 + 2) * (q1 + 4)) (checkTailQ2 q1) 4 P S q1 (1 + q1)) = true := by
  induction k generalizing qStart with
  | zero => intro q1 h1 h2; omega
  | succ k ih =>
    intro q1 hlo hhi hodd
    simp only [checkQ1Inner, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hchk.1
    · exact ih (by omega) hchk.2 q1 (by omega) (by omega) hodd

private def checkQ1Blocks (P S : ℕ) : ℕ → ℕ → Bool
  | 0, q1 =>
      decide (LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4)) ||
      decide (S * q1 * (q1 + 2) * (q1 + 4) ≤ 2 * P * (q1 - 1) * (q1 + 1) * (q1 + 3))
  | b + 1, q1 =>
      if LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4) then true
      else if S * q1 * (q1 + 2) * (q1 + 4) ≤ 2 * P * (q1 - 1) * (q1 + 1) * (q1 + 3) then true
      else checkQ1Inner P S 8 q1 && checkQ1Blocks P S b (q1 + 16)

private lemma checkQ1Blocks_sound {Δ P S b qStart : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 42)
    (hS_gt : 42 < S) (hqS_odd : qStart % 2 = 1) (hqS_ge : 2 ≤ qStart)
    (hchk : checkQ1Blocks P S b qStart = true) :
    ∀ q1 e1 q2 e2 q3 e3, qStart ≤ q1 → 71 ≤ q1 → q1 + 2 ≤ q2 → q2 + 2 ≤ q3 →
      q1.Prime → q2.Prime → q3.Prime → Odd q1 → Odd q2 → Odd q3 →
      1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 →
      P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT →
      S * sigmaPE q1 e1 < 2 * (P * q1 ^ e1) →
      S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 < 2 * (P * q1 ^ e1 * q2 ^ e2) →
      (2 ≤ e3 → S * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3)) →
      badSE (sigmaPE q1 e1) = false → badSE (sigmaPE q2 e2) = false →
      badS (S * sigmaPE q1 e1) = false → badS (S * sigmaPE q1 e1 * sigmaPE q2 e2) = false →
      (9 ∣ S * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 18) →
      (3 ∣ S * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 6 ∨ Δ = 18 ∨ Δ = 42) →
      (7 ∣ S * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 14 ∨ Δ = 42) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
        2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + Δ →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q1 e1 q2 e2 q3 e3 hle _ hq12 hq23 _ _ _ _ _ _ he1 he2 he3 hsz _ _ _ _ _ _ _ _ _ _ _ heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [checkQ1Blocks, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have h1 : qStart ≤ q1 ^ e1 := le_trans hle (le_pow_of_pos q1 he1)
      have h2 : qStart + 2 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      have h3 : qStart + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have hp1 := Nat.mul_le_mul_left P h1
      have hp2 := Nat.mul_le_mul hp1 h2
      have hp3 := Nat.mul_le_mul hp2 h3
      omega
    · have hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
          S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by omega
      exact q1_stop_3_contra (by omega) hqS_ge hle hq12 hq23 hab hAb
  | succ b ih =>
    intro q1 e1 q2 e2 q3 e3 hle h71 hq12 hq23 hq1p hq2p hq3p hq1o hq2o hq3o
      he1 he2 he3 hsz hdef1 hdef_q2 hdef2 hdef3 h1nd h2nd hS1nd hS2nd h9 h3 h7 heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [checkQ1Blocks] at hchk
    by_cases hlim : LIMIT ≤ P * qStart * (qStart + 2) * (qStart + 4)
    · have h1 : qStart ≤ q1 ^ e1 := le_trans hle (le_pow_of_pos q1 he1)
      have h2 : qStart + 2 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      have h3 : qStart + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have hp1 := Nat.mul_le_mul_left P h1
      have hp2 := Nat.mul_le_mul hp1 h2
      have hp3 := Nat.mul_le_mul hp2 h3
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : S * qStart * (qStart + 2) * (qStart + 4) ≤
          2 * P * (qStart - 1) * (qStart + 1) * (qStart + 3)
      · have hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
            S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by omega
        exact q1_stop_3_contra (by omega) hqS_ge hle hq12 hq23 hab hAb
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hblk, hnext⟩
        by_cases hin : q1 < qStart + 16
        · have hq1_odd_mod : q1 % 2 = 1 := by rcases hq1o with ⟨k, hk⟩; omega
          have hstep := checkQ1Inner_sound hqS_odd hblk q1 hle (by omega) hq1_odd_mod
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
          have hbq : badQ q1 = false := badQ_false_of_prime hq1p (by omega)
          have hsz_q1 : P * q1 * (q1 + 2) * (q1 + 4) < LIMIT := by
            have h1 : q1 ≤ q1 ^ e1 := le_pow_of_pos q1 he1
            have h2 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
            have h3 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
            have hp1 := Nat.mul_le_mul_left P h1
            have hp2 := Nat.mul_le_mul hp1 h2
            have hp3 := Nat.mul_le_mul hp2 h3
            omega
          have hce : checkExpMod q1 ((q1 + 2) * (q1 + 4)) (checkTailQ2 q1) 4 P S (q1 ^ 1) (sigmaPE q1 1) = true := by
            rcases hstep with (h | h) | h
            · exact absurd (hbq.symm.trans h) Bool.false_ne_true
            · omega
            · simpa [pow_one, sigmaPE_one, Nat.add_comm] using h
          have hsz_e1 : P * q1 ^ e1 * ((q1 + 2) * (q1 + 4)) < LIMIT := by
            have h2 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
            have h3 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
            have h23 : (q1 + 2) * (q1 + 4) ≤ q2 ^ e2 * q3 ^ e3 := Nat.mul_le_mul h2 h3
            have hmul := Nat.mul_le_mul_left (P * q1 ^ e1) h23
            have hassoc : P * q1 ^ e1 * (q2 ^ e2 * q3 ^ e3) = P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
            exact lt_of_le_of_lt (hassoc ▸ hmul) hsz
          have hBad : ∀ M1 S1, checkTailQ2 q1 M1 S1 = true →
              (M1 = P * q1 ^ e1 ∧ S1 = S * sigmaPE q1 e1 → False) := by
            intro M1 S1 hct ⟨hM, hS⟩
            subst hM; subst hS
            have hS1_gt : 42 < S * sigmaPE q1 e1 := by
              have := sigmaPE_pos q1 e1; nlinarith
            exact checkTailQ2_sound hΔ_mem hS1_gt hdef1 h71 hq12 hq23 hq2p hq3p hq2o hq3o he2 he3
              hsz hdef_q2 hdef2 hdef3 h2nd hS2nd h9 h3 h7 heq hct
          exact checkExpMod_sound (p := q1) (rp := (q1 + 2) * (q1 + 4)) (by omega) hBad hce e1 he1
            hsz_e1 hdef1 h1nd hS1nd ⟨rfl, rfl⟩
        · exact ih (by omega) (by omega) hnext q1 e1 q2 e2 q3 e3 (by omega) h71 hq12 hq23
            hq1p hq2p hq3p hq1o hq2o hq3o he1 he2 he3 hsz hdef1 hdef_q2 hdef2 hdef3
            h1nd h2nd hS1nd hS2nd h9 h3 h7 heq

/- ### 5. Four balanced `decide +kernel` shards and assembly -/

private abbrev TAIL_MIN : ℕ := 388725
private abbrev RP_F : ℕ := 388725
private abbrev RP_E : ℕ := 67 * RP_F
private abbrev RP_D : ℕ := 59 * RP_E
private abbrev RP_C : ℕ := 31 * RP_D
private abbrev RP_B : ℕ := 29 * RP_C
private abbrev RP_A : ℕ := 19 * RP_B

private def chkF (P S : ℕ) : Bool :=
  checkExpMod 67 RP_F (fun P1 S1 => checkQ1Blocks P1 S1 40 71) 4 P S 67 68

private def chkE (P S : ℕ) : Bool :=
  checkExpMod 59 RP_E chkF 4 P S 59 60

private def chkD (P S : ℕ) : Bool :=
  checkExpMod 31 RP_D chkE 5 P S 31 32

private def chkC (P S : ℕ) : Bool :=
  checkExpMod 29 RP_C chkD 5 P S 29 30

private def chkB (P S : ℕ) : Bool :=
  checkExpMod 19 RP_B chkC 6 P S 19 20

private lemma cert_a3 :
    chkB (7 * 3 ^ 3) (8 * sigmaPE 3 3) = true := by decide +kernel
private lemma cert_a4 :
    chkB (7 * 3 ^ 4) (8 * sigmaPE 3 4) = true := by decide +kernel
private lemma cert_a5 :
    chkB (7 * 3 ^ 5) (8 * sigmaPE 3 5) = true := by decide +kernel
private lemma cert_a6p :
    checkExpMod 3 RP_A chkB 14 7 8 (3 ^ 6) (sigmaPE 3 6) = true := by decide +kernel

private lemma sigma6_gt42 {a b c d e f : ℕ} (ha : 3 ≤ a) :
    42 < 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f := by
  have ha3 : 40 ≤ sigmaPE 3 a := by
    have := sigmaPE_ratio_mono (p := 3) (by norm_num) ha
    have h1 : 27 ≤ 3 ^ a := by
      have : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      norm_num at this; exact this
    have hsig3 : sigmaPE 3 3 = 40 := by decide
    have hpow3 : 3 ^ 3 = 27 := by norm_num
    rw [hsig3, hpow3] at this; nlinarith
  have hb1 := sigmaPE_pos 19 b
  have hc1 := sigmaPE_pos 29 c
  have hd1 := sigmaPE_pos 31 d
  have he1 := sigmaPE_pos 59 e
  have hf1 := sigmaPE_pos 67 f
  have h1 : 0 < sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f := by positivity
  calc 42 < 8 * 40 := by norm_num
    _ ≤ 8 * sigmaPE 3 a := Nat.mul_le_mul_left 8 ha3
    _ ≤ (8 * sigmaPE 3 a) * (sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f) :=
      Nat.le_mul_of_pos_right _ h1
    _ = 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f := by ring

private lemma dispatch_certs {Δ a b c d e f q1 e1 q2 e2 q3 e3 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 42)
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 71 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3)
    (hn_lt : 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hsz_a : 7 * 3 ^ a * RP_A < LIMIT)
    (hsz_b : 7 * 3 ^ a * 19 ^ b * RP_B < LIMIT)
    (hsz_c : 7 * 3 ^ a * 19 ^ b * 29 ^ c * RP_C < LIMIT)
    (hsz_d : 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * RP_D < LIMIT)
    (hsz_e : 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * RP_E < LIMIT)
    (hsz_f : 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * RP_F < LIMIT)
    (hdef_a : 8 * sigmaPE 3 a < 2 * (7 * 3 ^ a))
    (hdef_b : 8 * sigmaPE 3 a * sigmaPE 19 b < 2 * (7 * 3 ^ a * 19 ^ b))
    (hdef_c : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c < 2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c))
    (hdef_d : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d))
    (hdef_e : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e))
    (hdef_f : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f))
    (hdef_M1 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1 <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1))
    (hdef_M1q2 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
        sigmaPE q1 e1 * (q2 + 1) <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2))
    (hdef_M2 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
        sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2))
    (hdef_M2q3 : 2 ≤ e3 →
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
        sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3))
    (hnd_a : badSE (sigmaPE 3 a) = false)
    (hnd_b : badSE (sigmaPE 19 b) = false)
    (hnd_c : badSE (sigmaPE 29 c) = false)
    (hnd_d : badSE (sigmaPE 31 d) = false)
    (hnd_e : badSE (sigmaPE 59 e) = false)
    (hnd_f : badSE (sigmaPE 67 f) = false)
    (hnd_1 : badSE (sigmaPE q1 e1) = false)
    (hnd_2 : badSE (sigmaPE q2 e2) = false)
    (hSa : badS (8 * sigmaPE 3 a) = false)
    (hSb : badS (8 * sigmaPE 3 a * sigmaPE 19 b) = false)
    (hSc : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c) = false)
    (hSd : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d) = false)
    (hSe : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e) = false)
    (hSf : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f) = false)
    (hS1 : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1) = false)
    (hS2 : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1 * sigmaPE q2 e2) = false)
    (h9 : 9 ∣ 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 18)
    (h3 : 3 ∣ 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 6 ∨ Δ = 18 ∨ Δ = 42)
    (h7 : 7 ∣ 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 14 ∨ Δ = 42)
    (hdelta : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + Δ) :
    False := by
  have hBad_f : ∀ Pf Sf, checkQ1Blocks Pf Sf 40 71 = true →
      (Pf = 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f ∧
       Sf = 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f → False) := by
    intro Pf Sf hq ⟨hP, hS⟩
    subst hP; subst hS
    exact checkQ1Blocks_sound hΔ_mem (sigma6_gt42 ha) (by norm_num) (by norm_num) hq
      q1 e1 q2 e2 q3 e3 hq1_lo hq1_lo hq12 hq23 hq1p hq2p hq3p hq1o hq2o hq3o
      he1 he2 he3 hn_lt hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hnd_1 hnd_2 hS1 hS2 h9 h3 h7 hdelta
  have hBad_e : ∀ Pe Se, chkF Pe Se = true →
      (Pe = 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e ∧
       Se = 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e → False) := by
    intro Pe Se hcf ⟨hP, hS⟩
    have hcf' : checkExpMod 67 RP_F (fun P1 S1 => checkQ1Blocks P1 S1 40 71) 4 Pe Se (67 ^ 1) (sigmaPE 67 1) = true := by
      simpa [chkF, pow_one, sigmaPE_one] using hcf
    subst hP; subst hS
    exact checkExpMod_sound (p := 67) (rp := RP_F) (by norm_num) hBad_f hcf' f hf hsz_f hdef_f hnd_f hSf ⟨rfl, rfl⟩
  have hBad_d : ∀ Pd Sd, chkE Pd Sd = true →
      (Pd = 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d ∧
       Sd = 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d → False) := by
    intro Pd Sd hce ⟨hP, hS⟩
    have hce' : checkExpMod 59 RP_E chkF 4 Pd Sd (59 ^ 1) (sigmaPE 59 1) = true := by
      simpa [chkE, pow_one, sigmaPE_one] using hce
    subst hP; subst hS
    exact checkExpMod_sound (p := 59) (rp := RP_E) (by norm_num) hBad_e hce' e he hsz_e hdef_e hnd_e hSe ⟨rfl, rfl⟩
  have hBad_c : ∀ Pc Sc, chkD Pc Sc = true →
      (Pc = 7 * 3 ^ a * 19 ^ b * 29 ^ c ∧
       Sc = 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c → False) := by
    intro Pc Sc hcd ⟨hP, hS⟩
    have hcd' : checkExpMod 31 RP_D chkE 5 Pc Sc (31 ^ 1) (sigmaPE 31 1) = true := by
      simpa [chkD, pow_one, sigmaPE_one] using hcd
    subst hP; subst hS
    exact checkExpMod_sound (p := 31) (rp := RP_D) (by norm_num) hBad_d hcd' d hd hsz_d hdef_d hnd_d hSd ⟨rfl, rfl⟩
  have hBad_b : ∀ Pb Sb, chkC Pb Sb = true →
      (Pb = 7 * 3 ^ a * 19 ^ b ∧
       Sb = 8 * sigmaPE 3 a * sigmaPE 19 b → False) := by
    intro Pb Sb hcc ⟨hP, hS⟩
    have hcc' : checkExpMod 29 RP_C chkD 5 Pb Sb (29 ^ 1) (sigmaPE 29 1) = true := by
      simpa [chkC, pow_one, sigmaPE_one] using hcc
    subst hP; subst hS
    exact checkExpMod_sound (p := 29) (rp := RP_C) (by norm_num) hBad_c hcc' c hc hsz_c hdef_c hnd_c hSc ⟨rfl, rfl⟩
  have hBad_a : ∀ Pa Sa, chkB Pa Sa = true →
      (Pa = 7 * 3 ^ a ∧ Sa = 8 * sigmaPE 3 a → False) := by
    intro Pa Sa hcb ⟨hP, hS⟩
    have hcb' : checkExpMod 19 RP_B chkC 6 Pa Sa (19 ^ 1) (sigmaPE 19 1) = true := by
      simpa [chkB, pow_one, sigmaPE_one] using hcb
    subst hP; subst hS
    exact checkExpMod_sound (p := 19) (rp := RP_B) (by norm_num) hBad_b hcb' b hb hsz_b hdef_b hnd_b hSb ⟨rfl, rfl⟩
  by_cases ha3 : a = 3
  · subst ha3; exact hBad_a _ _ cert_a3 ⟨rfl, rfl⟩
  · by_cases ha4 : a = 4
    · subst ha4; exact hBad_a _ _ cert_a4 ⟨rfl, rfl⟩
    · by_cases ha5 : a = 5
      · subst ha5; exact hBad_a _ _ cert_a5 ⟨rfl, rfl⟩
      · exact checkExpMod_sound (p := 3) (rp := RP_A) (by norm_num) hBad_a cert_a6p a (by omega) hsz_a hdef_a hnd_a hSa ⟨rfl, rfl⟩

private lemma mul_rp_lt {M p e r L : ℕ} (he : 1 ≤ e) (h : M * p ^ e * r < L) :
    M * (p * r) < L :=
  lt_of_le_of_lt
    (calc M * (p * r) ≤ M * (p ^ e * r) :=
            Nat.mul_le_mul_left M (Nat.mul_le_mul_right r (le_pow_of_pos p he))
      _ = M * p ^ e * r := (mul_assoc M (p ^ e) r).symm)
    h

private lemma close_box {a b c d e f q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 71 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3)
    (hn_lt : 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hw : (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).Weird)
    (hdef : ∀ x ∈ (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors,
      x.Deficient) : False := by
  rcases delta_in_five_of_box ha hb hc hd he hf he1 he2 he3 hq1p hq2p hq3p hq1_lo hq12 hq23
    hq1o hq2o hq3o hn_lt hw hdef with ⟨Δ, hΔ_mem, hdelta⟩
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hnd3 : ¬ 3 ∣ 7 := ndvd_7_of_ne7 prime_3 (by omega)
  have hnd19 : ¬ 19 ∣ 7 * 3 ^ a :=
    ndvd_mul2 prime_19 (ndvd_7_of_ne7 prime_19 (by omega)) (ndvd_pow prime_19 prime_3 (by omega) a)
  have hnd29 : ¬ 29 ∣ 7 * 3 ^ a * 19 ^ b :=
    ndvd_mul2 prime_29
      (ndvd_mul2 prime_29 (ndvd_7_of_ne7 prime_29 (by omega)) (ndvd_pow prime_29 prime_3 (by omega) a))
      (ndvd_pow prime_29 prime_19 (by omega) b)
  have hnd31 : ¬ 31 ∣ 7 * 3 ^ a * 19 ^ b * 29 ^ c :=
    ndvd_mul2 prime_31
      (ndvd_mul2 prime_31
        (ndvd_mul2 prime_31 (ndvd_7_of_ne7 prime_31 (by omega)) (ndvd_pow prime_31 prime_3 (by omega) a))
        (ndvd_pow prime_31 prime_19 (by omega) b))
      (ndvd_pow prime_31 prime_29 (by omega) c)
  have hnd59 : ¬ 59 ∣ 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d :=
    ndvd_mul2 prime_59
      (ndvd_mul2 prime_59
        (ndvd_mul2 prime_59
          (ndvd_mul2 prime_59 (ndvd_7_of_ne7 prime_59 (by omega)) (ndvd_pow prime_59 prime_3 (by omega) a))
          (ndvd_pow prime_59 prime_19 (by omega) b))
        (ndvd_pow prime_59 prime_29 (by omega) c))
      (ndvd_pow prime_59 prime_31 (by omega) d)
  have hndq1 : ¬ q1 ∣ 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f :=
    ndvd_prefix6_of_gt67 hq1p (by omega)
  have hndq2 : ¬ q2 ∣ 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix6_of_gt67 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hndq3 : ¬ q3 ∣ 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix6_of_gt67 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hsig_a : ∑ x ∈ (7 * 3 ^ a).divisors, x = 8 * sigmaPE 3 a := by
    rw [sig_mul_pow prime_3 hnd3 a, sig_7]
  have hsig_b : ∑ x ∈ (7 * 3 ^ a * 19 ^ b).divisors, x = 8 * sigmaPE 3 a * sigmaPE 19 b := by
    rw [sig_mul_pow prime_19 hnd19 b, hsig_a]
  have hsig_c : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 29 ^ c).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c := by
    rw [sig_mul_pow prime_29 hnd29 c, hsig_b]
  have hsig_d : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d := by
    rw [sig_mul_pow prime_31 hnd31 d, hsig_c]
  have hsig_e : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e := by
    rw [sig_mul_pow prime_59 hnd59 e, hsig_d]
  have hsig_f : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f := sig_prefix6
  have hsig_M1 : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1 := by
    rw [sig_mul_pow hq1p hndq1 e1, hsig_f]
  have hsig_M2 : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
        sigmaPE q1 e1 * sigmaPE q2 e2 := by
    rw [sig_mul_pow hq2p hndq2 e2, hsig_M1]
  have hsig_n : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    rw [sig_mul_pow hq3p hndq3 e3, hsig_M2]
  rw [hsig_n] at hdelta
  set SIG := 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
    sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3
  set N := 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3
  have ha_eq : 3 ^ a = 27 * 3 ^ (a - 3) := by
    have h : a = 3 + (a - 3) := by omega
    conv_lhs => rw [h, pow_add]; norm_num
  have hb_eq : 19 ^ b = 19 * 19 ^ (b - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  have hc_eq : 29 ^ c = 29 * 29 ^ (c - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hc, pow_succ']
  have hd_eq : 31 ^ d = 31 * 31 ^ (d - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have he_eq : 59 ^ e = 59 * 59 ^ (e - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  have hf_eq : 67 ^ f = 67 * 67 ^ (f - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hf, pow_succ']
  have h27_N : 27 ∣ N :=
    ⟨7 * 3 ^ (a - 3) * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; rw [ha_eq]; ring⟩
  have h7_N : 7 ∣ N :=
    ⟨3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; ring⟩
  have h63_N : 63 ∣ N :=
    ⟨3 * 3 ^ (a - 3) * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; rw [ha_eq]; ring⟩
  have h9_N : 9 ∣ N := dvd_trans (by norm_num : 9 ∣ 27) h27_N
  have h3_N : 3 ∣ N := dvd_trans (by norm_num : 3 ∣ 27) h27_N
  have hnd_div : ∀ m, m ∣ N → ¬ m ∣ Δ → ¬ m ∣ SIG := by
    intro m hmN hmΔ hmS
    exact hmΔ ((Nat.dvd_add_right (dvd_mul_of_dvd_right hmN 2)).mp (hdelta ▸ hmS))
  have hnd_19 : ¬ 19 ∣ SIG := hnd_div 19
    ⟨7 * 3 ^ a * 19 ^ (b - 1) * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; rw [hb_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega)
  have hnd_29 : ¬ 29 ∣ SIG := hnd_div 29
    ⟨7 * 3 ^ a * 19 ^ b * 29 ^ (c - 1) * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; rw [hc_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega)
  have hnd_31 : ¬ 31 ∣ SIG := hnd_div 31
    ⟨7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ (d - 1) * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; rw [hd_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega)
  have hnd_59 : ¬ 59 ∣ SIG := hnd_div 59
    ⟨7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ (e - 1) * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; rw [he_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega)
  have hnd_67 : ¬ 67 ∣ SIG := hnd_div 67
    ⟨7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ (f - 1) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; rw [hf_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega)
  have hnd_27 : ¬ 27 ∣ SIG := hnd_div 27 h27_N (by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega)
  have hnd_63 : ¬ 63 ∣ SIG := hnd_div 63 h63_N (by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega)
  have hbad_factor : ∀ x, x ∣ SIG → badSE x = false := fun x hx =>
    badSE_false_of_ndvd (fun h => hnd_19 (dvd_trans h hx)) (fun h => hnd_29 (dvd_trans h hx))
      (fun h => hnd_31 (dvd_trans h hx)) (fun h => hnd_59 (dvd_trans h hx)) (fun h => hnd_67 (dvd_trans h hx))
  have hbadS_factor : ∀ x, x ∣ SIG → badS x = false := fun x hx =>
    badS_false_of_ndvd (fun h => hnd_27 (dvd_trans h hx)) (fun h => hnd_63 (dvd_trans h hx))
  have hnd_a : badSE (sigmaPE 3 a) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _) _) _)
  have hnd_b : badSE (sigmaPE 19 b) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _) _)
  have hnd_c : badSE (sigmaPE 29 c) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _)
  have hnd_d : badSE (sigmaPE 31 d) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _)
  have hnd_e : badSE (sigmaPE 59 e) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
  have hnd_f : badSE (sigmaPE 67 f) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have hnd_1 : badSE (sigmaPE q1 e1) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hnd_2 : badSE (sigmaPE q2 e2) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hSa : badS (8 * sigmaPE 3 a) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _) _) _)
  have hSb : badS (8 * sigmaPE 3 a * sigmaPE 19 b) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _) _)
  have hSc : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _)
  have hSd : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _)
  have hSe : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have hSf : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have hS1 : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hS2 : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1 * sigmaPE q2 e2) = false := hbadS_factor _ (dvd_mul_right _ _)
  have h9_S2 : 9 ∣ 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 18 := by
    intro h9s
    have h9S : 9 ∣ SIG := dvd_mul_of_dvd_left h9s _
    have h9Δ : 9 ∣ Δ := (Nat.dvd_add_right (dvd_mul_of_dvd_right h9_N 2)).mp (hdelta ▸ h9S)
    rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega
  have h3_S2 : 3 ∣ 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 6 ∨ Δ = 18 ∨ Δ = 42 := by
    intro h3s
    have h3S : 3 ∣ SIG := dvd_mul_of_dvd_left h3s _
    have h3Δ : 3 ∣ Δ := (Nat.dvd_add_right (dvd_mul_of_dvd_right h3_N 2)).mp (hdelta ▸ h3S)
    rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega
  have h7_S2 : 7 ∣ 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 14 ∨ Δ = 42 := by
    intro h7s
    have h7S : 7 ∣ SIG := dvd_mul_of_dvd_left h7s _
    have h7Δ : 7 ∣ Δ := (Nat.dvd_add_right (dvd_mul_of_dvd_right h7_N 2)).mp (hdelta ▸ h7S)
    rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl <;> omega
  -- Proper-divisor deficiencies at every prefix level
  have h19g : 2 ≤ 19 ^ b := le_trans (by norm_num) (le_pow_of_pos 19 hb)
  have h29g : 2 ≤ 29 ^ c := le_trans (by norm_num) (le_pow_of_pos 29 hc)
  have h31g : 2 ≤ 31 ^ d := le_trans (by norm_num) (le_pow_of_pos 31 hd)
  have h59g : 2 ≤ 59 ^ e := le_trans (by norm_num) (le_pow_of_pos 59 he)
  have h67g : 2 ≤ 67 ^ f := le_trans (by norm_num) (le_pow_of_pos 67 hf)
  have hq3g : 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
  have hdef_a : 8 * sigmaPE 3 a < 2 * (7 * 3 ^ a) := by
    rw [← hsig_a]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h19g (by positivity : 0 < 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_b : 8 * sigmaPE 3 a * sigmaPE 19 b < 2 * (7 * 3 ^ a * 19 ^ b) := by
    rw [← hsig_b]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h29g (by positivity : 0 < 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_c : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c < 2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c) := by
    rw [← hsig_c]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h31g (by positivity : 0 < 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_d : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d) := by
    rw [← hsig_d]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h59g (by positivity : 0 < 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_e : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e) := by
    rw [← hsig_e]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h67g (by positivity : 0 < q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_f : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f) := by
    rw [← hsig_f]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq3g (by positivity : 0 < q1 ^ e1 * q2 ^ e2)) (by ring)
  have hdef_M1 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1 <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1) := by
    rw [← hsig_M1]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq3g (by positivity : 0 < q2 ^ e2)) (by ring)
  have hdef_M1q2 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
        sigmaPE q1 e1 * (q2 + 1) <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2) := by
    have hsig_M1q2 : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2).divisors, x =
        8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f * sigmaPE q1 e1 * (q2 + 1) := by
      have := sig_mul_pow hq2p hndq2 1
      rw [hsig_M1, show q2 ^ 1 = q2 from pow_one q2, sigmaPE_one] at this; exact this
    rw [← hsig_M1q2]
    have hp2 : q2 ^ e2 = q2 * q2 ^ (e2 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he2, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq3g (by positivity : 0 < q2 ^ (e2 - 1)))
      (by dsimp only [N]; rw [hp2]; ring)
  have hdef_M2 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
        sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2) := by
    rw [← hsig_M2]
    exact def_of_mul_factor hdef (by positivity) (by omega : 1 < q3 ^ e3) rfl
  have hdef_M2q3 : 2 ≤ e3 →
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
        sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) <
      2 * (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3) := by
    intro he3_ge2
    have hsig_M2q3 : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * q1 ^ e1 * q2 ^ e2 * q3).divisors, x =
        8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 59 e * sigmaPE 67 f *
          sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) := by
      have := sig_mul_pow hq3p hndq3 1
      rw [hsig_M2, show q3 ^ 1 = q3 from pow_one q3, sigmaPE_one] at this; exact this
    rw [← hsig_M2q3]
    have hp3 : q3 ^ e3 = q3 * q3 ^ (e3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he3, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (lt_of_lt_of_le (by omega) (le_pow_of_pos q3 (show 1 ≤ e3 - 1 by omega)))
      (by dsimp only [N]; rw [hp3]; ring)
  -- Size lower bounds for nested checkExpMod calls
  have htail_ge : TAIL_MIN ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
    have h1 : 71 ≤ q1 ^ e1 := le_trans hq1_lo (le_pow_of_pos q1 he1)
    have h2 : 73 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
    have h3 : 75 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have hp1 := Nat.mul_le_mul h1 h2
    have hp2 := Nat.mul_le_mul hp1 h3
    dsimp only [TAIL_MIN]; omega
  have hsz_f : 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * RP_F < LIMIT := by
    have hmul := Nat.mul_le_mul_left (7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f) htail_ge
    have hassoc : 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * 67 ^ f * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        N := by dsimp only [N]; ring
    exact lt_of_le_of_lt (hassoc ▸ hmul) hn_lt
  have hsz_e : 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 59 ^ e * RP_E < LIMIT := mul_rp_lt hf hsz_f
  have hsz_d : 7 * 3 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * RP_D < LIMIT := mul_rp_lt he hsz_e
  have hsz_c : 7 * 3 ^ a * 19 ^ b * 29 ^ c * RP_C < LIMIT := mul_rp_lt hd hsz_d
  have hsz_b : 7 * 3 ^ a * 19 ^ b * RP_B < LIMIT := mul_rp_lt hc hsz_c
  have hsz_a : 7 * 3 ^ a * RP_A < LIMIT := mul_rp_lt hb hsz_b
  exact dispatch_certs hΔ_mem ha hb hc hd he hf he1 he2 he3 hq1p hq2p hq3p hq1_lo hq12 hq23 hq1o hq2o hq3o
    hn_lt hsz_a hsz_b hsz_c hsz_d hsz_e hsz_f hdef_a hdef_b hdef_c hdef_d hdef_e hdef_f
    hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hnd_a hnd_b hnd_c hnd_d hnd_e hnd_f hnd_1 hnd_2
    hSa hSb hSc hSd hSe hSf hS1 hS2 h9_S2 h3_S2 h7_S2 hdelta

private lemma h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys, hylen⟩ _
  dsimp only
  intro hn_lt hw hdef
  rcases xs with _ | ⟨x3, _ | ⟨x7, _ | ⟨x19, _ | ⟨x29, _ | ⟨x31, _ | ⟨x59, _ | ⟨x67, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hxs; done)
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  rcases hxs with ⟨⟨_, h3eq, ha, _⟩, ⟨_, h7eq, _, h7fix⟩, ⟨_, h19eq, hb, _⟩,
    ⟨_, h29eq, hc, _⟩, ⟨_, h31eq, hd, _⟩, ⟨_, h59eq, he, _⟩, ⟨_, h67eq, hf, _⟩⟩
  rcases ys with _ | ⟨y1, ys1⟩; · simp at hylen
  rcases ys1 with _ | ⟨y2, ys2⟩; · simp at hylen
  rcases ys2 with _ | ⟨y3, ys3⟩; · simp at hylen
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hylen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1p, hq1o, he1, hq12, _, hq2p, hq2o, he2, hq23, _, hq3p, hq3o, he3, _⟩
  have hq1_71 : 71 ≤ y1.1 := by
    have h69 : y1.1 ≠ 69 := by intro h; rw [h] at hq1p; exact absurd hq1p (by norm_num)
    rcases hq1o with ⟨k, hk⟩
    omega
  have h7e : x7.2 = 1 := (h7fix trivial).symm
  have hn_eq :
      (([x3, x7, x19, x29, x31, x59, x67] ++ [y1, y2, y3]).map fun (p, e) => p ^ e).prod =
        7 * 3 ^ x3.2 * 19 ^ x19.2 * 29 ^ x29.2 * 31 ^ x31.2 * 59 ^ x59.2 * 67 ^ x67.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← h3eq, ← h7eq, ← h19eq, ← h29eq,
      ← h31eq, ← h59eq, ← h67eq, h7e]
    ring
  rw [hn_eq] at hn_lt hw hdef
  exact close_box ha hb hc hd he hf he1 he2 he3 hq1p hq2p hq3p hq1_71 hq12 hq23 hq1o hq2o hq3o hn_lt hw hdef

end Erdos470Cutoff69H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 :=
  Erdos470Cutoff69H2.h2_proof
