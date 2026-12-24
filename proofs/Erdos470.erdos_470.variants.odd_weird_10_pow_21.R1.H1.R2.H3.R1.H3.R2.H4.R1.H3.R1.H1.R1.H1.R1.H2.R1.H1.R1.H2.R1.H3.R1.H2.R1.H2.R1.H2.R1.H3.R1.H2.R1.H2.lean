import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- establishes a new 220077 = 3⁴·11·13·19 GoodCov interval-lifting base (6 gaps {2, 5, 6, 7, 8, 18})
-- and 6-delta exact-excess refutation, adapting the audited lifting and nested 3-tail architecture
-- from @bdolan02's accepted cutoff 39 H1, cutoff 49 H2, and cutoff 69 H2 proofs.

/-!
# Closure of `[(3,4,false),(11,1,false),(13,1,false),(19,1,false),(23,1,false)]`, Cutoff 83, 3 Tails (`n < 10^21`)

Proves `H2`: no primitive abundant odd weird number `n < 10^21` has prime factorization
`3^a · 11^b · 13^c · 19^d · 23^e · q₁^e₁ · q₂^e₂ · q₃^e₃` with `a ≥ 4`, `b, c, d, e, e₁, e₂, e₃ ≥ 1`,
and odd primes `83 ≤ q₁ < q₂ < q₃`.

1. **Prime tail bounds & elimination of `(4,1,1,1,1)` and `(5,1,1,1,1)`:**
   - Primality excludes composites `85, 87, 91, 93, 95`, forcing `83 ≤ q₁`, `89 ≤ q₂`, `97 ≤ q₃`
     and `48 · Δ < n` where `Δ = σ(n) - 2n`.
   - Both `(a, b, c, d, e) = (4, 1, 1, 1, 1)` and `(5, 1, 1, 1, 1)` are deficient even at the
     asymptotic tail supremum `(83/82)·(89/88)·(97/96)`, forcing `P ≥ 9 · 5,061,771 = 45,555,939`.
2. **Unified `GoodCov` divisor-sum lifting from `220077 = 81 · 11 · 13 · 19`:**
   - Certifies `GoodCov (220077).divisors 186464` with six gaps `{2, 5, 6, 7, 8, 18}` (`max gap = 18`).
   - Lifts `3^(a-4)` (`res3_cover` on `2717`, `B = 11`), `11^(b-1)` (`res11_cover` on `20007`, `B = 29`),
     `13^(c-1)` (`res13_cover` on `16929`, `B = 31`), and `19^(d-1)` (`res19_cover` on `11583`, `B = 37`)
     via `goodCov_mul_res_pow` (`19p + B ≤ U`), then lifts `23^e, q₁^e₁, q₂^e₂, q₃^e₃` via
     `goodCov_mul_prime_pow` (`20p + 17 ≤ U`) uniformly by size alone from `P ≥ 45,555,939`,
     giving `220077 · Uₙ = 186464 · n > 220077 · Δ` and forcing `Δ ∈ {2, 5, 6, 7, 8, 18}`.
3. **Modular collapse & 3-shard refutation:**
   - None of `{11, 13, 19, 23, 27}` divides any `Δ ∈ {2, 5, 6, 7, 8, 18}`, so `(11, 13, 19, 23) ∤ σ(p^k)`
     (`badSE`, immediately refuting `a = 4` via `11 ∣ 121` and `a = 5` via `13 ∣ 364`) and `27 ∤ σ(n)` (`badS`).
   - Furthermore `9 ∣ S₂ → Δ = 18`, `3 ∣ S₂ → Δ ∈ {6, 18}`, `4 ∣ S₂ → Δ ∈ {2, 6, 18}`, and
     `2 ∣ S₂ → Δ ∈ {2, 6, 8, 18}`.
   - Nested `checkExpMod` into `checkQ1Blocks` (`10 × 8`, start `83`), `checkTailQ2` / `checkQ2Blocks`
     (`12 × 32`), and O(1) `checkQ3_all` refutes all surviving candidates (`3,364` calls total) via
     three compact pure `decide +kernel` shards (`cert_a6`, `cert_a7`, `cert_a8p`).
-/

namespace Erdos470Cutoff83H2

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
  s == 2 || s == 5 || s == 6 || s == 7 || s == 8 || s == 18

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

private def seed7List : List ℕ := [1, 3, 9, 11, 13, 19, 27]

private def extra32List : List ℕ := [33, 39, 57, 81, 99, 117, 143, 171, 209, 247, 297, 351, 429, 513, 627, 741, 891, 1053, 1287, 1539, 1881, 2223, 2717, 3861, 5643, 6669, 8151, 11583, 16929, 20007, 24453, 73359]

private lemma seed7_goodCov : GoodCov seed7List.toFinset 64 := by
  have hchk : (List.range 65).all
      (fun s => isGap s || canMake seed7List s) = true := by
    decide +kernel
  have hnd : seed7List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 65 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hU : 64 ≤ U) (hd_not : d ∉ D) (hd_le : d ≤ U - 18) :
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
    (hcov : GoodCov D U) (hU : 64 ≤ U) (hnd : ds.Nodup)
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

private lemma base220077_goodCov : GoodCov (220077 : ℕ).divisors 186464 := by
  have hchk : checkInsertChain 64 extra32List = true := by decide
  have hnd : extra32List.Nodup := by decide
  have hdisj : ∀ d ∈ extra32List, d ∉ seed7List.toFinset := by decide
  have hsum : 64 + extra32List.sum = 186464 := by decide
  have hcov := goodCov_chain seed7_goodCov (le_refl 64) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed7List.toFinset ∪ extra32List.toFinset ⊆ (220077 : ℕ).divisors := by
    have hall : (seed7List ++ extra32List).all (fun d => decide (220077 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed7List ++ extra32List := by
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
  [[], [1], [1, 9, 11], [3], [1, 3], [1, 3, 9, 11], [3, 9, 13], [1, 3, 9, 13], [3, 11, 13], [9], [1, 9],
   [11], [3, 9], [1, 3, 9], [3, 11], [1, 3, 11], [3, 13], [1, 3, 13], [1, 3, 9, 11, 13]]

private lemma res3_cover :
    ∀ j < 3, ∃ s ≤ 11, s % 3 = j ∧ HasSum (2717 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 2717 3 11 res3Tbl = true)

private lemma res11_cover :
    ∀ j < 11, ∃ s ≤ 29, s % 11 = j ∧ HasSum (20007 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 20007 11 29 res11Tbl = true)

private lemma res13_cover :
    ∀ j < 13, ∃ s ≤ 31, s % 13 = j ∧ HasSum (16929 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 16929 13 31 res13Tbl = true)

private lemma res19_cover :
    ∀ j < 19, ∃ s ≤ 37, s % 19 = j ∧ HasSum (11583 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 11583 19 37 res19Tbl = true)

/- ### 3. Prime facts, deficiency of `(4,1,1,1,1)` / `(5,1,1,1,1)`, and `Δ ∈ {2, 5, 6, 7, 8, 18}` -/

private lemma prime_3 : (3 : ℕ).Prime := by norm_num
private lemma prime_11 : (11 : ℕ).Prime := by norm_num
private lemma prime_13 : (13 : ℕ).Prime := by norm_num
private lemma prime_19 : (19 : ℕ).Prime := by norm_num
private lemma prime_23 : (23 : ℕ).Prime := by norm_num

private lemma sig_prefix5 {a b c d e : ℕ} :
    ∑ x ∈ (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e).divisors, x =
      sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e := by
  have h11 : ¬ 11 ∣ 3 ^ a := ndvd_pow prime_11 prime_3 (by omega) a
  have h13 : ¬ 13 ∣ 3 ^ a * 11 ^ b :=
    ndvd_mul2 prime_13 (ndvd_pow prime_13 prime_3 (by omega) a) (ndvd_pow prime_13 prime_11 (by omega) b)
  have h19 : ¬ 19 ∣ 3 ^ a * 11 ^ b * 13 ^ c :=
    ndvd_mul2 prime_19
      (ndvd_mul2 prime_19 (ndvd_pow prime_19 prime_3 (by omega) a) (ndvd_pow prime_19 prime_11 (by omega) b))
      (ndvd_pow prime_19 prime_13 (by omega) c)
  have h23 : ¬ 23 ∣ 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d :=
    ndvd_mul2 prime_23
      (ndvd_mul2 prime_23
        (ndvd_mul2 prime_23 (ndvd_pow prime_23 prime_3 (by omega) a) (ndvd_pow prime_23 prime_11 (by omega) b))
        (ndvd_pow prime_23 prime_13 (by omega) c))
      (ndvd_pow prime_23 prime_19 (by omega) d)
  rw [sig_mul_pow prime_23 h23 e, sig_mul_pow prime_19 h19 d, sig_mul_pow prime_13 h13 c,
      sig_mul_pow prime_11 h11 b, sum_divisors_prime_pow_eq_sigmaPE prime_3 a]

private lemma ndvd_prefix5_of_gt23 {a b c d e q : ℕ} (hq : q.Prime) (hgt : 23 < q) :
    ¬ q ∣ 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e :=
  ndvd_mul2 hq
    (ndvd_mul2 hq
      (ndvd_mul2 hq
        (ndvd_mul2 hq (ndvd_pow hq prime_3 (by omega) a) (ndvd_pow hq prime_11 (by omega) b))
        (ndvd_pow hq prime_13 (by omega) c))
      (ndvd_pow hq prime_19 (by omega) d))
    (ndvd_pow hq prime_23 (by omega) e)

private lemma gap_six {Δ : ℕ} (hgap : isGap Δ = true) :
    Δ = 2 ∨ Δ = 5 ∨ Δ = 6 ∨ Δ = 7 ∨ Δ = 8 ∨ Δ = 18 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with ((((h | h) | h) | h) | h) | h <;> omega

private lemma tail3_abund_contra {P S p1 p2 p3 q1 e1 q2 e2 q3 e3 : ℕ}
    (hS_pos : 0 < S) (hp1 : 2 ≤ p1) (hp2 : 2 ≤ p2) (hp3 : 2 ≤ p3)
    (hq1 : p1 ≤ q1) (hq2 : p2 ≤ q2) (hq3 : p3 ≤ q3)
    (hcap : S * p1 * p2 * p3 ≤ 2 * P * (p1 - 1) * (p2 - 1) * (p3 - 1))
    (hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) : False := by
  have hb1 := sigmaPE_bound_step (p := p1) (q := q1) (e := e1) hp1 hq1
  have hb2 := sigmaPE_bound_step (p := p2) (q := q2) (e := e2) hp2 hq2
  have hb3 := sigmaPE_bound_step (p := p3) (q := q3) (e := e3) hp3 hq3
  have hprod123 := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hb1 hb2) hb3
  have hmul : S * ((sigmaPE q1 e1 * (p1 - 1)) * (sigmaPE q2 e2 * (p2 - 1)) * (sigmaPE q3 e3 * (p3 - 1))) <
      S * ((p1 * q1 ^ e1) * (p2 * q2 ^ e2) * (p3 * q3 ^ e3)) :=
    Nat.mul_lt_mul_of_pos_left hprod123 hS_pos
  have hpos_den : 0 < (p1 - 1) * (p2 - 1) * (p3 - 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hlt_rhs : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * ((p1 - 1) * (p2 - 1) * (p3 - 1)) <
      (S * p1 * p2 * p3) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by
    calc 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * ((p1 - 1) * (p2 - 1) * (p3 - 1))
        < (S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) * ((p1 - 1) * (p2 - 1) * (p3 - 1)) :=
          Nat.mul_lt_mul_of_pos_right hAb hpos_den
      _ = S * ((sigmaPE q1 e1 * (p1 - 1)) * (sigmaPE q2 e2 * (p2 - 1)) * (sigmaPE q3 e3 * (p3 - 1))) := by ring
      _ < S * ((p1 * q1 ^ e1) * (p2 * q2 ^ e2) * (p3 * q3 ^ e3)) := hmul
      _ = (S * p1 * p2 * p3) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by ring
  have hle_rhs : (S * p1 * p2 * p3) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ≤
      2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * ((p1 - 1) * (p2 - 1) * (p3 - 1)) := by
    have := Nat.mul_le_mul_right (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) hcap
    calc (S * p1 * p2 * p3) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
        ≤ (2 * P * (p1 - 1) * (p2 - 1) * (p3 - 1)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := this
      _ = 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * ((p1 - 1) * (p2 - 1) * (p3 - 1)) := by ring
  omega

private lemma goodCov_n_of_box {a b c d e q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 4 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 83 ≤ q1) (hq2_lo : 89 ≤ q2) (hq3_lo : 97 ≤ q3)
    (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hn_lt : 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hw : (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).Weird) :
    ∃ U, 220077 * U = 186464 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∧
      GoodCov (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors U := by
  have ha_eq : 3 ^ a = 81 * 3 ^ (a - 4) := by
    have h : a = 4 + (a - 4) := by omega
    conv_lhs => rw [h, pow_add]; norm_num
  have hb_eq : 11 ^ b = 11 * 11 ^ (b - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  have hc_eq : 13 ^ c = 13 * 13 ^ (c - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hc, pow_succ']
  have hd_eq : 19 ^ d = 19 * 19 ^ (d - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hM4_eq : 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d =
      220077 * 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1) := by
    rw [ha_eq, hb_eq, hc_eq, hd_eq]; ring
  have h3p : 1 ≤ 3 ^ (a - 4) := Nat.one_le_pow _ _ (by norm_num)
  have h11p : 1 ≤ 11 ^ (b - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h13p : 1 ≤ 13 ^ (c - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h19p : 1 ≤ 19 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h23p : 23 ≤ 23 ^ e := le_pow_of_pos 23 he
  have hq1_pow : q1 ≤ q1 ^ e1 := le_pow_of_pos q1 he1
  have hq2_pow : q2 ≤ q2 ^ e2 := le_pow_of_pos q2 he2
  have hq3_pow : q3 ≤ q3 ^ e3 := le_pow_of_pos q3 he3
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  -- Lift 3^(a-4), 11^(b-1), 13^(c-1), 19^(d-1)
  have hcov1 : GoodCov (220077 * 3 ^ (a - 4)).divisors (186464 * 3 ^ (a - 4)) :=
    goodCov_mul_res_pow (by norm_num) prime_3 (by norm_num : 2717 ∣ 220077)
      (by norm_num : ¬ 3 ∣ 2717) res3_cover base220077_goodCov (by norm_num) (a - 4)
  have hU1_ge : 186464 ≤ 186464 * 3 ^ (a - 4) := Nat.le_mul_of_pos_right _ (by omega)
  have hcov2 : GoodCov (220077 * 3 ^ (a - 4) * 11 ^ (b - 1)).divisors
      (186464 * 3 ^ (a - 4) * 11 ^ (b - 1)) :=
    goodCov_mul_res_pow (by positivity) prime_11
      (dvd_mul_of_dvd_left (by norm_num : 20007 ∣ 220077) _)
      (by norm_num : ¬ 11 ∣ 20007) res11_cover hcov1 (by omega) (b - 1)
  have hU2_ge : 186464 ≤ 186464 * 3 ^ (a - 4) * 11 ^ (b - 1) :=
    le_trans hU1_ge (Nat.le_mul_of_pos_right _ (by omega))
  have hcov3 : GoodCov (220077 * 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1)).divisors
      (186464 * 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1)) :=
    goodCov_mul_res_pow (by positivity) prime_13
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num : 16929 ∣ 220077) _) _)
      (by norm_num : ¬ 13 ∣ 16929) res13_cover hcov2 (by omega) (c - 1)
  have hU3_ge : 186464 ≤ 186464 * 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) :=
    le_trans hU2_ge (Nat.le_mul_of_pos_right _ (by omega))
  have hcov4 : GoodCov (220077 * 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1)).divisors
      (186464 * 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1)) :=
    goodCov_mul_res_pow (by positivity) prime_19
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num : 11583 ∣ 220077) _) _) _)
      (by norm_num : ¬ 19 ∣ 11583) res19_cover hcov3 (by omega) (d - 1)
  rw [← hM4_eq] at hcov4
  set M4 := 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d
  set U4 := 186464 * 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1)
  have hU4_ge : 186464 ≤ U4 := le_trans hU3_ge (Nat.le_mul_of_pos_right _ (by omega))
  -- Lift 23^e
  have hnd23 : ¬ 23 ∣ M4 :=
    ndvd_mul2 prime_23
      (ndvd_mul2 prime_23
        (ndvd_mul2 prime_23 (ndvd_pow prime_23 prime_3 (by omega) a) (ndvd_pow prime_23 prime_11 (by omega) b))
        (ndvd_pow prime_23 prime_13 (by omega) c))
      (ndvd_pow prime_23 prime_19 (by omega) d)
  have hcov5 : GoodCov (M4 * 23 ^ e).divisors (U4 * 23 ^ e) :=
    goodCov_mul_prime_pow (by positivity) prime_23 hnd23 hcov4 (by omega) e
  set P := M4 * 23 ^ e
  set U5 := U4 * 23 ^ e
  have hndq1 : ¬ q1 ∣ P := ndvd_prefix5_of_gt23 hq1p (by omega)
  have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix5_of_gt23 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hndq3 : ¬ q3 ∣ P * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix5_of_gt23 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  -- Rule out (4,1,1,1,1) and (5,1,1,1,1) by abundancy -> 9-fold boost on P and U5
  have h9fold : 38598048 ≤ U5 ∧ 45555939 ≤ P := by
    have hnot45 : ¬ (a ≤ 5 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1) := by
      rintro ⟨ha5, rfl, rfl, rfl, rfl⟩
      have hAb := abundant_lt_sigma hw.1
      have hsig_n : ∑ x ∈ (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors, x =
          (sigmaPE 3 a * sigmaPE 11 1 * sigmaPE 13 1 * sigmaPE 19 1 * sigmaPE 23 1) *
            sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
        rw [sig_mul_pow hq3p hndq3 e3, sig_mul_pow hq2p hndq2 e2, sig_mul_pow hq1p hndq1 e1, sig_prefix5]
      rw [hsig_n] at hAb
      have ha45 : a = 4 ∨ a = 5 := by omega
      rcases ha45 with rfl | rfl
      · have hPval : P = 5061771 := by dsimp only [P, M4]; norm_num
        have hSval : sigmaPE 3 4 * sigmaPE 11 1 * sigmaPE 13 1 * sigmaPE 19 1 * sigmaPE 23 1 = 9757440 := by decide
        rw [hPval, hSval] at hAb
        exact tail3_abund_contra (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hq1_lo hq2_lo hq3_lo (by norm_num) hAb
      · have hPval : P = 15185313 := by dsimp only [P, M4]; norm_num
        have hSval : sigmaPE 3 5 * sigmaPE 11 1 * sigmaPE 13 1 * sigmaPE 19 1 * sigmaPE 23 1 = 29352960 := by decide
        rw [hPval, hSval] at hAb
        exact tail3_abund_contra (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hq1_lo hq2_lo hq3_lo (by norm_num) hAb
    have hP_eq : P = 220077 * 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1) * 23 ^ e := by
      dsimp only [P]; rw [hM4_eq]
    have hscale : 9 * 23 ≤ 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1) * 23 ^ e := by
      by_cases ha6 : 6 ≤ a
      · have h3_2 : 9 ≤ 3 ^ (a - 4) := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (show 2 ≤ a - 4 by omega); norm_num at this; exact this
        have h1 : 9 ≤ 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1) :=
          le_trans h3_2 (le_trans (Nat.le_mul_of_pos_right _ (by omega))
            (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))))
        exact Nat.mul_le_mul h1 h23p
      · by_cases hb2 : 2 ≤ b
        · have h11_1 : 11 ≤ 11 ^ (b - 1) := le_pow_of_pos 11 (by omega)
          have h1 : 11 ≤ 3 ^ (a - 4) * 11 ^ (b - 1) := Nat.mul_le_mul h3p h11_1
          have h2 : 11 ≤ 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1) :=
            le_trans h1 (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega)))
          exact le_trans (by norm_num) (Nat.mul_le_mul h2 h23p)
        · by_cases hc2 : 2 ≤ c
          · have h13_1 : 13 ≤ 13 ^ (c - 1) := le_pow_of_pos 13 (by omega)
            have h1 : 13 ≤ 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul h3p h11p) h13_1
            have h2 : 13 ≤ 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1) :=
              le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
            exact le_trans (by norm_num) (Nat.mul_le_mul h2 h23p)
          · by_cases hd2 : 2 ≤ d
            · have h19_1 : 19 ≤ 19 ^ (d - 1) := le_pow_of_pos 19 (by omega)
              have h1 : 19 ≤ 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3p h11p) h13p) h19_1
              exact le_trans (by norm_num) (Nat.mul_le_mul h1 h23p)
            · have he2' : 2 ≤ e := by omega
              have h23_2 : 529 ≤ 23 ^ e := by
                have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 23) he2'; norm_num at this; exact this
              have h1 : 1 ≤ 3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3p h11p) h13p) h19p
              exact le_trans (by norm_num) (Nat.mul_le_mul h1 h23_2)
    constructor
    · have hU5_eq : U5 = 186464 * (3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1) * 23 ^ e) := by
        dsimp only [U5, U4]; ring
      rw [hU5_eq]
      exact le_trans (by norm_num) (Nat.mul_le_mul_left 186464 hscale)
    · have hP_eq' : P = 220077 * (3 ^ (a - 4) * 11 ^ (b - 1) * 13 ^ (c - 1) * 19 ^ (d - 1) * 23 ^ e) := by
        rw [hP_eq]; ring
      rw [hP_eq']
      exact le_trans (by norm_num) (Nat.mul_le_mul_left 220077 hscale)
  -- Size bound on q1
  have hq1_le : q1 ≤ 27997 := by
    by_contra h
    have h1 : 27998 ≤ q1 ^ e1 := le_trans (by omega) hq1_pow
    have h2 : 28000 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 28002 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h9fold.2 h1) h2) h3
    have hbig : LIMIT ≤ 45555939 * 27998 * 28000 * 28002 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT := hn_lt
    omega
  -- Lift q1^e1
  have hcov6 : GoodCov (P * q1 ^ e1).divisors (U5 * q1 ^ e1) :=
    goodCov_mul_prime_pow (by positivity) hq1p hndq1 hcov5 (by omega) e1
  have hU6_ge : 3203637984 ≤ U5 * q1 ^ e1 := by
    have := Nat.mul_le_mul h9fold.1 (le_trans hq1_lo hq1_pow); omega
  -- Size bound on q2
  have hq2_le : q2 ≤ 514265 := by
    by_contra h
    have h1 : 83 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 514266 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 514268 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h9fold.2 h1) h2) h3
    have hbig : LIMIT ≤ 45555939 * 83 * 514266 * 514268 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT := hn_lt
    omega
  -- Lift q2^e2
  have hcov7 : GoodCov (P * q1 ^ e1 * q2 ^ e2).divisors (U5 * q1 ^ e1 * q2 ^ e2) :=
    goodCov_mul_prime_pow (by positivity) hq2p hndq2 hcov6 (by omega) e2
  have hU7_ge : 285123780576 ≤ U5 * q1 ^ e1 * q2 ^ e2 := by
    have := Nat.mul_le_mul hU6_ge (le_trans hq2_lo hq2_pow); omega
  -- Size bound on q3
  have hq3_le : q3 ≤ 2971576384 := by
    by_contra h
    have h1 : 83 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 89 ≤ q2 ^ e2 := le_trans hq2_lo hq2_pow
    have h3 : 2971576385 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h9fold.2 h1) h2) h3
    have hbig : LIMIT ≤ 45555939 * 83 * 89 * 2971576385 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT := hn_lt
    omega
  -- Lift q3^e3
  have hcov8 : GoodCov (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors (U5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    goodCov_mul_prime_pow (by positivity) hq3p hndq3 hcov7 (by omega) e3
  refine ⟨U5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3, ?_, hcov8⟩
  have hM4U4 : 220077 * U4 = 186464 * M4 := by
    dsimp only [U4]; rw [hM4_eq]; ring
  dsimp only [U5, P]
  calc 220077 * (U4 * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
      = (220077 * U4) * (23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by ring
    _ = (186464 * M4) * (23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by rw [hM4U4]
    _ = 186464 * (M4 * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by ring

private lemma delta_in_six_of_box {a b c d e q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 4 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 83 ≤ q1) (hq2_lo : 89 ≤ q2) (hq3_lo : 97 ≤ q3)
    (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hn_lt : 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hw : (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).Weird)
    (hdef : ∀ x ∈ (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors,
      x.Deficient) :
    let n := 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3
    ∃ Δ, (Δ = 2 ∨ Δ = 5 ∨ Δ = 6 ∨ Δ = 7 ∨ Δ = 8 ∨ Δ = 18) ∧ ∑ x ∈ n.divisors, x = 2 * n + Δ := by
  set P := 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e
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
      (ndvd_mul2 hq3p (ndvd_prefix5_of_gt23 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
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
  have hsub : 2 * n + Δ = ∑ x ∈ n.divisors, x := Nat.add_sub_of_le (le_of_lt hAb)
  have hΔ_lt : 48 * Δ < n := by
    have hq3_1 : 1 ≤ q3 := Nat.succ_le_of_lt hq3_pos
    have h1 : Δ * (q3 - 1) < 2 * n := by
      rw [← hsub] at hsig_bound
      have hmul : (2 * n + Δ) * (q3 - 1) + 2 * n = 2 * n * q3 + Δ * (q3 - 1) := by
        rw [Nat.add_mul, Nat.add_right_comm]
        congr 1
        conv_rhs => rw [← Nat.sub_add_cancel hq3_1, Nat.mul_add, mul_one]
      have hlt : 2 * n * q3 + Δ * (q3 - 1) < 2 * n * q3 + 2 * n := by
        rw [← hmul]
        exact Nat.add_lt_add_right hsig_bound (2 * n)
      exact Nat.lt_of_add_lt_add_left hlt
    have h2 : 96 * Δ ≤ Δ * (q3 - 1) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left Δ (Nat.le_sub_of_add_le hq3_lo)
    have h3 : 2 * (48 * Δ) < 2 * n := by
      rw [show 2 * (48 * Δ) = 96 * Δ by ring]
      exact lt_of_le_of_lt h2 h1
    exact Nat.lt_of_mul_lt_mul_left h3
  rcases goodCov_n_of_box ha hb hc hd he he1 he2 he3 hq1p hq2p hq3p hq1_lo hq2_lo hq3_lo hq12 hq23 hn_lt hw with ⟨U, hUeq, hcov⟩
  have hUeq' : 220077 * U = 186464 * n := hUeq
  have hΔ_le_U : Δ ≤ U := by
    have h1 : 220077 * Δ ≤ 186464 * (48 * Δ) := by
      rw [show 186464 * (48 * Δ) = 8950272 * Δ by ring]
      exact Nat.mul_le_mul_right Δ (by norm_num)
    have h2 : 186464 * (48 * Δ) < 186464 * n := Nat.mul_lt_mul_of_pos_left hΔ_lt (by norm_num)
    have h3 : 220077 * Δ < 220077 * U := hUeq'.symm ▸ lt_of_le_of_lt h1 h2
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left h3)
  have hgap : isGap Δ = true := by
    by_contra hfalse
    have hf' : isGap Δ = false := Bool.eq_false_iff.mpr hfalse
    rcases hcov Δ hΔ_le_U hf' with ⟨S, hSsub, hSsum⟩
    have hSprop : S ⊆ n.properDivisors := by
      intro x hx
      have hxdiv := hSsub hx
      have hxle : x ≤ Δ := by
        calc x ≤ ∑ y ∈ S, y := Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hx
          _ = Δ := hSsum
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.dvd_of_mem_divisors hxdiv,
          lt_of_le_of_lt hxle (lt_of_le_of_lt (Nat.le_mul_of_pos_left Δ (by norm_num : 0 < 48)) hΔ_lt)⟩
    exact hw.2 (pseudoperfect_of_complement hn_pos hAb hSprop hSsum)
  exact ⟨Δ, gap_six hgap, hsub.symm⟩

/- ### 4. Generic sound nested 6-delta refutation of `σ(n) = 2 * n + Δ` -/

private def badQ (q : ℕ) : Bool :=
  q % 3 == 0 || q % 5 == 0 || q % 7 == 0 || q % 11 == 0 || q % 13 == 0 ||
  q % 17 == 0 || q % 19 == 0 || q % 23 == 0 || q % 29 == 0 || q % 31 == 0 ||
  q % 37 == 0 || q % 41 == 0

private lemma badQ_false_of_prime {q : ℕ} (hq : q.Prime) (hgt : 41 < q) : badQ q = false := by
  have nd : ∀ p, 1 < p → p ≤ 41 → q % p ≠ 0 := by
    intro p hp1 hp2 h0
    rcases hq.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  simp only [badQ, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nd 3 (by omega) (by omega), nd 5 (by omega) (by omega)⟩,
    nd 7 (by omega) (by omega)⟩, nd 11 (by omega) (by omega)⟩,
    nd 13 (by omega) (by omega)⟩, nd 17 (by omega) (by omega)⟩,
    nd 19 (by omega) (by omega)⟩, nd 23 (by omega) (by omega)⟩,
    nd 29 (by omega) (by omega)⟩, nd 31 (by omega) (by omega)⟩,
    nd 37 (by omega) (by omega)⟩, nd 41 (by omega) (by omega)⟩

private def badSE (se : ℕ) : Bool :=
  se % 11 == 0 || se % 13 == 0 || se % 19 == 0 || se % 23 == 0

private lemma badSE_false_of_ndvd {se : ℕ}
    (h11 : ¬ 11 ∣ se) (h13 : ¬ 13 ∣ se) (h19 : ¬ 19 ∣ se) (h23 : ¬ 23 ∣ se) :
    badSE se = false := by
  simp only [badSE, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨fun h => h11 (Nat.dvd_of_mod_eq_zero h), fun h => h13 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h19 (Nat.dvd_of_mod_eq_zero h)⟩, fun h => h23 (Nat.dvd_of_mod_eq_zero h)⟩

private def badS (S : ℕ) : Bool :=
  S % 27 == 0

private lemma badS_false_of_ndvd {S : ℕ} (h27 : ¬ 27 ∣ S) : badS S = false := by
  simp only [badS, beq_eq_false_iff_ne]
  exact fun h => h27 (Nat.dvd_of_mod_eq_zero h)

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
    (hΔ_pos : 0 < Δ) (hq2_lo : 83 ≤ q2) (hq23 : q2 + 2 ≤ q3)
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
    checkQ3_delta 6 q2 M2 S2 && checkQ3_delta 18 q2 M2 S2
  else if S2 % 4 == 0 then
    checkQ3_delta 2 q2 M2 S2 && checkQ3_delta 6 q2 M2 S2 && checkQ3_delta 18 q2 M2 S2
  else if S2 % 2 == 0 then
    checkQ3_delta 2 q2 M2 S2 && checkQ3_delta 6 q2 M2 S2 &&
    checkQ3_delta 8 q2 M2 S2 && checkQ3_delta 18 q2 M2 S2
  else
    checkQ3_delta 2 q2 M2 S2 && checkQ3_delta 5 q2 M2 S2 &&
    checkQ3_delta 6 q2 M2 S2 && checkQ3_delta 7 q2 M2 S2 &&
    checkQ3_delta 8 q2 M2 S2 && checkQ3_delta 18 q2 M2 S2

private lemma checkQ3_all_sound {Δ q2 M2 S2 q3 e3 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 5 ∨ Δ = 6 ∨ Δ = 7 ∨ Δ = 8 ∨ Δ = 18)
    (h9 : 9 ∣ S2 → Δ = 18)
    (h3 : 3 ∣ S2 → Δ = 6 ∨ Δ = 18)
    (h4 : 4 ∣ S2 → Δ = 2 ∨ Δ = 6 ∨ Δ = 18)
    (h2 : 2 ∣ S2 → Δ = 2 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 18)
    (hq2_lo : 83 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq3p : q3.Prime) (hq3_odd : Odd q3) (he3 : 1 ≤ e3)
    (hS2_gt : 18 < S2) (hM2_def : S2 < 2 * M2)
    (hsize : M2 * q3 ^ e3 < LIMIT)
    (hM2q3_def : 2 ≤ e3 → S2 * (q3 + 1) < 2 * (M2 * q3))
    (heq : S2 * sigmaPE q3 e3 = 2 * (M2 * q3 ^ e3) + Δ)
    (hchk : checkQ3_all q2 M2 S2 = true) : False := by
  have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hΔ_lt : Δ < S2 := by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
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
      simp only [Bool.and_eq_true] at hchk
      rcases h3 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3m)) with rfl | rfl
      · exact hgo hchk.1
      · exact hgo hchk.2
    · rw [if_neg h3m] at hchk
      by_cases h4m : S2 % 4 == 0
      · rw [if_pos h4m] at hchk
        simp only [Bool.and_eq_true] at hchk
        rcases h4 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4m)) with rfl | rfl | rfl
        · exact hgo hchk.1.1
        · exact hgo hchk.1.2
        · exact hgo hchk.2
      · rw [if_neg h4m] at hchk
        by_cases h2m : S2 % 2 == 0
        · rw [if_pos h2m] at hchk
          simp only [Bool.and_eq_true] at hchk
          rcases h2 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2m)) with rfl | rfl | rfl | rfl
          · exact hgo hchk.1.1.1
          · exact hgo hchk.1.1.2
          · exact hgo hchk.1.2
          · exact hgo hchk.2
        · rw [if_neg h2m] at hchk
          simp only [Bool.and_eq_true] at hchk
          rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hgo hchk.1.1.1.1.1
          · exact hgo hchk.1.1.1.1.2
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
        checkExpMod q2 (q2 + 2) (checkQ3_all q2) 5 M1 S1 q2 (1 + q2)) &&
      checkQ2Inner M1 S1 k (q2 + 2)

private lemma checkQ2Inner_sound {M1 S1 k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkQ2Inner M1 S1 k qStart = true) :
    ∀ q2, qStart ≤ q2 → q2 < qStart + 2 * k → q2 % 2 = 1 →
      (badQ q2 ||
        decide (LIMIT ≤ M1 * q2 * (q2 + 2)) ||
        checkExpMod q2 (q2 + 2) (checkQ3_all q2) 5 M1 S1 q2 (1 + q2)) = true := by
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
    (hΔ_mem : Δ = 2 ∨ Δ = 5 ∨ Δ = 6 ∨ Δ = 7 ∨ Δ = 8 ∨ Δ = 18)
    (hS_gt : 18 < S1) (hS_lt : S1 < 2 * M1)
    (hqS_odd : qStart % 2 = 1) (hqS_lo : S1 < (2 * M1 - S1) * qStart)
    (hchk : checkQ2Blocks M1 S1 b qStart = true) :
    ∀ q2 e2 q3 e3, qStart ≤ q2 → 83 ≤ q2 → q2 + 2 ≤ q3 →
      q2.Prime → q3.Prime → Odd q2 → Odd q3 → 1 ≤ e2 → 1 ≤ e3 →
      M1 * q2 ^ e2 * q3 ^ e3 < LIMIT →
      S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2) →
      (2 ≤ e3 → S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3)) →
      badSE (sigmaPE q2 e2) = false → badS (S1 * sigmaPE q2 e2) = false →
      (9 ∣ S1 * sigmaPE q2 e2 → Δ = 18) →
      (3 ∣ S1 * sigmaPE q2 e2 → Δ = 6 ∨ Δ = 18) →
      (4 ∣ S1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 6 ∨ Δ = 18) →
      (2 ∣ S1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 18) →
      S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2 * q3 ^ e3) + Δ →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q2 e2 q3 e3 hle _ hq23 _ _ _ _ he2 he3 hsz _ _ _ _ _ _ _ _ heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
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
    intro q2 e2 q3 e3 hle h83 hq23 hq2p hq3p hq2o hq3o he2 he3 hsz hdef2 hdef3 h2nd hS2nd h9 h3 h4 h2 heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [checkQ2Blocks] at hchk
    by_cases hlim : LIMIT ≤ M1 * qStart * (qStart + 2)
    · have h1 : qStart ≤ q2 ^ e2 := le_trans hle (le_pow_of_pos q2 he2)
      have h2' : qStart + 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have : M1 * qStart * (qStart + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2'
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
            have h2' : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (le_pow_of_pos q3 he3)
            have : M1 * q2 * (q2 + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2'
            omega
          have hce : checkExpMod q2 (q2 + 2) (checkQ3_all q2) 5 M1 S1 (q2 ^ 1) (sigmaPE q2 1) = true := by
            rcases hstep with (h | h) | h
            · exact absurd (hbq.symm.trans h) Bool.false_ne_true
            · omega
            · simpa [pow_one, sigmaPE_one, Nat.add_comm] using h
          have hsz_e2 : M1 * q2 ^ e2 * (q2 + 2) < LIMIT := by
            have h2' : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (le_pow_of_pos q3 he3)
            have : M1 * q2 ^ e2 * (q2 + 2) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
              Nat.mul_le_mul_left _ h2'
            omega
          have hBad : ∀ M2 S2, checkQ3_all q2 M2 S2 = true →
              (M2 = M1 * q2 ^ e2 ∧ S2 = S1 * sigmaPE q2 e2 → False) := by
            intro M2 S2 hcq ⟨hM, hS⟩
            subst hM; subst hS
            have hS2_gt18 : 18 < S1 * sigmaPE q2 e2 := by
              have := sigmaPE_pos q2 e2; nlinarith
            exact checkQ3_all_sound hΔ_mem h9 h3 h4 h2 h83 hq23 hq3p hq3o he3 hS2_gt18 hdef2 hsz hdef3 heq hcq
          exact checkExpMod_sound (p := q2) (rp := q2 + 2) (by omega) hBad hce e2 he2
            hsz_e2 hdef2 h2nd hS2nd ⟨rfl, rfl⟩
        · have hlo2 : S1 < (2 * M1 - S1) * (qStart + 64) := by
            have := Nat.mul_le_mul_left (2 * M1 - S1) (by omega : qStart ≤ qStart + 64)
            omega
          exact ih (by omega) hlo2 hnext q2 e2 q3 e3 (by omega) h83 hq23 hq2p hq3p hq2o hq3o
            he2 he3 hsz hdef2 hdef3 h2nd hS2nd h9 h3 h4 h2 heq

private def checkTailQ2 (q1 M1 S1 : ℕ) : Bool :=
  if LIMIT ≤ M1 * (q1 + 2) * (q1 + 4) then true
  else if 2 * M1 ≤ S1 then true
  else
    let D1 := 2 * M1 - S1
    let q0 := max (q1 + 2) (S1 / D1 + 1)
    let qStart := if q0 % 2 == 0 then q0 + 1 else q0
    checkQ2Blocks M1 S1 12 qStart

private lemma checkTailQ2_sound {Δ q1 M1 S1 q2 e2 q3 e3 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 5 ∨ Δ = 6 ∨ Δ = 7 ∨ Δ = 8 ∨ Δ = 18)
    (hS_gt : 18 < S1) (hS_lt : S1 < 2 * M1)
    (hq1_lo : 83 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq2p : q2.Prime) (hq3p : q3.Prime) (hq2o : Odd q2) (hq3o : Odd q3)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hsz : M1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hdef_q2 : S1 * (q2 + 1) < 2 * (M1 * q2))
    (hdef2 : S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2))
    (hdef3 : 2 ≤ e3 → S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3))
    (h2nd : badSE (sigmaPE q2 e2) = false) (hS2nd : badS (S1 * sigmaPE q2 e2) = false)
    (h9 : 9 ∣ S1 * sigmaPE q2 e2 → Δ = 18)
    (h3 : 3 ∣ S1 * sigmaPE q2 e2 → Δ = 6 ∨ Δ = 18)
    (h4 : 4 ∣ S1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 6 ∨ Δ = 18)
    (h2 : 2 ∣ S1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 18)
    (heq : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2 * q3 ^ e3) + Δ)
    (hchk : checkTailQ2 q1 M1 S1 = true) : False := by
  simp only [checkTailQ2] at hchk
  by_cases hlim : LIMIT ≤ M1 * (q1 + 2) * (q1 + 4)
  · have h1 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
    have h2' : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have : M1 * (q1 + 2) * (q1 + 4) ≤ M1 * q2 ^ e2 * q3 ^ e3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2'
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
      have h2' : S1 / D1 < q2 := Nat.lt_of_mul_lt_mul_left h1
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
      have h2' := Nat.mul_le_mul_left D1 h1
      rw [Nat.mul_add, mul_one] at h2'
      omega
    exact checkQ2Blocks_sound hΔ_mem hS_gt hS_lt hqStart_odd hqStart_lo hchk
      q2 e2 q3 e3 hqStart_le (by omega) hq23 hq2p hq3p hq2o hq3o he2 he3 hsz
      hdef2 hdef3 h2nd hS2nd h9 h3 h4 h2 heq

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
        checkExpMod q1 ((q1 + 2) * (q1 + 4)) (checkTailQ2 q1) 5 P S q1 (1 + q1)) &&
      checkQ1Inner P S k (q1 + 2)

private lemma checkQ1Inner_sound {P S k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkQ1Inner P S k qStart = true) :
    ∀ q1, qStart ≤ q1 → q1 < qStart + 2 * k → q1 % 2 = 1 →
      (badQ q1 ||
        decide (LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4)) ||
        checkExpMod q1 ((q1 + 2) * (q1 + 4)) (checkTailQ2 q1) 5 P S q1 (1 + q1)) = true := by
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
    (hΔ_mem : Δ = 2 ∨ Δ = 5 ∨ Δ = 6 ∨ Δ = 7 ∨ Δ = 8 ∨ Δ = 18)
    (hS_gt : 18 < S) (hqS_odd : qStart % 2 = 1) (hqS_ge : 2 ≤ qStart)
    (hchk : checkQ1Blocks P S b qStart = true) :
    ∀ q1 e1 q2 e2 q3 e3, qStart ≤ q1 → 83 ≤ q1 → q1 + 2 ≤ q2 → q2 + 2 ≤ q3 →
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
      (3 ∣ S * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 6 ∨ Δ = 18) →
      (4 ∣ S * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 6 ∨ Δ = 18) →
      (2 ∣ S * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 18) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
        2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + Δ →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q1 e1 q2 e2 q3 e3 hle _ hq12 hq23 _ _ _ _ _ _ he1 he2 he3 hsz _ _ _ _ _ _ _ _ _ _ _ _ heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [checkQ1Blocks, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have h1 : qStart ≤ q1 ^ e1 := le_trans hle (le_pow_of_pos q1 he1)
      have h2' : qStart + 2 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      have h3 : qStart + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P h1) h2') h3
      omega
    · have hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
          S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by omega
      exact q1_stop_3_contra (by omega) hqS_ge hle hq12 hq23 hab hAb
  | succ b ih =>
    intro q1 e1 q2 e2 q3 e3 hle h83 hq12 hq23 hq1p hq2p hq3p hq1o hq2o hq3o
      he1 he2 he3 hsz hdef1 hdef_q2 hdef2 hdef3 h1nd h2nd hS1nd hS2nd h9 h3 h4 h2 heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [checkQ1Blocks] at hchk
    by_cases hlim : LIMIT ≤ P * qStart * (qStart + 2) * (qStart + 4)
    · have h1 : qStart ≤ q1 ^ e1 := le_trans hle (le_pow_of_pos q1 he1)
      have h2' : qStart + 2 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      have h3 : qStart + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P h1) h2') h3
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
            have h2' : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
            have h3 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
            have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P h1) h2') h3
            omega
          have hce : checkExpMod q1 ((q1 + 2) * (q1 + 4)) (checkTailQ2 q1) 5 P S (q1 ^ 1) (sigmaPE q1 1) = true := by
            rcases hstep with (h | h) | h
            · exact absurd (hbq.symm.trans h) Bool.false_ne_true
            · omega
            · simpa [pow_one, sigmaPE_one, Nat.add_comm] using h
          have hsz_e1 : P * q1 ^ e1 * ((q1 + 2) * (q1 + 4)) < LIMIT := by
            have h2' : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
            have h3 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
            have h23 : (q1 + 2) * (q1 + 4) ≤ q2 ^ e2 * q3 ^ e3 := Nat.mul_le_mul h2' h3
            have hmul := Nat.mul_le_mul_left (P * q1 ^ e1) h23
            have hassoc : P * q1 ^ e1 * (q2 ^ e2 * q3 ^ e3) = P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
            exact lt_of_le_of_lt (hassoc ▸ hmul) hsz
          have hBad : ∀ M1 S1, checkTailQ2 q1 M1 S1 = true →
              (M1 = P * q1 ^ e1 ∧ S1 = S * sigmaPE q1 e1 → False) := by
            intro M1 S1 hct ⟨hM, hS⟩
            subst hM; subst hS
            have hS1_gt : 18 < S * sigmaPE q1 e1 := by
              have := sigmaPE_pos q1 e1; nlinarith
            exact checkTailQ2_sound hΔ_mem hS1_gt hdef1 h83 hq12 hq23 hq2p hq3p hq2o hq3o he2 he3
              hsz hdef_q2 hdef2 hdef3 h2nd hS2nd h9 h3 h4 h2 heq hct
          exact checkExpMod_sound (p := q1) (rp := (q1 + 2) * (q1 + 4)) (by omega) hBad hce e1 he1
            hsz_e1 hdef1 h1nd hS1nd ⟨rfl, rfl⟩
        · exact ih (by omega) (by omega) hnext q1 e1 q2 e2 q3 e3 (by omega) h83 hq12 hq23
            hq1p hq2p hq3p hq1o hq2o hq3o he1 he2 he3 hsz hdef1 hdef_q2 hdef2 hdef3
            h1nd h2nd hS1nd hS2nd h9 h3 h4 h2 heq


/- ### 5. Three compact `decide +kernel` shards and assembly -/

private abbrev TAIL_MIN : ℕ := 716539
private abbrev RP_E : ℕ := 716539
private abbrev RP_D : ℕ := 23 * RP_E
private abbrev RP_C : ℕ := 19 * RP_D
private abbrev RP_B : ℕ := 13 * RP_C
private abbrev RP_A : ℕ := 11 * RP_B

private def chkE (P S : ℕ) : Bool :=
  checkExpMod 23 RP_E (fun P1 S1 => checkQ1Blocks P1 S1 10 83) 8 P S 23 24

private def chkD (P S : ℕ) : Bool :=
  checkExpMod 19 RP_D chkE 8 P S 19 20

private def chkC (P S : ℕ) : Bool :=
  checkExpMod 13 RP_C chkD 10 P S 13 14

private def chkB (P S : ℕ) : Bool :=
  checkExpMod 11 RP_B chkC 10 P S 11 12

private lemma cert_a6 :
    chkB (3 ^ 6) (sigmaPE 3 6) = true := by decide +kernel
private lemma cert_a7 :
    chkB (3 ^ 7) (sigmaPE 3 7) = true := by decide +kernel
private lemma cert_a8p :
    checkExpMod 3 RP_A chkB 20 1 1 (3 ^ 8) (sigmaPE 3 8) = true := by decide +kernel

private lemma sigma5_gt18 {a b c d e : ℕ} (ha : 4 ≤ a) :
    18 < sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e := by
  have ha4 : 121 ≤ sigmaPE 3 a := by
    have := sigmaPE_ratio_mono (p := 3) (by norm_num) ha
    have h1 : 81 ≤ 3 ^ a := by
      have : 3 ^ 4 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      norm_num at this; exact this
    have hsig4 : sigmaPE 3 4 = 121 := by decide
    have hpow4 : 3 ^ 4 = 81 := by norm_num
    rw [hsig4, hpow4] at this; nlinarith
  have hb1 := sigmaPE_pos 11 b
  have hc1 := sigmaPE_pos 13 c
  have hd1 := sigmaPE_pos 19 d
  have he1 := sigmaPE_pos 23 e
  have h1 : 0 < sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e := by positivity
  calc 18 < 121 := by norm_num
    _ ≤ sigmaPE 3 a := ha4
    _ ≤ sigmaPE 3 a * (sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e) :=
      Nat.le_mul_of_pos_right _ h1
    _ = sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e := by ring

private lemma dispatch_certs {Δ a b c d e q1 e1 q2 e2 q3 e3 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 5 ∨ Δ = 6 ∨ Δ = 7 ∨ Δ = 8 ∨ Δ = 18)
    (ha : 4 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 83 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3)
    (hn_lt : 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hsz_a : 3 ^ a * RP_A < LIMIT)
    (hsz_b : 3 ^ a * 11 ^ b * RP_B < LIMIT)
    (hsz_c : 3 ^ a * 11 ^ b * 13 ^ c * RP_C < LIMIT)
    (hsz_d : 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * RP_D < LIMIT)
    (hsz_e : 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * RP_E < LIMIT)
    (hdef_a : sigmaPE 3 a < 2 * 3 ^ a)
    (hdef_b : sigmaPE 3 a * sigmaPE 11 b < 2 * (3 ^ a * 11 ^ b))
    (hdef_c : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c < 2 * (3 ^ a * 11 ^ b * 13 ^ c))
    (hdef_d : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d <
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d))
    (hdef_e : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e <
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e))
    (hdef_M1 : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 <
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1))
    (hdef_M1q2 : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e *
        sigmaPE q1 e1 * (q2 + 1) <
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2))
    (hdef_M2 : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2))
    (hdef_M2q3 : 2 ≤ e3 →
      sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) <
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3))
    (hnd_a : badSE (sigmaPE 3 a) = false)
    (hnd_b : badSE (sigmaPE 11 b) = false)
    (hnd_c : badSE (sigmaPE 13 c) = false)
    (hnd_d : badSE (sigmaPE 19 d) = false)
    (hnd_e : badSE (sigmaPE 23 e) = false)
    (hnd_1 : badSE (sigmaPE q1 e1) = false)
    (hnd_2 : badSE (sigmaPE q2 e2) = false)
    (hSa : badS (sigmaPE 3 a) = false)
    (hSb : badS (sigmaPE 3 a * sigmaPE 11 b) = false)
    (hSc : badS (sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c) = false)
    (hSd : badS (sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d) = false)
    (hSe : badS (sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e) = false)
    (hS1 : badS (sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1) = false)
    (hS2 : badS (sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 * sigmaPE q2 e2) = false)
    (h9 : 9 ∣ sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 18)
    (h3 : 3 ∣ sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 6 ∨ Δ = 18)
    (h4 : 4 ∣ sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 6 ∨ Δ = 18)
    (h2 : 2 ∣ sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 18)
    (hdelta : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + Δ) :
    False := by
  have hBad_e : ∀ Pe Se, checkQ1Blocks Pe Se 10 83 = true →
      (Pe = 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e ∧
       Se = sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e → False) := by
    intro Pe Se hq ⟨hP, hS⟩
    subst hP; subst hS
    exact checkQ1Blocks_sound hΔ_mem (sigma5_gt18 ha) (by norm_num) (by norm_num) hq
      q1 e1 q2 e2 q3 e3 hq1_lo hq1_lo hq12 hq23 hq1p hq2p hq3p hq1o hq2o hq3o
      he1 he2 he3 hn_lt hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hnd_1 hnd_2 hS1 hS2 h9 h3 h4 h2 hdelta
  have hBad_d : ∀ Pd Sd, chkE Pd Sd = true →
      (Pd = 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d ∧
       Sd = sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d → False) := by
    intro Pd Sd hce ⟨hP, hS⟩
    have hce' : checkExpMod 23 RP_E (fun P1 S1 => checkQ1Blocks P1 S1 10 83) 8 Pd Sd (23 ^ 1) (sigmaPE 23 1) = true := by
      simpa [chkE, pow_one, sigmaPE_one] using hce
    subst hP; subst hS
    exact checkExpMod_sound (p := 23) (rp := RP_E) (by norm_num) hBad_e hce' e he hsz_e hdef_e hnd_e hSe ⟨rfl, rfl⟩
  have hBad_c : ∀ Pc Sc, chkD Pc Sc = true →
      (Pc = 3 ^ a * 11 ^ b * 13 ^ c ∧
       Sc = sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c → False) := by
    intro Pc Sc hcd ⟨hP, hS⟩
    have hcd' : checkExpMod 19 RP_D chkE 8 Pc Sc (19 ^ 1) (sigmaPE 19 1) = true := by
      simpa [chkD, pow_one, sigmaPE_one] using hcd
    subst hP; subst hS
    exact checkExpMod_sound (p := 19) (rp := RP_D) (by norm_num) hBad_d hcd' d hd hsz_d hdef_d hnd_d hSd ⟨rfl, rfl⟩
  have hBad_b : ∀ Pb Sb, chkC Pb Sb = true →
      (Pb = 3 ^ a * 11 ^ b ∧
       Sb = sigmaPE 3 a * sigmaPE 11 b → False) := by
    intro Pb Sb hcc ⟨hP, hS⟩
    have hcc' : checkExpMod 13 RP_C chkD 10 Pb Sb (13 ^ 1) (sigmaPE 13 1) = true := by
      simpa [chkC, pow_one, sigmaPE_one] using hcc
    subst hP; subst hS
    exact checkExpMod_sound (p := 13) (rp := RP_C) (by norm_num) hBad_c hcc' c hc hsz_c hdef_c hnd_c hSc ⟨rfl, rfl⟩
  have hBad_a : ∀ Pa Sa, chkB Pa Sa = true →
      (Pa = 3 ^ a ∧ Sa = sigmaPE 3 a → False) := by
    intro Pa Sa hcb ⟨hP, hS⟩
    have hcb' : checkExpMod 11 RP_B chkC 10 Pa Sa (11 ^ 1) (sigmaPE 11 1) = true := by
      simpa [chkB, pow_one, sigmaPE_one] using hcb
    subst hP; subst hS
    exact checkExpMod_sound (p := 11) (rp := RP_B) (by norm_num) hBad_b hcb' b hb hsz_b hdef_b hnd_b hSb ⟨rfl, rfl⟩
  by_cases ha4 : a = 4
  · subst ha4
    have hbad34 : badSE (sigmaPE 3 4) = true := by decide
    exact Bool.false_ne_true (hnd_a.symm.trans hbad34)
  · by_cases ha5 : a = 5
    · subst ha5
      have hbad35 : badSE (sigmaPE 3 5) = true := by decide
      exact Bool.false_ne_true (hnd_a.symm.trans hbad35)
    · by_cases ha6 : a = 6
      · subst ha6; exact hBad_a _ _ cert_a6 ⟨rfl, rfl⟩
      · by_cases ha7 : a = 7
        · subst ha7; exact hBad_a _ _ cert_a7 ⟨rfl, rfl⟩
        · have hBad_a1 : ∀ Pa Sa, chkB Pa Sa = true → (Pa = 1 * 3 ^ a ∧ Sa = 1 * sigmaPE 3 a → False) := by
            intro Pa Sa hcb ⟨hP, hS⟩
            exact hBad_a Pa Sa hcb ⟨by simpa [one_mul] using hP, by simpa [one_mul] using hS⟩
          exact checkExpMod_sound (p := 3) (rp := RP_A) (by norm_num) hBad_a1 cert_a8p a (by omega)
            (by simpa [one_mul] using hsz_a) (by simpa [one_mul] using hdef_a) hnd_a
            (by simpa [one_mul] using hSa) ⟨rfl, rfl⟩

private lemma mul_rp_lt {M p e r L : ℕ} (he : 1 ≤ e) (h : M * p ^ e * r < L) :
    M * (p * r) < L :=
  lt_of_le_of_lt
    (calc M * (p * r) ≤ M * (p ^ e * r) :=
            Nat.mul_le_mul_left M (Nat.mul_le_mul_right r (le_pow_of_pos p he))
      _ = M * p ^ e * r := (mul_assoc M (p ^ e) r).symm)
    h

private lemma close_box {a b c d e q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 4 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 83 ≤ q1) (hq2_lo : 89 ≤ q2) (hq3_lo : 97 ≤ q3)
    (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3)
    (hn_lt : 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hw : (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).Weird)
    (hdef : ∀ x ∈ (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors,
      x.Deficient) : False := by
  rcases delta_in_six_of_box ha hb hc hd he he1 he2 he3 hq1p hq2p hq3p hq1_lo hq2_lo hq3_lo hq12 hq23
    hn_lt hw hdef with ⟨Δ, hΔ_mem, hdelta⟩
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hnd11 : ¬ 11 ∣ 3 ^ a := ndvd_pow prime_11 prime_3 (by omega) a
  have hnd13 : ¬ 13 ∣ 3 ^ a * 11 ^ b :=
    ndvd_mul2 prime_13 (ndvd_pow prime_13 prime_3 (by omega) a) (ndvd_pow prime_13 prime_11 (by omega) b)
  have hnd19 : ¬ 19 ∣ 3 ^ a * 11 ^ b * 13 ^ c :=
    ndvd_mul2 prime_19
      (ndvd_mul2 prime_19 (ndvd_pow prime_19 prime_3 (by omega) a) (ndvd_pow prime_19 prime_11 (by omega) b))
      (ndvd_pow prime_19 prime_13 (by omega) c)
  have hndq1 : ¬ q1 ∣ 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e := ndvd_prefix5_of_gt23 hq1p (by omega)
  have hndq2 : ¬ q2 ∣ 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix5_of_gt23 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hndq3 : ¬ q3 ∣ 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix5_of_gt23 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hsig_a : ∑ x ∈ (3 ^ a).divisors, x = sigmaPE 3 a := sum_divisors_prime_pow_eq_sigmaPE prime_3 a
  have hsig_b : ∑ x ∈ (3 ^ a * 11 ^ b).divisors, x = sigmaPE 3 a * sigmaPE 11 b := by
    rw [sig_mul_pow prime_11 hnd11 b, hsig_a]
  have hsig_c : ∑ x ∈ (3 ^ a * 11 ^ b * 13 ^ c).divisors, x =
      sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c := by
    rw [sig_mul_pow prime_13 hnd13 c, hsig_b]
  have hsig_d : ∑ x ∈ (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d).divisors, x =
      sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d := by
    rw [sig_mul_pow prime_19 hnd19 d, hsig_c]
  have hsig_e : ∑ x ∈ (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e).divisors, x =
      sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e := sig_prefix5
  have hsig_M1 : ∑ x ∈ (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1).divisors, x =
      sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 := by
    rw [sig_mul_pow hq1p hndq1 e1, hsig_e]
  have hsig_M2 : ∑ x ∈ (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2).divisors, x =
      sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 := by
    rw [sig_mul_pow hq2p hndq2 e2, hsig_M1]
  have hsig_n : ∑ x ∈ (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors, x =
      sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    rw [sig_mul_pow hq3p hndq3 e3, hsig_M2]
  rw [hsig_n] at hdelta
  let SIG := sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e *
    sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3
  let N := 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3
  have ha_eq : 3 ^ a = 27 * 3 ^ (a - 3) := by
    have h : a = 3 + (a - 3) := by omega
    conv_lhs => rw [h, pow_add]; norm_num
  have hb_eq : 11 ^ b = 11 * 11 ^ (b - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  have hc_eq : 13 ^ c = 13 * 13 ^ (c - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hc, pow_succ']
  have hd_eq : 19 ^ d = 19 * 19 ^ (d - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have he_eq : 23 ^ e = 23 * 23 ^ (e - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  have h27_N : 27 ∣ N :=
    ⟨3 ^ (a - 3) * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; rw [ha_eq]; ring⟩
  have h9_N : 9 ∣ N := dvd_trans (by norm_num : 9 ∣ 27) h27_N
  have h3_N : 3 ∣ N := dvd_trans (by norm_num : 3 ∣ 27) h27_N
  have hn_odd : Odd N := by
    dsimp only [N]
    have o3 : Odd (3 ^ a) := Odd.pow (by decide)
    have o11 : Odd (11 ^ b) := Odd.pow (by decide)
    have o13 : Odd (13 ^ c) := Odd.pow (by decide)
    have o19 : Odd (19 ^ d) := Odd.pow (by decide)
    have o23 : Odd (23 ^ e) := Odd.pow (by decide)
    exact ((((((o3.mul o11).mul o13).mul o19).mul o23).mul (Odd.pow hq1o)).mul
      (Odd.pow hq2o)).mul (Odd.pow hq3o)
  have hnd_div : ∀ m, m ∣ N → ¬ m ∣ Δ → ¬ m ∣ SIG := by
    intro m hmN hmΔ hmS
    exact hmΔ ((Nat.dvd_add_right (dvd_mul_of_dvd_right hmN 2)).mp (hdelta ▸ hmS))
  have hnd_11 : ¬ 11 ∣ SIG := hnd_div 11
    ⟨3 ^ a * 11 ^ (b - 1) * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; rw [hb_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  have hnd_13 : ¬ 13 ∣ SIG := hnd_div 13
    ⟨3 ^ a * 11 ^ b * 13 ^ (c - 1) * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; rw [hc_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  have hnd_19 : ¬ 19 ∣ SIG := hnd_div 19
    ⟨3 ^ a * 11 ^ b * 13 ^ c * 19 ^ (d - 1) * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; rw [hd_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  have hnd_23 : ¬ 23 ∣ SIG := hnd_div 23
    ⟨3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ (e - 1) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3,
      by dsimp only [N]; rw [he_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  have hnd_27 : ¬ 27 ∣ SIG := hnd_div 27 h27_N (by rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  have hbad_factor : ∀ x, x ∣ SIG → badSE x = false := fun x hx =>
    badSE_false_of_ndvd (fun h => hnd_11 (dvd_trans h hx)) (fun h => hnd_13 (dvd_trans h hx))
      (fun h => hnd_19 (dvd_trans h hx)) (fun h => hnd_23 (dvd_trans h hx))
  have hbadS_factor : ∀ x, x ∣ SIG → badS x = false := fun x hx =>
    badS_false_of_ndvd (fun h => hnd_27 (dvd_trans h hx))
  have hnd_a : badSE (sigmaPE 3 a) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _) _)
  have hnd_b : badSE (sigmaPE 11 b) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _)
  have hnd_c : badSE (sigmaPE 13 c) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _)
  have hnd_d : badSE (sigmaPE 19 d) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
  have hnd_e : badSE (sigmaPE 23 e) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have hnd_1 : badSE (sigmaPE q1 e1) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hnd_2 : badSE (sigmaPE q2 e2) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hSa : badS (sigmaPE 3 a) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _) _)
  have hSb : badS (sigmaPE 3 a * sigmaPE 11 b) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _)
  have hSc : badS (sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _)
  have hSd : badS (sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have hSe : badS (sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have hS1 : badS (sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1) = false := hbadS_factor _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hS2 : badS (sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 * sigmaPE q2 e2) = false := hbadS_factor _ (dvd_mul_right _ _)
  have h9_S2 : 9 ∣ sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 18 := by
    intro h9s
    have h9S : 9 ∣ SIG := dvd_mul_of_dvd_left h9s _
    have h9Δ : 9 ∣ Δ := (Nat.dvd_add_right (dvd_mul_of_dvd_right h9_N 2)).mp (hdelta ▸ h9S)
    rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h3_S2 : 3 ∣ sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 6 ∨ Δ = 18 := by
    intro h3s
    have h3S : 3 ∣ SIG := dvd_mul_of_dvd_left h3s _
    have h3Δ : 3 ∣ Δ := (Nat.dvd_add_right (dvd_mul_of_dvd_right h3_N 2)).mp (hdelta ▸ h3S)
    rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h4_S2 : 4 ∣ sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 6 ∨ Δ = 18 := by
    intro h4s
    have h4S : 4 ∣ SIG := dvd_mul_of_dvd_left h4s _
    have h4m : SIG % 4 = 0 := Nat.mod_eq_zero_of_dvd h4S
    rcases hn_odd with ⟨k, hk⟩
    have hΔm : Δ % 4 = 2 := by
      have : SIG = 2 * (2 * k + 1) + Δ := by rw [← hk]; exact hdelta
      omega
    rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h2_S2 : 2 ∣ sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 18 := by
    intro h2s
    have h2S : 2 ∣ SIG := dvd_mul_of_dvd_left h2s _
    have h2Δ : 2 ∣ Δ := (Nat.dvd_add_right (dvd_mul_right 2 N)).mp (hdelta ▸ h2S)
    rcases hΔ_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  -- Proper-divisor deficiencies at every prefix level
  have h11g : 2 ≤ 11 ^ b := le_trans (by norm_num) (le_pow_of_pos 11 hb)
  have h13g : 2 ≤ 13 ^ c := le_trans (by norm_num) (le_pow_of_pos 13 hc)
  have h19g : 2 ≤ 19 ^ d := le_trans (by norm_num) (le_pow_of_pos 19 hd)
  have h23g : 2 ≤ 23 ^ e := le_trans (by norm_num) (le_pow_of_pos 23 he)
  have hq3g : 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
  have hdef_a : sigmaPE 3 a < 2 * 3 ^ a := by
    rw [← hsig_a]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h11g (by positivity : 0 < 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_b : sigmaPE 3 a * sigmaPE 11 b < 2 * (3 ^ a * 11 ^ b) := by
    rw [← hsig_b]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h13g (by positivity : 0 < 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_c : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c < 2 * (3 ^ a * 11 ^ b * 13 ^ c) := by
    rw [← hsig_c]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h19g (by positivity : 0 < 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_d : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d <
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d) := by
    rw [← hsig_d]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h23g (by positivity : 0 < q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_e : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e <
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e) := by
    rw [← hsig_e]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq3g (by positivity : 0 < q1 ^ e1 * q2 ^ e2)) (by ring)
  have hdef_M1 : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 <
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1) := by
    rw [← hsig_M1]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq3g (by positivity : 0 < q2 ^ e2)) (by ring)
  have hdef_M1q2 : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e *
        sigmaPE q1 e1 * (q2 + 1) <
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2) := by
    have hsig_M1q2 : ∑ x ∈ (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2).divisors, x =
        sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e * sigmaPE q1 e1 * (q2 + 1) := by
      have := sig_mul_pow hq2p hndq2 1
      rw [hsig_M1, show q2 ^ 1 = q2 from pow_one q2, sigmaPE_one] at this; exact this
    rw [← hsig_M1q2]
    have hp2 : q2 ^ e2 = q2 * q2 ^ (e2 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he2, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq3g (by positivity : 0 < q2 ^ (e2 - 1)))
      (by rw [hp2]; ring)
  have hdef_M2 : sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2) := by
    rw [← hsig_M2]
    exact def_of_mul_factor hdef (by positivity) (by omega : 1 < q3 ^ e3) rfl
  have hdef_M2q3 : 2 ≤ e3 →
      sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) <
      2 * (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3) := by
    intro he3_ge2
    have hsig_M2q3 : ∑ x ∈ (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3).divisors, x =
        sigmaPE 3 a * sigmaPE 11 b * sigmaPE 13 c * sigmaPE 19 d * sigmaPE 23 e *
          sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) := by
      have := sig_mul_pow hq3p hndq3 1
      rw [hsig_M2, show q3 ^ 1 = q3 from pow_one q3, sigmaPE_one] at this; exact this
    rw [← hsig_M2q3]
    have hp3 : q3 ^ e3 = q3 * q3 ^ (e3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he3, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (lt_of_lt_of_le (by omega) (le_pow_of_pos q3 (show 1 ≤ e3 - 1 by omega)))
      (by rw [hp3]; ring)
  -- Size lower bounds for nested checkExpMod calls
  have htail_ge : TAIL_MIN ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
    have h1 : 83 ≤ q1 ^ e1 := le_trans hq1_lo (le_pow_of_pos q1 he1)
    have h2 : 89 ≤ q2 ^ e2 := le_trans hq2_lo (le_pow_of_pos q2 he2)
    have h3 : 97 ≤ q3 ^ e3 := le_trans hq3_lo (le_pow_of_pos q3 he3)
    have hp2 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    dsimp only [TAIL_MIN]; omega
  have hsz_e : 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * RP_E < LIMIT := by
    have hmul := Nat.mul_le_mul_left (3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e) htail_ge
    have hassoc : 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * 23 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    exact lt_of_le_of_lt (hassoc ▸ hmul) hn_lt
  have hsz_d : 3 ^ a * 11 ^ b * 13 ^ c * 19 ^ d * RP_D < LIMIT := mul_rp_lt he hsz_e
  have hsz_c : 3 ^ a * 11 ^ b * 13 ^ c * RP_C < LIMIT := mul_rp_lt hd hsz_d
  have hsz_b : 3 ^ a * 11 ^ b * RP_B < LIMIT := mul_rp_lt hc hsz_c
  have hsz_a : 3 ^ a * RP_A < LIMIT := mul_rp_lt hb hsz_b
  exact dispatch_certs hΔ_mem ha hb hc hd he he1 he2 he3 hq1p hq2p hq3p hq1_lo hq12 hq23 hq1o hq2o hq3o
    hn_lt hsz_a hsz_b hsz_c hsz_d hsz_e hdef_a hdef_b hdef_c hdef_d hdef_e
    hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hnd_a hnd_b hnd_c hnd_d hnd_e hnd_1 hnd_2
    hSa hSb hSc hSd hSe hS1 hS2 h9_S2 h3_S2 h4_S2 h2_S2 hdelta

private lemma h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys, hylen⟩ _
  dsimp only
  intro hn_lt hw hdef
  rcases xs with _ | ⟨x3, _ | ⟨x11, _ | ⟨x13, _ | ⟨x19, _ | ⟨x23, _ | _⟩⟩⟩⟩⟩
  all_goals try (simp at hxs; done)
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  rcases hxs with ⟨⟨_, h3eq, ha, _⟩, ⟨_, h11eq, hb, _⟩, ⟨_, h13eq, hc, _⟩,
    ⟨_, h19eq, hd, _⟩, ⟨_, h23eq, he, _⟩⟩
  rcases ys with _ | ⟨y1, ys1⟩; · simp at hylen
  rcases ys1 with _ | ⟨y2, ys2⟩; · simp at hylen
  rcases ys2 with _ | ⟨y3, ys3⟩; · simp at hylen
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hylen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1p, hq1o, he1, hq12, _, hq2p, hq2o, he2, hq23, _, hq3p, hq3o, he3, _⟩
  have hq2_89 : 89 ≤ y2.1 := by
    have h85 : y2.1 ≠ 85 := by intro h; rw [h] at hq2p; exact absurd hq2p (by norm_num)
    have h87 : y2.1 ≠ 87 := by intro h; rw [h] at hq2p; exact absurd hq2p (by norm_num)
    rcases hq2o with ⟨k, hk⟩
    omega
  have hq3_97 : 97 ≤ y3.1 := by
    have h91 : y3.1 ≠ 91 := by intro h; rw [h] at hq3p; exact absurd hq3p (by norm_num)
    have h93 : y3.1 ≠ 93 := by intro h; rw [h] at hq3p; exact absurd hq3p (by norm_num)
    have h95 : y3.1 ≠ 95 := by intro h; rw [h] at hq3p; exact absurd hq3p (by norm_num)
    rcases hq3o with ⟨k, hk⟩
    omega
  have hn_eq :
      (([x3, x11, x13, x19, x23] ++ [y1, y2, y3]).map fun (p, e) => p ^ e).prod =
        3 ^ x3.2 * 11 ^ x11.2 * 13 ^ x13.2 * 19 ^ x19.2 * 23 ^ x23.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← h3eq, ← h11eq, ← h13eq, ← h19eq, ← h23eq]
    ring
  rw [hn_eq] at hn_lt hw hdef
  exact close_box ha hb hc hd he he1 he2 he3 hq1p hq2p hq3p hq1_lo hq2_89 hq3_97 hq12 hq23
    hq1o hq2o hq3o hn_lt hw hdef

end Erdos470Cutoff83H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 :=
  Erdos470Cutoff83H2.h2_proof
