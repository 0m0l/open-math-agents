import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- adapts the audited 82593 = 27·7·19·23 GoodCov interval-lifting (with win3_cop, win19_cop,
-- win23_cop), Δ ∈ {2, 6, 14, 18} excess isolation, modular exclusions ({19,23,43,73,27,21} ∤ σ(n)),
-- and nested exact-excess refutation from @bdolan02's accepted 82593 and 4-tail siblings.

/-!
# Closure of `[(3,3,false),(7,1,true),(19,1,false),(23,1,false),(43,1,false),(73,1,false)]`, Cutoff 75, 4 Tails (`n < 10^21`)

Proves `H2`: no primitive abundant odd weird number `n < 10^21` has prime factorization
`3^a · 7 · 19^b · 23^c · 43^d · 73^e · q₁^e₁ · q₂^e₂ · q₃^e₃ · q₄^e₄` with `a ≥ 3`,
`b, c, d, e, e₁, e₂, e₃, e₄ ≥ 1`, and odd primes `75 ≤ q₁ < q₂ < q₃ < q₄` (so `79 ≤ q₁`).

1. **Unified `GoodCov` divisor-sum lifting from `82593 = 27 · 7 · 19 · 23`:**
   - Certifies `GoodCov (82593).divisors 70988` with gap set `{2, 5, 6, 14, 15, 18}`.
   - Lifts `43^d`, `73^e`, raised powers `3^(a-3)` (`win3_cop` on `131537`), `19^(b-1)` (`win19_cop`
     on `4347`), `23^(c-1)` (`win23_cop` on `3591`), and coprime tails `q₁^e₁, q₂^e₂, q₃^e₃, q₄^e₄`
     (`19 + 19·p ≤ U`) to `82593 · Uₙ = 70988 · n`.
2. **Excess isolation `Δ ∈ {2, 6, 14, 18}` and modular exclusions:**
   - Deficiency of `n / q₄^e₄` with `85 ≤ q₄` gives `42 · Δ < n`, hence `Δ ≤ Uₙ`.
   - `8 = σ(7) ∣ σ(n)` and `Odd n` give `Δ % 4 = 2`, isolating `Δ ∈ {2, 6, 14, 18}`.
   - Since `27, 21, 19, 23, 43, 73 ∣ n` and none divides any `Δ ∈ {2, 6, 14, 18}`, none of
     `{19, 23, 43, 73, 27, 21}` divides `σ(n)`.
3. **Nested 4-tail sound refutation across six balanced `decide +kernel` shards:**
   - `checkExpModS` over `3, 19, 23, 43, 73` into `checkQ1Blocks` (`8 × 8`), `checkTailQ2` /
     `checkQ2Blocks` (`16 × 8`), `checkTailQ3` / `checkQ3Blocks` (`16 × 32`), and O(1)
     `checkQ4_4d` (`Δ ∈ {2, 6, 14, 18}`), verified via six pure `decide +kernel` shards
     (`cert_a3` .. `cert_a7`, `cert_a8p`; `9,031` `checkQ4_4d` calls total).
-/

namespace Erdos470Cutoff75H2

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

/- ### Part 2: `GoodCov` over `[0, U] \ {2, 5, 6, 14, 15, 18}` from `82593 = 27 * 7 * 19 * 23` and lifting -/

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

private def seed8List : List ℕ := [1, 3, 7, 9, 19, 21, 23, 27]
private def extra23List : List ℕ :=
  [57, 63, 69, 133, 161, 171, 189, 207, 399, 437, 483, 513, 621,
   1197, 1311, 1449, 3059, 3591, 3933, 4347, 9177, 11799, 27531]

private lemma seed8_goodCov : GoodCov seed8List.toFinset 91 := by
  have hchk : (List.range 92).all (fun s => isGap s || canMake seed8List s) = true := by
    decide +kernel
  have hnd : seed8List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 92 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hd_not : d ∉ D) (hd_le : d ≤ U - 18) :
    GoodCov (insert d D) (U + d) := by
  intro s hs hgap
  by_cases hsU : s ≤ U
  · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · rcases hcov (s - d) (by omega) (isGap_false_of_ge19 (by omega)) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 18) && checkInsertChain (u + d) ds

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
    have hd_not_D : d ∉ D := hdisj d List.mem_cons_self
    have hcov1 : GoodCov (insert d D) (U + d) := goodCov_insert hcov hd_not_D hd_le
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

private lemma base82593_goodCov : GoodCov (82593 : ℕ).divisors 70988 := by
  have hchk : checkInsertChain 91 extra23List = true := by decide
  have hnd : extra23List.Nodup := by decide
  have hdisj : ∀ d ∈ extra23List, d ∉ seed8List.toFinset := by decide
  have hsum : 91 + extra23List.sum = 70988 := by decide
  have hcov := goodCov_chain seed8_goodCov hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed8List.toFinset ∪ extra23List.toFinset ⊆ (82593 : ℕ).divisors := by
    have hall : (seed8List ++ extra23List).all (fun d => decide (82593 % d = 0 ∧ d ≠ 0)) = true := by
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

private def win19List : List ℕ := [1, 3, 7, 9, 21, 23, 27]
private def win23List : List ℕ := [1, 3, 7, 9, 19, 21, 27]

private lemma win3_cop : ∀ t, 49 ≤ t → t < 49 + 3 → HasSum (131537 : ℕ).divisors t := by
  intro t ht1 ht2
  have h1 : 1 ∈ (131537 : ℕ).divisors := Nat.mem_divisors.mpr ⟨by norm_num, by norm_num⟩
  have h7 : 7 ∈ (131537 : ℕ).divisors := Nat.mem_divisors.mpr ⟨by norm_num, by norm_num⟩
  have h19 : 19 ∈ (131537 : ℕ).divisors := Nat.mem_divisors.mpr ⟨by norm_num, by norm_num⟩
  have h23 : 23 ∈ (131537 : ℕ).divisors := Nat.mem_divisors.mpr ⟨by norm_num, by norm_num⟩
  have h43 : 43 ∈ (131537 : ℕ).divisors := Nat.mem_divisors.mpr ⟨by norm_num, by norm_num⟩
  have hcases : t = 49 ∨ t = 50 ∨ t = 51 := by omega
  rcases hcases with rfl | rfl | rfl
  · refine ⟨{7, 19, 23}, ?_, by norm_num⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · refine ⟨{1, 7, 19, 23}, ?_, by norm_num⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · refine ⟨{1, 7, 43}, ?_, by norm_num⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

private lemma win19_cop : ∀ t, 19 ≤ t → t < 19 + 19 → HasSum (4347 : ℕ).divisors t := by
  have hchk : (List.range 19).all (fun k => canMake win19List (19 + k)) = true := by decide +kernel
  have hnd : win19List.Nodup := by decide
  have hsub : win19List.toFinset ⊆ (4347 : ℕ).divisors := by
    have hall : win19List.all (fun d => decide (4347 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t ht1 ht2
  have hmem : t - 19 ∈ List.range 19 := List.mem_range.mpr (by omega)
  have hmk : canMake win19List t = true := by
    have h1 := List.all_eq_true.mp hchk (t - 19) hmem
    simpa [Nat.add_sub_cancel' ht1] using h1
  rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma win23_cop : ∀ t, 19 ≤ t → t < 19 + 23 → HasSum (3591 : ℕ).divisors t := by
  have hchk : (List.range 23).all (fun k => canMake win23List (19 + k)) = true := by decide +kernel
  have hnd : win23List.Nodup := by decide
  have hsub : win23List.toFinset ⊆ (3591 : ℕ).divisors := by
    have hall : win23List.all (fun d => decide (3591 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t ht1 ht2
  have hmem : t - 19 ∈ List.range 23 := List.mem_range.mpr (by omega)
  have hmk : canMake win23List t = true := by
    have h1 := List.all_eq_true.mp hchk (t - 19) hmem
    simpa [Nat.add_sub_cancel' ht1] using h1
  rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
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

private lemma goodCov_mul_div_prime_pow {m m_cop U p W : ℕ}
    (hm : 0 < m) (hp : p.Prime)
    (hsub : m_cop ∣ m) (hnd : ¬ p ∣ m_cop)
    (hcov : GoodCov m.divisors U)
    (hwin : ∀ t, W ≤ t → t < W + p → HasSum m_cop.divisors t)
    (hstep : W + 19 * p ≤ U)
    (k : ℕ) :
    GoodCov (m * p ^ k).divisors (U * p ^ k) := by
  have hppos : 0 < p := hp.pos
  induction k with
  | zero => simpa using hcov
  | succ k ih =>
    set M := m * p ^ k
    set Uk := U * p ^ k
    have hMpos : 0 < M := Nat.mul_pos hm (Nat.pow_pos hppos)
    have hUge : U ≤ Uk := Nat.le_mul_of_pos_right U (Nat.pow_pos hppos)
    have hsubM : m_cop ∣ M := dvd_trans hsub ⟨p ^ k, rfl⟩
    have hmul_eq : m * p ^ (k + 1) = M * p := by dsimp only [M]; rw [pow_succ]; ring
    have hUk_eq : U * p ^ (k + 1) = Uk * p := by dsimp only [Uk]; rw [pow_succ]; ring
    rw [hmul_eq, hUk_eq]
    intro s hs hgap
    by_cases hsUk : s ≤ Uk
    · rcases ih s hsUk hgap with ⟨S, hSsub, hSsum⟩
      refine ⟨S, Finset.Subset.trans hSsub ?_, hSsum⟩
      intro d hd
      have hdm := Nat.mem_divisors.mp hd
      exact Nat.mem_divisors.mpr ⟨dvd_trans hdm.1 ⟨p, rfl⟩, (Nat.mul_pos hMpos hppos).ne'⟩
    · have hs_ge_W : W ≤ s := by omega
      set q := (s - W) / p
      set r0 := (s - W) % p
      set r := W + r0
      have hr0_lt : r0 < p := Nat.mod_lt (s - W) hppos
      have hdiv : p * q + r0 = s - W := Nat.div_add_mod (s - W) p
      have hs_eq : r + p * q = s := by omega
      have hq_ge : 19 ≤ q := by
        have h1 : 19 * p ≤ s - W := by omega
        by_contra hlt
        have h2 : q + 1 ≤ 19 := by omega
        have h3 : p * q + p ≤ 19 * p := by nlinarith
        omega
      have hq_le : q ≤ Uk := by
        by_contra hgt
        have h1 : Uk + 1 ≤ q := by omega
        have h2 : p * (Uk + 1) ≤ p * q := Nat.mul_le_mul_left p h1
        have h3 : p * Uk + p = p * (Uk + 1) := by ring
        have h4 : Uk * p = p * Uk := mul_comm Uk p
        omega
      have h1 : HasSum m_cop.divisors r := hwin r (by omega) (by omega)
      have h2 : HasSum (M.divisors.image (p * ·)) (p * q) :=
        hasSum_image_mul hppos (ih q hq_le (isGap_false_of_ge19 hq_ge))
      have hdisj : Disjoint m_cop.divisors (M.divisors.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rcases Finset.mem_image.mp hd2 with ⟨x, _, rfl⟩
        have hdm := (Nat.mem_divisors.mp hd1).1
        exact hnd (dvd_trans ⟨x, rfl⟩ hdm)
      have hcomb := hasSum_disjoint_union hdisj h1 h2
      rw [hs_eq] at hcomb
      have hunion_sub : m_cop.divisors ∪ M.divisors.image (p * ·) ⊆ (M * p).divisors := by
        intro d hd
        rcases Finset.mem_union.mp hd with h1' | h2'
        · have hdm := (Nat.mem_divisors.mp h1').1
          exact Nat.mem_divisors.mpr ⟨dvd_trans hdm (dvd_trans hsubM ⟨p, rfl⟩),
            (Nat.mul_pos hMpos hppos).ne'⟩
        · rcases Finset.mem_image.mp h2' with ⟨x, hx, rfl⟩
          have hxm := (Nat.mem_divisors.mp hx).1
          exact Nat.mem_divisors.mpr ⟨by rw [mul_comm M p]; exact Nat.mul_dvd_mul_left p hxm,
            (Nat.mul_pos hMpos hppos).ne'⟩
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hunion_sub, hSsum⟩

private lemma goodCov_mul_prime_pow {m U p : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hnd : ¬ p ∣ m)
    (hcov : GoodCov m.divisors U) (hstep : 19 + 19 * p ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) :=
  goodCov_mul_div_prime_pow hm hp dvd_rfl hnd hcov
    (fun t ht1 ht2 => hcov t (by omega) (isGap_false_of_ge19 ht1)) hstep e


/- ### 3. Prime facts, divisor-sum formula, and reduction to `Δ ∈ {2, 6, 14, 18}` -/

private lemma prime_3 : (3 : ℕ).Prime := by norm_num
private lemma prime_7 : (7 : ℕ).Prime := by norm_num
private lemma prime_19 : (19 : ℕ).Prime := by norm_num
private lemma prime_23 : (23 : ℕ).Prime := by norm_num
private lemma prime_43 : (43 : ℕ).Prime := by norm_num
private lemma prime_73 : (73 : ℕ).Prime := by norm_num

private lemma sig_7 : ∑ d ∈ (7 : ℕ).divisors, d = 8 := by decide

private lemma sig_prefix5 {a b c d e : ℕ} :
    ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e := by
  have h3 : ¬ 3 ∣ 7 := by norm_num
  have h19 : ¬ 19 ∣ 7 * 3 ^ a :=
    ndvd_mul2 prime_19 (by norm_num) (ndvd_pow prime_19 prime_3 (by norm_num) a)
  have h23 : ¬ 23 ∣ 7 * 3 ^ a * 19 ^ b :=
    ndvd_mul2 prime_23
      (ndvd_mul2 prime_23 (by norm_num) (ndvd_pow prime_23 prime_3 (by norm_num) a))
      (ndvd_pow prime_23 prime_19 (by norm_num) b)
  have h43 : ¬ 43 ∣ 7 * 3 ^ a * 19 ^ b * 23 ^ c :=
    ndvd_mul2 prime_43
      (ndvd_mul2 prime_43
        (ndvd_mul2 prime_43 (by norm_num) (ndvd_pow prime_43 prime_3 (by norm_num) a))
        (ndvd_pow prime_43 prime_19 (by norm_num) b))
      (ndvd_pow prime_43 prime_23 (by norm_num) c)
  have h73 : ¬ 73 ∣ 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d :=
    ndvd_mul2 prime_73
      (ndvd_mul2 prime_73
        (ndvd_mul2 prime_73
          (ndvd_mul2 prime_73 (by norm_num) (ndvd_pow prime_73 prime_3 (by norm_num) a))
          (ndvd_pow prime_73 prime_19 (by norm_num) b))
        (ndvd_pow prime_73 prime_23 (by norm_num) c))
      (ndvd_pow prime_73 prime_43 (by norm_num) d)
  rw [sig_mul_pow prime_73 h73 e, sig_mul_pow prime_43 h43 d, sig_mul_pow prime_23 h23 c,
      sig_mul_pow prime_19 h19 b, sig_mul_pow prime_3 h3 a, sig_7]

private lemma ndvd_prefix5_of_gt73 {a b c d e q : ℕ} (hq : q.Prime) (hgt : 73 < q) :
    ¬ q ∣ 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e :=
  ndvd_mul2 hq
    (ndvd_mul2 hq
      (ndvd_mul2 hq
        (ndvd_mul2 hq
          (ndvd_mul2 hq (by simpa using ndvd_pow hq prime_7 (by omega) 1)
            (ndvd_pow hq prime_3 (by omega) a))
          (ndvd_pow hq prime_19 (by omega) b))
        (ndvd_pow hq prime_23 (by omega) c))
      (ndvd_pow hq prime_43 (by omega) d))
    (ndvd_pow hq prime_73 (by omega) e)

private lemma mod4_sub_two_mul_odd {s n : ℕ} (hs : s % 4 = 0) (hn : Odd n) (hlt : 2 * n < s) :
    (s - 2 * n) % 4 = 2 := by
  rcases hn with ⟨k, rfl⟩
  omega

private lemma gap_in_4d {Δ : ℕ} (hgap : isGap Δ = true) (h4 : Δ % 4 = 2) :
    Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with ((((h | h) | h) | h) | h) | h <;> omega

private lemma goodCov_n_of_box {a b c d e q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1_lo : 79 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hn_lt : 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e *
        q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT) :
    ∃ U, 82593 * U = 70988 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e *
          q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) ∧
      GoodCov (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e *
          q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).divisors U := by
  set ka := a - 3
  set kb := b - 1
  set kc := c - 1
  have ha_eq : 3 ^ a = 27 * 3 ^ ka := by
    have : a = 3 + ka := by omega
    rw [this, pow_add]; norm_num
  have hb_eq : 19 ^ b = 19 * 19 ^ kb := by
    have : b = 1 + kb := by omega
    rw [this, pow_add, pow_one]
  have hc_eq : 23 ^ c = 23 * 23 ^ kc := by
    have : c = 1 + kc := by omega
    rw [this, pow_add, pow_one]
  have hd_eq : 43 ^ d = 43 * 43 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have h43p : 43 ≤ 43 ^ d := le_pow_of_pos 43 hd
  have h73p : 73 ≤ 73 ^ e := le_pow_of_pos 73 he
  have h3kp : 1 ≤ 3 ^ ka := Nat.one_le_pow _ _ (by norm_num)
  have h19kp : 1 ≤ 19 ^ kb := Nat.one_le_pow _ _ (by norm_num)
  have h23kp : 1 ≤ 23 ^ kc := Nat.one_le_pow _ _ (by norm_num)
  have hq1_pow : q1 ≤ q1 ^ e1 := le_pow_of_pos q1 he1
  have hq2_pow : q2 ≤ q2 ^ e2 := le_pow_of_pos q2 he2
  have hq3_pow : q3 ≤ q3 ^ e3 := le_pow_of_pos q3 he3
  have hq4_pow : q4 ≤ q4 ^ e4 := le_pow_of_pos q4 he4
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  -- Lift 43^d onto 82593
  have hcov1 : GoodCov (82593 * 43 ^ d).divisors (70988 * 43 ^ d) :=
    goodCov_mul_prime_pow (by norm_num) prime_43 (by norm_num : ¬ 43 ∣ 82593) base82593_goodCov (by norm_num) d
  have hU1_ge : 3052484 ≤ 70988 * 43 ^ d := by
    have := Nat.mul_le_mul_left 70988 h43p; omega
  -- Lift 73^e
  have hnd73 : ¬ 73 ∣ 82593 * 43 ^ d :=
    ndvd_mul2 prime_73 (by norm_num) (ndvd_pow prime_73 prime_43 (by omega) d)
  have hcov2 : GoodCov (82593 * 43 ^ d * 73 ^ e).divisors (70988 * 43 ^ d * 73 ^ e) :=
    goodCov_mul_prime_pow (by positivity) prime_73 hnd73 hcov1 (by omega) e
  have hU2_ge : 222831332 ≤ 70988 * 43 ^ d * 73 ^ e := by
    have := Nat.mul_le_mul hU1_ge h73p; omega
  -- Lift 3^ka via win3_cop on 131537
  have h131537_dvd : 131537 ∣ 82593 * 43 ^ d * 73 ^ e := by
    refine ⟨27 * 43 ^ (d - 1) * 73 ^ e, ?_⟩
    rw [hd_eq]; ring
  have hcov3 : GoodCov (82593 * 43 ^ d * 73 ^ e * 3 ^ ka).divisors (70988 * 43 ^ d * 73 ^ e * 3 ^ ka) :=
    goodCov_mul_div_prime_pow (by positivity) prime_3 h131537_dvd (by norm_num : ¬ 3 ∣ 131537)
      hcov2 win3_cop (by omega) ka
  have hU3_ge : 222831332 ≤ 70988 * 43 ^ d * 73 ^ e * 3 ^ ka := by
    have := Nat.mul_le_mul hU2_ge h3kp; omega
  -- Lift 19^kb via win19_cop on 4347
  have h4347_dvd : 4347 ∣ 82593 * 43 ^ d * 73 ^ e * 3 ^ ka :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num : 4347 ∣ 82593) _) _) _
  have hcov4 : GoodCov (82593 * 43 ^ d * 73 ^ e * 3 ^ ka * 19 ^ kb).divisors
      (70988 * 43 ^ d * 73 ^ e * 3 ^ ka * 19 ^ kb) :=
    goodCov_mul_div_prime_pow (by positivity) prime_19 h4347_dvd (by norm_num : ¬ 19 ∣ 4347)
      hcov3 win19_cop (by omega) kb
  have hU4_ge : 222831332 ≤ 70988 * 43 ^ d * 73 ^ e * 3 ^ ka * 19 ^ kb := by
    have := Nat.mul_le_mul hU3_ge h19kp; omega
  -- Lift 23^kc via win23_cop on 3591
  have h3591_dvd : 3591 ∣ 82593 * 43 ^ d * 73 ^ e * 3 ^ ka * 19 ^ kb :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by norm_num : 3591 ∣ 82593) _) _) _) _
  have hcov5 : GoodCov (82593 * 43 ^ d * 73 ^ e * 3 ^ ka * 19 ^ kb * 23 ^ kc).divisors
      (70988 * 43 ^ d * 73 ^ e * 3 ^ ka * 19 ^ kb * 23 ^ kc) :=
    goodCov_mul_div_prime_pow (by positivity) prime_23 h3591_dvd (by norm_num : ¬ 23 ∣ 3591)
      hcov4 win23_cop (by omega) kc
  have hP_reord : 82593 * 43 ^ d * 73 ^ e * 3 ^ ka * 19 ^ kb * 23 ^ kc =
      7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e := by
    rw [ha_eq, hb_eq, hc_eq]; ring
  rw [hP_reord] at hcov5
  set P := 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e
  set U5 := 70988 * 43 ^ d * 73 ^ e * 3 ^ ka * 19 ^ kb * 23 ^ kc
  have hU5_ge : 222831332 ≤ U5 := by
    dsimp only [U5]; have := Nat.mul_le_mul hU4_ge h23kp; omega
  have hP_ge : 259259427 ≤ P := by
    have h1 : 82593 * 43 ≤ 82593 * 43 ^ d := Nat.mul_le_mul_left 82593 h43p
    have h2 : 82593 * 43 * 73 ≤ 82593 * 43 ^ d * 73 ^ e := Nat.mul_le_mul h1 h73p
    have h3 : 82593 * 43 * 73 * 1 ≤ 82593 * 43 ^ d * 73 ^ e * 3 ^ ka := Nat.mul_le_mul h2 h3kp
    have h4 : 82593 * 43 * 73 * 1 * 1 ≤ 82593 * 43 ^ d * 73 ^ e * 3 ^ ka * 19 ^ kb := Nat.mul_le_mul h3 h19kp
    have h5 : 82593 * 43 * 73 * 1 * 1 * 1 ≤ 82593 * 43 ^ d * 73 ^ e * 3 ^ ka * 19 ^ kb * 23 ^ kc := Nat.mul_le_mul h4 h23kp
    rw [hP_reord] at h5; dsimp only [P]; omega
  -- Size bound on q1
  have hq1_le : q1 ≤ 1398 := by
    by_contra h
    have h1 : 1399 ≤ q1 ^ e1 := le_trans (by omega) hq1_pow
    have h2 : 1401 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 1403 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have h4 : 1405 ≤ q4 ^ e4 := le_trans (by omega) hq4_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hp4 := Nat.mul_le_mul hp3 h4
    have hbig : LIMIT ≤ 259259427 * 1399 * 1401 * 1403 * 1405 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT := hn_lt
    omega
  -- Lift q1^e1
  have hndq1 : ¬ q1 ∣ P := ndvd_prefix5_of_gt73 hq1p (by omega)
  have hcov6 : GoodCov (P * q1 ^ e1).divisors (U5 * q1 ^ e1) :=
    goodCov_mul_prime_pow (by positivity) hq1p hndq1 hcov5 (by omega) e1
  have hU6_ge : 17603675228 ≤ U5 * q1 ^ e1 := by
    have := Nat.mul_le_mul hU5_ge (le_trans hq1_lo hq1_pow); omega
  -- Size bound on q2
  have hq2_le : q2 ≤ 3652 := by
    by_contra h
    have h1 : 79 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 3653 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 3655 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have h4 : 3657 ≤ q4 ^ e4 := le_trans (by omega) hq4_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hp4 := Nat.mul_le_mul hp3 h4
    have hbig : LIMIT ≤ 259259427 * 79 * 3653 * 3655 * 3657 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT := hn_lt
    omega
  -- Lift q2^e2
  have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix5_of_gt73 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hcov7 : GoodCov (P * q1 ^ e1 * q2 ^ e2).divisors (U5 * q1 ^ e1 * q2 ^ e2) :=
    goodCov_mul_prime_pow (by positivity) hq2p hndq2 hcov6 (by omega) e2
  have hU7_ge : 1425897693468 ≤ U5 * q1 ^ e1 * q2 ^ e2 := by
    have := Nat.mul_le_mul hU6_ge (le_trans (by omega : 81 ≤ q2) hq2_pow); omega
  -- Size bound on q3
  have hq3_le : q3 ≤ 24550 := by
    by_contra h
    have h1 : 79 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 81 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 24551 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have h4 : 24553 ≤ q4 ^ e4 := le_trans (by omega) hq4_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hp4 := Nat.mul_le_mul hp3 h4
    have hbig : LIMIT ≤ 259259427 * 79 * 81 * 24551 * 24553 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT := hn_lt
    omega
  -- Lift q3^e3
  have hndq3 : ¬ q3 ∣ P * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix5_of_gt73 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hcov8 : GoodCov (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors (U5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    goodCov_mul_prime_pow (by positivity) hq3p hndq3 hcov7 (by omega) e3
  have hU8_ge : 118349508557844 ≤ U5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
    have := Nat.mul_le_mul hU7_ge (le_trans (by omega : 83 ≤ q3) hq3_pow); omega
  -- Size bound on q4
  have hq4_le : q4 ≤ 7262317 := by
    by_contra h
    have h1 : 79 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 81 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 83 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have h4 : 7262318 ≤ q4 ^ e4 := le_trans (by omega) hq4_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hp4 := Nat.mul_le_mul hp3 h4
    have hbig : LIMIT ≤ 259259427 * 79 * 81 * 83 * 7262318 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT := hn_lt
    omega
  -- Lift q4^e4
  have hndq4 : ¬ q4 ∣ P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    ndvd_mul2 hq4p
      (ndvd_mul2 hq4p
        (ndvd_mul2 hq4p (ndvd_prefix5_of_gt73 hq4p (by omega)) (ndvd_pow hq4p hq1p (by omega) e1))
        (ndvd_pow hq4p hq2p (by omega) e2))
      (ndvd_pow hq4p hq3p (by omega) e3)
  have hcov9 : GoodCov (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).divisors
      (U5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    goodCov_mul_prime_pow (by positivity) hq4p hndq4 hcov8 (by omega) e4
  refine ⟨U5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, ?_, hcov9⟩
  have hPU5 : 82593 * U5 = 70988 * P := by
    rw [← hP_reord]; dsimp only [U5]; ring
  calc 82593 * (U5 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)
      = (82593 * U5) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
    _ = (70988 * P) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by rw [hPU5]
    _ = 70988 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring

private lemma delta_in_4d_of_box {a b c d e q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1_lo : 79 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq1_odd : Odd q1) (hq2_odd : Odd q2) (hq3_odd : Odd q3) (hq4_odd : Odd q4)
    (hn_lt : 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e *
        q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hw : (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e *
        q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e *
        q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, x.Deficient) :
    let n := 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e *
        q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4
    ∃ Δ, (Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) ∧ ∑ x ∈ n.divisors, x = 2 * n + Δ := by
  set P := 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e
  set M3 := P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3
  set n := M3 * q4 ^ e4
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hq4_pos : 0 < q4 := by omega
  have hM3_pos : 0 < M3 := by positivity
  have hn_pos : 0 < n := by positivity
  have hAb : 2 * n < ∑ x ∈ n.divisors, x := abundant_lt_sigma hw.1
  have hndq4 : ¬ q4 ∣ M3 :=
    ndvd_mul2 hq4p
      (ndvd_mul2 hq4p
        (ndvd_mul2 hq4p (ndvd_prefix5_of_gt73 hq4p (by omega)) (ndvd_pow hq4p hq1p (by omega) e1))
        (ndvd_pow hq4p hq2p (by omega) e2))
      (ndvd_pow hq4p hq3p (by omega) e3)
  have hsig_n : ∑ x ∈ n.divisors, x = (∑ x ∈ M3.divisors, x) * sigmaPE q4 e4 :=
    sig_mul_pow hq4p hndq4 e4
  have hM3_lt : M3 < n := by
    have hq4g : 1 < q4 ^ e4 := lt_of_lt_of_le (by omega) (le_pow_of_pos q4 he4)
    exact lt_mul_of_one_lt_right hM3_pos hq4g
  have hM3_def : ∑ x ∈ M3.divisors, x < 2 * M3 := def_of_proper hdef (dvd_mul_right M3 _) hM3_lt
  have hsig_bound : (∑ x ∈ n.divisors, x) * (q4 - 1) < 2 * n * q4 := by
    rw [hsig_n]
    have h1 := sigmaPE_mul_sub_lt (p := q4) (by omega) e4
    have h2 : (∑ x ∈ M3.divisors, x) * (sigmaPE q4 e4 * (q4 - 1)) < (2 * M3) * (q4 * q4 ^ e4) :=
      Nat.mul_lt_mul'' hM3_def h1
    calc (∑ x ∈ M3.divisors, x) * sigmaPE q4 e4 * (q4 - 1)
        = (∑ x ∈ M3.divisors, x) * (sigmaPE q4 e4 * (q4 - 1)) := by ring
      _ < 2 * M3 * (q4 * q4 ^ e4) := h2
      _ = 2 * n * q4 := by dsimp only [n]; ring
  set Δ := (∑ x ∈ n.divisors, x) - 2 * n
  have hΔ_lt : 42 * Δ < n := by
    have hq4_85 : 85 ≤ q4 := by omega
    have h1 : Δ * (q4 - 1) < 2 * n := by
      have hsub : (∑ x ∈ n.divisors, x) = 2 * n + Δ := by omega
      rw [hsub] at hsig_bound
      have hmul : (2 * n + Δ) * (q4 - 1) + 2 * n = 2 * n * q4 + Δ * (q4 - 1) := by
        zify [show 1 ≤ q4 by omega]; ring
      omega
    have h2 : 84 * Δ ≤ Δ * (q4 - 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Δ (by omega)
    omega
  have hΔ_lt_n : Δ < n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left Δ (by norm_num : 0 < 42)) hΔ_lt
  rcases goodCov_n_of_box ha hb hc hd he he1 he2 he3 he4 hq1p hq2p hq3p hq4p
    hq1_lo hq12 hq23 hq34 hn_lt with ⟨U, hUeq, hcov⟩
  have hUeq' : 82593 * U = 70988 * n := hUeq
  have hΔ_le_U : Δ ≤ U := by
    have h1 : 82593 * Δ < 82593 * U := by
      calc 82593 * Δ ≤ 70988 * (42 * Δ) := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_right Δ (by norm_num)
        _ < 70988 * n := Nat.mul_lt_mul_of_pos_left hΔ_lt (by norm_num)
        _ = 82593 * U := hUeq'.symm
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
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
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hxdiv, lt_of_le_of_lt hxle hΔ_lt_n⟩
    exact hw.2 (pseudoperfect_of_complement hn_pos hAb hSprop hSsum)
  have hsig_full : ∑ x ∈ n.divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
    have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
      ndvd_mul2 hq2p (ndvd_prefix5_of_gt73 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
    have hndq3 : ¬ q3 ∣ P * q1 ^ e1 * q2 ^ e2 :=
      ndvd_mul2 hq3p
        (ndvd_mul2 hq3p (ndvd_prefix5_of_gt73 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
        (ndvd_pow hq3p hq2p (by omega) e2)
    rw [hsig_n, sig_mul_pow hq3p hndq3 e3, sig_mul_pow hq2p hndq2 e2,
        sig_mul_pow hq1p (ndvd_prefix5_of_gt73 hq1p (by omega)) e1, sig_prefix5]
  have h4_sig : (∑ x ∈ n.divisors, x) % 4 = 0 := by
    have h4 : 4 ∣ ∑ x ∈ n.divisors, x := by
      rw [hsig_full]
      refine ⟨2 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4, by ring⟩
    exact Nat.mod_eq_zero_of_dvd h4
  have hn_odd : Odd n := by
    dsimp only [n, M3, P]
    have o7 : Odd (7 : ℕ) := by decide
    have o3 : Odd (3 ^ a) := Odd.pow (by decide)
    have o19 : Odd (19 ^ b) := Odd.pow (by decide)
    have o23 : Odd (23 ^ c) := Odd.pow (by decide)
    have o43 : Odd (43 ^ d) := Odd.pow (by decide)
    have o73 : Odd (73 ^ e) := Odd.pow (by decide)
    exact ((((((((o7.mul o3).mul o19).mul o23).mul o43).mul o73).mul (Odd.pow hq1_odd)).mul
      (Odd.pow hq2_odd)).mul (Odd.pow hq3_odd)).mul (Odd.pow hq4_odd)
  have h4_Δ : Δ % 4 = 2 := mod4_sub_two_mul_odd h4_sig hn_odd hAb
  have hΔ4 : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 := gap_in_4d hgap h4_Δ
  refine ⟨Δ, hΔ4, ?_⟩
  exact (Nat.add_sub_of_le (le_of_lt hAb)).symm

/- ### 4. Generic 4-tail sound nested refutation of `σ(n) = 2 * n + Δ` (`Δ ∈ {2, 6, 14, 18}`) -/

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
  se % 19 == 0 || se % 23 == 0 || se % 43 == 0 || se % 73 == 0

private lemma badSE_false_of_ndvd {se : ℕ}
    (h19 : ¬ 19 ∣ se) (h23 : ¬ 23 ∣ se) (h43 : ¬ 43 ∣ se) (h73 : ¬ 73 ∣ se) :
    badSE se = false := by
  simp only [badSE, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨fun h => h19 (Nat.dvd_of_mod_eq_zero h), fun h => h23 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h43 (Nat.dvd_of_mod_eq_zero h)⟩, fun h => h73 (Nat.dvd_of_mod_eq_zero h)⟩

private def badS (S : ℕ) : Bool :=
  S % 27 == 0 || S % 21 == 0

private lemma badS_false_of_ndvd {S : ℕ} (h27 : ¬ 27 ∣ S) (h21 : ¬ 21 ∣ S) :
    badS S = false := by
  simp only [badS, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨fun h => h27 (Nat.dvd_of_mod_eq_zero h), fun h => h21 (Nat.dvd_of_mod_eq_zero h)⟩

private def checkQ4_one (Δ q3 M3 S3 : ℕ) : Bool :=
  let D3 := 2 * M3 - S3
  let bad1 :=
    Δ < S3 && (S3 - Δ) % D3 == 0 &&
    (let q4 := (S3 - Δ) / D3
     q3 + 2 ≤ q4 && q4 % 2 == 1 && q4 % 3 != 0 && q4 % 5 != 0 && q4 % 7 != 0 && M3 * q4 < LIMIT)
  let q4b := S3 / D3 + 1
  let bad2 :=
    q3 + 2 ≤ q4b && q4b % 2 == 1 && q4b % 3 != 0 && q4b % 5 != 0 && q4b % 7 != 0 &&
    M3 * q4b * q4b < LIMIT && Δ < S3 && (S3 - Δ) % q4b == 0 &&
    (M3 * q4b * q4b * q4b < LIMIT || S3 * (1 + q4b + q4b * q4b) == 2 * (M3 * q4b * q4b) + Δ)
  !bad1 && !bad2

private lemma checkQ4_one_sound {Δ q3 M3 S3 q4 e4 : ℕ}
    (hq3_lo : 83 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq4p : q4.Prime) (hq4_odd : Odd q4) (he4 : 1 ≤ e4)
    (hΔ_pos : 0 < Δ) (hS3_gt : Δ < S3) (hM3_def : S3 < 2 * M3)
    (hsize : M3 * q4 ^ e4 < LIMIT)
    (hM3q4_def : 2 ≤ e4 → S3 * (q4 + 1) < 2 * (M3 * q4))
    (heq : S3 * sigmaPE q4 e4 = 2 * (M3 * q4 ^ e4) + Δ)
    (hchk : checkQ4_one Δ q3 M3 S3 = true) : False := by
  set D3 := 2 * M3 - S3
  have hD3_pos : 0 < D3 := by omega
  have hq4_odd_mod : q4 % 2 = 1 := by rcases hq4_odd with ⟨k, hk⟩; omega
  have hq4_mod3 : q4 % 3 ≠ 0 := by
    intro h0
    rcases hq4p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hq4_mod5 : q4 % 5 ≠ 0 := by
    intro h0
    rcases hq4p.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hq4_mod7 : q4 % 7 ≠ 0 := by
    intro h0
    rcases hq4p.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  simp only [checkQ4_one, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨hnot1, hnot2⟩
  by_cases he4_1 : e4 = 1
  · subst he4_1
    rw [sigmaPE_one, pow_one] at heq
    have hD3q4 : D3 * q4 = S3 - Δ := by
      have hsum : D3 * q4 + Δ = S3 := by
        have : 2 * M3 = S3 + D3 := by omega
        nlinarith
      omega
    have hmod : (S3 - Δ) % D3 = 0 := by rw [← hD3q4, Nat.mul_mod_right]
    have hdiv : (S3 - Δ) / D3 = q4 := by rw [← hD3q4, Nat.mul_div_right q4 hD3_pos]
    have hsize1 : M3 * q4 < LIMIT := by simpa [pow_one] using hsize
    have hbad1_true :
        (Δ < S3 && (S3 - Δ) % D3 == 0 &&
          (let q4' := (S3 - Δ) / D3
           q3 + 2 ≤ q4' && q4' % 2 == 1 && q4' % 3 != 0 && q4' % 5 != 0 && q4' % 7 != 0 && M3 * q4' < LIMIT)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, hdiv]
      exact ⟨⟨hS3_gt, hmod⟩, ⟨⟨⟨⟨⟨hq34, hq4_odd_mod⟩, hq4_mod3⟩, hq4_mod5⟩, hq4_mod7⟩, hsize1⟩⟩
    exact Bool.false_ne_true (hnot1.symm.trans hbad1_true)
  · have he4_ge2 : 2 ≤ e4 := by omega
    have hdef2 : S3 * (q4 + 1) < 2 * (M3 * q4) := hM3q4_def he4_ge2
    have hlo : S3 < D3 * q4 := by
      have : 2 * M3 = S3 + D3 := by omega
      nlinarith
    have hhi : D3 * q4 < S3 + D3 := by
      have h1 := sigmaPE_mul_sub_lt (p := q4) (by omega) e4
      have h2 : 2 * (M3 * q4 ^ e4) * (q4 - 1) < S3 * (q4 * q4 ^ e4) := by
        calc 2 * (M3 * q4 ^ e4) * (q4 - 1)
            < (2 * (M3 * q4 ^ e4) + Δ) * (q4 - 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = S3 * sigmaPE q4 e4 * (q4 - 1) := by rw [heq]
          _ = S3 * (sigmaPE q4 e4 * (q4 - 1)) := by ring
          _ < S3 * (q4 * q4 ^ e4) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have h3 : 2 * M3 * (q4 - 1) < S3 * q4 := by
        apply Nat.lt_of_mul_lt_mul_right (a := q4 ^ e4)
        calc 2 * M3 * (q4 - 1) * q4 ^ e4 = 2 * (M3 * q4 ^ e4) * (q4 - 1) := by ring
          _ < S3 * (q4 * q4 ^ e4) := h2
          _ = S3 * q4 * q4 ^ e4 := by ring
      have : 2 * M3 = S3 + D3 := by omega
      zify [show 1 ≤ q4 by omega] at h3
      nlinarith
    have hq4_eq : q4 = S3 / D3 + 1 := by
      have hdm := Nat.div_add_mod S3 D3
      have hmlt := Nat.mod_lt S3 hD3_pos
      have h1 : D3 * (S3 / D3) < D3 * q4 := by omega
      have h2 : S3 / D3 < q4 := Nat.lt_of_mul_lt_mul_left h1
      have h3 : D3 * q4 < D3 * (S3 / D3 + 2) := by rw [Nat.mul_add]; omega
      have h4 : q4 < S3 / D3 + 2 := Nat.lt_of_mul_lt_mul_left h3
      omega
    have hsz2 : M3 * q4 * q4 < LIMIT := by
      have hsq : q4 * q4 ≤ q4 ^ e4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) he4_ge2
      have : M3 * (q4 * q4) ≤ M3 * q4 ^ e4 := Nat.mul_le_mul_left M3 hsq
      nlinarith
    have hq4_dvd : (S3 - Δ) % q4 = 0 := by
      have he4_sub : e4 = (e4 - 1) + 1 := by omega
      rw [he4_sub, sigmaPE_succ_eq, pow_succ'] at heq
      have hmul : S3 - Δ = q4 * (2 * M3 * q4 ^ (e4 - 1) - S3 * sigmaPE q4 (e4 - 1)) := by
        zify [show Δ ≤ S3 by omega]
        have h1 : (S3 : ℤ) * (1 + (q4 : ℤ) * (sigmaPE q4 (e4 - 1) : ℤ)) =
            2 * ((M3 : ℤ) * ((q4 : ℤ) * (q4 ^ (e4 - 1) : ℤ))) + (Δ : ℤ) := by exact_mod_cast heq
        have h2 : (S3 : ℤ) - (Δ : ℤ) =
            (q4 : ℤ) * (2 * (M3 : ℤ) * (q4 ^ (e4 - 1) : ℤ) - (S3 : ℤ) * (sigmaPE q4 (e4 - 1) : ℤ)) := by
          linarith
        have hge : S3 * sigmaPE q4 (e4 - 1) ≤ 2 * M3 * q4 ^ (e4 - 1) := by
          have : (0 : ℤ) ≤ (q4 : ℤ) * (2 * (M3 : ℤ) * (q4 ^ (e4 - 1) : ℤ) - (S3 : ℤ) * (sigmaPE q4 (e4 - 1) : ℤ)) := by
            linarith
          have hq4z : (0 : ℤ) < (q4 : ℤ) := by omega
          have hnn := nonneg_of_mul_nonneg_right this hq4z
          exact_mod_cast (show (S3 : ℤ) * (sigmaPE q4 (e4 - 1) : ℤ) ≤ 2 * (M3 : ℤ) * (q4 ^ (e4 - 1) : ℤ) by linarith)
        zify [hge]
        exact h2
      rw [hmul, Nat.mul_mod_right]
    have htail_e4 : M3 * q4 * q4 * q4 < LIMIT ∨ S3 * (1 + q4 + q4 * q4) = 2 * (M3 * q4 * q4) + Δ := by
      by_cases he4_2 : e4 = 2
      · right
        subst he4_2
        have hsq : q4 ^ 2 = q4 * q4 := sq q4
        have hsig2 : sigmaPE q4 2 = 1 + q4 + q4 * q4 := by simp [sigmaPE, sq]
        rw [hsq, hsig2] at heq
        calc S3 * (1 + q4 + q4 * q4) = 2 * (M3 * (q4 * q4)) + Δ := heq
          _ = 2 * (M3 * q4 * q4) + Δ := by ring
      · left
        have he4_ge3 : 3 ≤ e4 := by omega
        have hcb : q4 * q4 * q4 ≤ q4 ^ e4 := by
          have : q4 * q4 * q4 = q4 ^ 3 := by ring
          rw [this]; exact Nat.pow_le_pow_right (by omega) he4_ge3
        have hmul : M3 * (q4 * q4 * q4) ≤ M3 * q4 ^ e4 := Nat.mul_le_mul_left M3 hcb
        have hassoc : M3 * (q4 * q4 * q4) = M3 * q4 * q4 * q4 := by ring
        rw [hassoc] at hmul
        exact lt_of_le_of_lt hmul hsize
    have hbad2_true :
        (let q4b := S3 / D3 + 1
         q3 + 2 ≤ q4b && q4b % 2 == 1 && q4b % 3 != 0 && q4b % 5 != 0 && q4b % 7 != 0 &&
         M3 * q4b * q4b < LIMIT && Δ < S3 && (S3 - Δ) % q4b == 0 &&
         (M3 * q4b * q4b * q4b < LIMIT || S3 * (1 + q4b + q4b * q4b) == 2 * (M3 * q4b * q4b) + Δ)) = true := by
      simp only [← hq4_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨hq34, hq4_odd_mod⟩, hq4_mod3⟩, hq4_mod5⟩, hq4_mod7⟩, hsz2⟩, hS3_gt⟩, hq4_dvd⟩, htail_e4⟩
    exact Bool.false_ne_true (hnot2.symm.trans hbad2_true)

private def checkQ4_4d (q3 M3 S3 : ℕ) : Bool :=
  checkQ4_one 2 q3 M3 S3 && checkQ4_one 6 q3 M3 S3 &&
  checkQ4_one 14 q3 M3 S3 && checkQ4_one 18 q3 M3 S3

private lemma checkQ4_4d_sound {Δ q3 M3 S3 q4 e4 : ℕ}
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hq3_lo : 83 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq4p : q4.Prime) (hq4_odd : Odd q4) (he4 : 1 ≤ e4)
    (hS3_gt : 18 < S3) (hM3_def : S3 < 2 * M3)
    (hsize : M3 * q4 ^ e4 < LIMIT)
    (hM3q4_def : 2 ≤ e4 → S3 * (q4 + 1) < 2 * (M3 * q4))
    (heq : S3 * sigmaPE q4 e4 = 2 * (M3 * q4 ^ e4) + Δ)
    (hchk : checkQ4_4d q3 M3 S3 = true) : False := by
  simp only [checkQ4_4d, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨h2, h6⟩, h14⟩, h18⟩
  rcases hΔ with rfl | rfl | rfl | rfl
  · exact checkQ4_one_sound hq3_lo hq34 hq4p hq4_odd he4 (by omega) (by omega) hM3_def hsize hM3q4_def heq h2
  · exact checkQ4_one_sound hq3_lo hq34 hq4p hq4_odd he4 (by omega) (by omega) hM3_def hsize hM3q4_def heq h6
  · exact checkQ4_one_sound hq3_lo hq34 hq4p hq4_odd he4 (by omega) (by omega) hM3_def hsize hM3q4_def heq h14
  · exact checkQ4_one_sound hq3_lo hq34 hq4p hq4_odd he4 (by omega) (by omega) hM3_def hsize hM3q4_def heq h18

private def checkExpModS (p rp : ℕ) (cont : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, S, pe, se => decide (LIMIT ≤ P * pe * rp) || decide (2 * (P * pe) ≤ S * se)
  | fuel + 1, P, S, pe, se =>
      if LIMIT ≤ P * pe * rp then true
      else if 2 * (P * pe) ≤ S * se then true
      else
        (badSE se || badS (S * se) || cont (P * pe) (S * se)) &&
        checkExpModS p rp cont fuel P S (pe * p) (se + pe * p)

private lemma checkExpModS_sound {p rp : ℕ} {cont : ℕ → ℕ → Bool} {Bad : ℕ → ℕ → Prop}
    (hp : 2 ≤ p)
    (hcont : ∀ P' S', cont P' S' = true → Bad P' S')
    {fuel P S k : ℕ}
    (hchk : checkExpModS p rp cont fuel P S (p ^ k) (sigmaPE p k) = true) :
    ∀ e, k ≤ e → P * p ^ e * rp < LIMIT → S * sigmaPE p e < 2 * (P * p ^ e) →
      badSE (sigmaPE p e) = false → badS (S * sigmaPE p e) = false →
      Bad (P * p ^ e) (S * sigmaPE p e) := by
  induction fuel generalizing k with
  | zero =>
    intro e hke hsz hdef _ _
    simp only [checkExpModS, Bool.or_eq_true, decide_eq_true_eq] at hchk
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
    intro e hke hsz hdef hnd hndS
    simp only [checkExpModS] at hchk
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
          · exact absurd (hndS.symm.trans hbadS) Bool.false_ne_true
          · exact hcont _ _ hc
        · have hpe : p ^ k * p = p ^ (k + 1) := by rw [pow_succ]
          rw [hpe] at hnext
          have hnext' : checkExpModS p rp cont fuel P S (p ^ (k + 1)) (sigmaPE p (k + 1)) = true := by
            simpa [sigmaPE] using hnext
          exact ih hnext' e (by omega) hsz hdef hnd hndS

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


private def checkQ3Inner (M2 S2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, q3 =>
      (badQ q3 ||
        decide (LIMIT ≤ M2 * q3 * (q3 + 2)) ||
        checkExpModS q3 (q3 + 2) (checkQ4_4d q3) 4 M2 S2 q3 (1 + q3)) &&
      checkQ3Inner M2 S2 k (q3 + 2)

private lemma checkQ3Inner_sound {M2 S2 k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkQ3Inner M2 S2 k qStart = true) :
    ∀ q3, qStart ≤ q3 → q3 < qStart + 2 * k → q3 % 2 = 1 →
      (badQ q3 ||
        decide (LIMIT ≤ M2 * q3 * (q3 + 2)) ||
        checkExpModS q3 (q3 + 2) (checkQ4_4d q3) 4 M2 S2 q3 (1 + q3)) = true := by
  induction k generalizing qStart with
  | zero => intro q3 h1 h2; omega
  | succ k ih =>
    intro q3 hlo hhi hodd
    simp only [checkQ3Inner, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hchk.1
    · exact ih (by omega) hchk.2 q3 (by omega) (by omega) hodd

private def checkQ3Blocks (M2 S2 : ℕ) : ℕ → ℕ → Bool
  | 0, q3 =>
      let D2 := 2 * M2 - S2
      decide (LIMIT ≤ M2 * q3 * (q3 + 2)) || decide (2 * S2 * q3 + 2 * M2 ≤ D2 * q3 * q3)
  | b + 1, q3 =>
      let D2 := 2 * M2 - S2
      if LIMIT ≤ M2 * q3 * (q3 + 2) then true
      else if 2 * S2 * q3 + 2 * M2 ≤ D2 * q3 * q3 then true
      else checkQ3Inner M2 S2 32 q3 && checkQ3Blocks M2 S2 b (q3 + 64)

private lemma checkQ3Blocks_sound {Δ M2 S2 b qStart : ℕ}
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hS_gt : 18 < S2) (hS_lt : S2 < 2 * M2)
    (hqS_odd : qStart % 2 = 1) (hqS_lo : S2 < (2 * M2 - S2) * qStart)
    (hchk : checkQ3Blocks M2 S2 b qStart = true) :
    ∀ q3 e3 q4 e4, qStart ≤ q3 → 83 ≤ q3 → q3 + 2 ≤ q4 →
      q3.Prime → q4.Prime → Odd q3 → Odd q4 → 1 ≤ e3 → 1 ≤ e4 →
      M2 * q3 ^ e3 * q4 ^ e4 < LIMIT →
      S2 * sigmaPE q3 e3 < 2 * (M2 * q3 ^ e3) →
      (2 ≤ e4 → S2 * sigmaPE q3 e3 * (q4 + 1) < 2 * (M2 * q3 ^ e3 * q4)) →
      badSE (sigmaPE q3 e3) = false → badS (S2 * sigmaPE q3 e3) = false →
      S2 * sigmaPE q3 e3 * sigmaPE q4 e4 = 2 * (M2 * q3 ^ e3 * q4 ^ e4) + Δ →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q3 e3 q4 e4 hle _ hq34 _ _ _ _ he3 he4 hsz _ _ _ _ heq
    simp only [checkQ3Blocks, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have h1 : qStart ≤ q3 ^ e3 := le_trans hle (le_pow_of_pos q3 he3)
      have h2 : qStart + 2 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have : M2 * qStart * (qStart + 2) ≤ M2 * q3 ^ e3 * q4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M2 h1) h2
      omega
    · have hab_n : 2 * (M2 * q3 ^ e3 * q4 ^ e4) < S2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
        rcases hΔ with rfl | rfl | rfl | rfl <;> omega
      have hab_q3 : (2 * M2 - S2) * q3 * q3 < 2 * S2 * q3 + 2 * M2 :=
        q2_abund_ineq hS_lt (by omega) hq34 hab_n
      have hmono := q2_stop_mono hqS_lo hle hab
      omega
  | succ b ih =>
    intro q3 e3 q4 e4 hle h83 hq34 hq3p hq4p hq3o hq4o he3 he4 hsz hdef3 hdef4 h3nd h3ndS heq
    simp only [checkQ3Blocks] at hchk
    by_cases hlim : LIMIT ≤ M2 * qStart * (qStart + 2)
    · have h1 : qStart ≤ q3 ^ e3 := le_trans hle (le_pow_of_pos q3 he3)
      have h2 : qStart + 2 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have : M2 * qStart * (qStart + 2) ≤ M2 * q3 ^ e3 * q4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M2 h1) h2
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : 2 * S2 * qStart + 2 * M2 ≤ (2 * M2 - S2) * qStart * qStart
      · have hab_n : 2 * (M2 * q3 ^ e3 * q4 ^ e4) < S2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
          rcases hΔ with rfl | rfl | rfl | rfl <;> omega
        have hab_q3 : (2 * M2 - S2) * q3 * q3 < 2 * S2 * q3 + 2 * M2 :=
          q2_abund_ineq hS_lt (by omega) hq34 hab_n
        have hmono := q2_stop_mono hqS_lo hle hab
        omega
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hblk, hnext⟩
        by_cases hin : q3 < qStart + 64
        · have hq3_odd_mod : q3 % 2 = 1 := by rcases hq3o with ⟨k, hk⟩; omega
          have hstep := checkQ3Inner_sound hqS_odd hblk q3 hle (by omega) hq3_odd_mod
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
          have hbq : badQ q3 = false := badQ_false_of_prime hq3p (by omega)
          have hsz_q3 : M2 * q3 * (q3 + 2) < LIMIT := by
            have h1 : q3 ≤ q3 ^ e3 := le_pow_of_pos q3 he3
            have h2 : q3 + 2 ≤ q4 ^ e4 := le_trans hq34 (le_pow_of_pos q4 he4)
            have : M2 * q3 * (q3 + 2) ≤ M2 * q3 ^ e3 * q4 ^ e4 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left M2 h1) h2
            omega
          have hce : checkExpModS q3 (q3 + 2) (checkQ4_4d q3) 4 M2 S2 (q3 ^ 1) (sigmaPE q3 1) = true := by
            rcases hstep with (h | h) | h
            · exact absurd (hbq.symm.trans h) Bool.false_ne_true
            · omega
            · simpa [pow_one, sigmaPE_one, Nat.add_comm] using h
          have hsz_e3 : M2 * q3 ^ e3 * (q3 + 2) < LIMIT := by
            have h2 : q3 + 2 ≤ q4 ^ e4 := le_trans hq34 (le_pow_of_pos q4 he4)
            have : M2 * q3 ^ e3 * (q3 + 2) ≤ M2 * q3 ^ e3 * q4 ^ e4 :=
              Nat.mul_le_mul_left _ h2
            omega
          have hBad : ∀ M3 S3, checkQ4_4d q3 M3 S3 = true →
              (M3 = M2 * q3 ^ e3 ∧ S3 = S2 * sigmaPE q3 e3 → False) := by
            intro M3 S3 hcq ⟨hM, hS⟩
            subst hM; subst hS
            have hS3_gt : 18 < S2 * sigmaPE q3 e3 := by
              have := sigmaPE_pos q3 e3; nlinarith
            exact checkQ4_4d_sound hΔ h83 hq34 hq4p hq4o he4 hS3_gt hdef3 hsz hdef4 heq hcq
          exact checkExpModS_sound (p := q3) (rp := q3 + 2) (by omega) hBad hce e3 he3
            hsz_e3 hdef3 h3nd h3ndS ⟨rfl, rfl⟩
        · have hlo2 : S2 < (2 * M2 - S2) * (qStart + 64) := by
            have := Nat.mul_le_mul_left (2 * M2 - S2) (by omega : qStart ≤ qStart + 64)
            omega
          exact ih (by omega) hlo2 hnext q3 e3 q4 e4 (by omega) h83 hq34 hq3p hq4p hq3o hq4o
            he3 he4 hsz hdef3 hdef4 h3nd h3ndS heq

private def checkTailQ3 (q2 M2 S2 : ℕ) : Bool :=
  if LIMIT ≤ M2 * (q2 + 2) * (q2 + 4) then true
  else if 2 * M2 ≤ S2 then true
  else
    let D2 := 2 * M2 - S2
    let q0 := max (q2 + 2) (S2 / D2 + 1)
    let qStart := if q0 % 2 == 0 then q0 + 1 else q0
    checkQ3Blocks M2 S2 16 qStart

private lemma checkTailQ3_sound {Δ q2 M2 S2 q3 e3 q4 e4 : ℕ}
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hS_gt : 18 < S2) (hS_lt : S2 < 2 * M2)
    (hq2_lo : 81 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq3p : q3.Prime) (hq4p : q4.Prime) (hq3o : Odd q3) (hq4o : Odd q4)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hsz : M2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hdef_q3 : S2 * (q3 + 1) < 2 * (M2 * q3))
    (hdef3 : S2 * sigmaPE q3 e3 < 2 * (M2 * q3 ^ e3))
    (hdef4 : 2 ≤ e4 → S2 * sigmaPE q3 e3 * (q4 + 1) < 2 * (M2 * q3 ^ e3 * q4))
    (h3nd : badSE (sigmaPE q3 e3) = false) (h3ndS : badS (S2 * sigmaPE q3 e3) = false)
    (heq : S2 * sigmaPE q3 e3 * sigmaPE q4 e4 = 2 * (M2 * q3 ^ e3 * q4 ^ e4) + Δ)
    (hchk : checkTailQ3 q2 M2 S2 = true) : False := by
  simp only [checkTailQ3] at hchk
  by_cases hlim : LIMIT ≤ M2 * (q2 + 2) * (q2 + 4)
  · have h1 : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (le_pow_of_pos q3 he3)
    have h2 : q2 + 4 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
    have : M2 * (q2 + 2) * (q2 + 4) ≤ M2 * q3 ^ e3 * q4 ^ e4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M2 h1) h2
    omega
  · rw [if_neg hlim, if_neg (by omega : ¬ 2 * M2 ≤ S2)] at hchk
    set D2 := 2 * M2 - S2
    have hD2_pos : 0 < D2 := by omega
    set q0 := max (q2 + 2) (S2 / D2 + 1)
    set qStart := if q0 % 2 == 0 then q0 + 1 else q0
    have hq3_gt_SD : S2 / D2 + 1 ≤ q3 := by
      have hSq3 : S2 < D2 * q3 := by
        have : 2 * M2 = S2 + D2 := by omega
        nlinarith
      have hdm := Nat.div_add_mod S2 D2
      have h1 : D2 * (S2 / D2) < D2 * q3 := by omega
      have h2 : S2 / D2 < q3 := Nat.lt_of_mul_lt_mul_left h1
      omega
    have hq0_le : q0 ≤ q3 := max_le hq23 hq3_gt_SD
    have hq3_odd_mod : q3 % 2 = 1 := by rcases hq3o with ⟨k, hk⟩; omega
    have hqStart_le : qStart ≤ q3 := by
      dsimp only [qStart]; split_ifs with h
      · simp only [beq_iff_eq] at h; omega
      · omega
    have hqStart_odd : qStart % 2 = 1 := by
      dsimp only [qStart]; split_ifs with h
      · simp only [beq_iff_eq] at h; omega
      · simp only [beq_iff_eq] at h; omega
    have hqStart_lo : S2 < D2 * qStart := by
      have h1 : S2 / D2 + 1 ≤ qStart := by
        have : S2 / D2 + 1 ≤ q0 := le_max_right _ _
        dsimp only [qStart]; split_ifs <;> omega
      have hdm := Nat.div_add_mod S2 D2
      have hmlt := Nat.mod_lt S2 hD2_pos
      have h2 := Nat.mul_le_mul_left D2 h1
      rw [Nat.mul_add, mul_one] at h2
      omega
    exact checkQ3Blocks_sound hΔ hS_gt hS_lt hqStart_odd hqStart_lo hchk
      q3 e3 q4 e4 hqStart_le (by omega) hq34 hq3p hq4p hq3o hq4o he3 he4 hsz
      hdef3 hdef4 h3nd h3ndS heq

private def checkQ2Inner (M1 S1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, q2 =>
      (badQ q2 ||
        decide (LIMIT ≤ M1 * q2 * (q2 + 2) * (q2 + 4)) ||
        checkExpModS q2 ((q2 + 2) * (q2 + 4)) (checkTailQ3 q2) 4 M1 S1 q2 (1 + q2)) &&
      checkQ2Inner M1 S1 k (q2 + 2)

private lemma checkQ2Inner_sound {M1 S1 k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkQ2Inner M1 S1 k qStart = true) :
    ∀ q2, qStart ≤ q2 → q2 < qStart + 2 * k → q2 % 2 = 1 →
      (badQ q2 ||
        decide (LIMIT ≤ M1 * q2 * (q2 + 2) * (q2 + 4)) ||
        checkExpModS q2 ((q2 + 2) * (q2 + 4)) (checkTailQ3 q2) 4 M1 S1 q2 (1 + q2)) = true := by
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
      decide (LIMIT ≤ M1 * q2 * (q2 + 2) * (q2 + 4)) ||
      decide (S1 * q2 * (q2 + 2) * (q2 + 4) ≤ 2 * M1 * (q2 - 1) * (q2 + 1) * (q2 + 3))
  | b + 1, q2 =>
      if LIMIT ≤ M1 * q2 * (q2 + 2) * (q2 + 4) then true
      else if S1 * q2 * (q2 + 2) * (q2 + 4) ≤ 2 * M1 * (q2 - 1) * (q2 + 1) * (q2 + 3) then true
      else checkQ2Inner M1 S1 8 q2 && checkQ2Blocks M1 S1 b (q2 + 16)

private lemma checkQ2Blocks_sound {Δ M1 S1 b qStart : ℕ}
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hS_gt : 18 < S1) (hqS_odd : qStart % 2 = 1) (hqS_ge : 2 ≤ qStart)
    (hchk : checkQ2Blocks M1 S1 b qStart = true) :
    ∀ q2 e2 q3 e3 q4 e4, qStart ≤ q2 → 81 ≤ q2 → q2 + 2 ≤ q3 → q3 + 2 ≤ q4 →
      q2.Prime → q3.Prime → q4.Prime → Odd q2 → Odd q3 → Odd q4 →
      1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 →
      M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT →
      S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2) →
      S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3) →
      S1 * sigmaPE q2 e2 * sigmaPE q3 e3 < 2 * (M1 * q2 ^ e2 * q3 ^ e3) →
      (2 ≤ e4 → S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) < 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4)) →
      badSE (sigmaPE q2 e2) = false → badS (S1 * sigmaPE q2 e2) = false →
      badSE (sigmaPE q3 e3) = false → badS (S1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false →
      S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 =
        2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) + Δ →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q2 e2 q3 e3 q4 e4 hle _ hq23 hq34 _ _ _ _ _ _ he2 he3 he4 hsz _ _ _ _ _ _ _ _ heq
    simp only [checkQ2Blocks, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have h1 : qStart ≤ q2 ^ e2 := le_trans hle (le_pow_of_pos q2 he2)
      have h2 : qStart + 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have h3 : qStart + 4 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have hp1 := Nat.mul_le_mul_left M1 h1
      have hp2 := Nat.mul_le_mul hp1 h2
      have hp3 := Nat.mul_le_mul hp2 h3
      omega
    · have hAb : 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
          S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
        rcases hΔ with rfl | rfl | rfl | rfl <;> omega
      exact q1_stop_3_contra (by omega) hqS_ge hle hq23 hq34 hab hAb
  | succ b ih =>
    intro q2 e2 q3 e3 q4 e4 hle h81 hq23 hq34 hq2p hq3p hq4p hq2o hq3o hq4o
      he2 he3 he4 hsz hdef2 hdef_q3 hdef3 hdef4 h2nd h2ndS h3nd h3ndS heq
    simp only [checkQ2Blocks] at hchk
    by_cases hlim : LIMIT ≤ M1 * qStart * (qStart + 2) * (qStart + 4)
    · have h1 : qStart ≤ q2 ^ e2 := le_trans hle (le_pow_of_pos q2 he2)
      have h2 : qStart + 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have h3 : qStart + 4 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have hp1 := Nat.mul_le_mul_left M1 h1
      have hp2 := Nat.mul_le_mul hp1 h2
      have hp3 := Nat.mul_le_mul hp2 h3
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : S1 * qStart * (qStart + 2) * (qStart + 4) ≤
          2 * M1 * (qStart - 1) * (qStart + 1) * (qStart + 3)
      · have hAb : 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
            S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
          rcases hΔ with rfl | rfl | rfl | rfl <;> omega
        exact q1_stop_3_contra (by omega) hqS_ge hle hq23 hq34 hab hAb
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hblk, hnext⟩
        by_cases hin : q2 < qStart + 16
        · have hq2_odd_mod : q2 % 2 = 1 := by rcases hq2o with ⟨k, hk⟩; omega
          have hstep := checkQ2Inner_sound hqS_odd hblk q2 hle (by omega) hq2_odd_mod
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
          have hbq : badQ q2 = false := badQ_false_of_prime hq2p (by omega)
          have hsz_q2 : M1 * q2 * (q2 + 2) * (q2 + 4) < LIMIT := by
            have h1 : q2 ≤ q2 ^ e2 := le_pow_of_pos q2 he2
            have h2 : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (le_pow_of_pos q3 he3)
            have h3 : q2 + 4 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
            have hp1 := Nat.mul_le_mul_left M1 h1
            have hp2 := Nat.mul_le_mul hp1 h2
            have hp3 := Nat.mul_le_mul hp2 h3
            omega
          have hce : checkExpModS q2 ((q2 + 2) * (q2 + 4)) (checkTailQ3 q2) 4 M1 S1 (q2 ^ 1) (sigmaPE q2 1) = true := by
            rcases hstep with (h | h) | h
            · exact absurd (hbq.symm.trans h) Bool.false_ne_true
            · omega
            · simpa [pow_one, sigmaPE_one, Nat.add_comm] using h
          have hsz_e2 : M1 * q2 ^ e2 * ((q2 + 2) * (q2 + 4)) < LIMIT := by
            have h2 : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (le_pow_of_pos q3 he3)
            have h3 : q2 + 4 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
            have h23 : (q2 + 2) * (q2 + 4) ≤ q3 ^ e3 * q4 ^ e4 := Nat.mul_le_mul h2 h3
            have hmul := Nat.mul_le_mul_left (M1 * q2 ^ e2) h23
            have hassoc : M1 * q2 ^ e2 * (q3 ^ e3 * q4 ^ e4) = M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
            exact lt_of_le_of_lt (hassoc ▸ hmul) hsz
          have hBad : ∀ M2 S2, checkTailQ3 q2 M2 S2 = true →
              (M2 = M1 * q2 ^ e2 ∧ S2 = S1 * sigmaPE q2 e2 → False) := by
            intro M2 S2 hct ⟨hM, hS⟩
            subst hM; subst hS
            have hS2_gt : 18 < S1 * sigmaPE q2 e2 := by
              have := sigmaPE_pos q2 e2; nlinarith
            exact checkTailQ3_sound hΔ hS2_gt hdef2 h81 hq23 hq34 hq3p hq4p hq3o hq4o he3 he4
              hsz hdef_q3 hdef3 hdef4 h3nd h3ndS heq hct
          exact checkExpModS_sound (p := q2) (rp := (q2 + 2) * (q2 + 4)) (by omega) hBad hce e2 he2
            hsz_e2 hdef2 h2nd h2ndS ⟨rfl, rfl⟩
        · exact ih (by omega) (by omega) hnext q2 e2 q3 e3 q4 e4 (by omega) h81 hq23 hq34
            hq2p hq3p hq4p hq2o hq3o hq4o he2 he3 he4 hsz hdef2 hdef_q3 hdef3 hdef4
            h2nd h2ndS h3nd h3ndS heq

private def checkTailQ2 (q1 M1 S1 : ℕ) : Bool :=
  if LIMIT ≤ M1 * (q1 + 2) * (q1 + 4) * (q1 + 6) then true
  else if 2 * M1 ≤ S1 then true
  else
    let D1 := 2 * M1 - S1
    let q0 := max (q1 + 2) (S1 / D1 + 1)
    let qStart := if q0 % 2 == 0 then q0 + 1 else q0
    checkQ2Blocks M1 S1 16 qStart

private lemma checkTailQ2_sound {Δ q1 M1 S1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hS_gt : 18 < S1) (hS_lt : S1 < 2 * M1)
    (hq1_lo : 79 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq2o : Odd q2) (hq3o : Odd q3) (hq4o : Odd q4)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hsz : M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hdef_q2 : S1 * (q2 + 1) < 2 * (M1 * q2))
    (hdef2 : S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2))
    (hdef_q3 : S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3))
    (hdef3 : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 < 2 * (M1 * q2 ^ e2 * q3 ^ e3))
    (hdef4 : 2 ≤ e4 → S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) < 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4))
    (h2nd : badSE (sigmaPE q2 e2) = false) (h2ndS : badS (S1 * sigmaPE q2 e2) = false)
    (h3nd : badSE (sigmaPE q3 e3) = false) (h3ndS : badS (S1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false)
    (heq : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 =
      2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) + Δ)
    (hchk : checkTailQ2 q1 M1 S1 = true) : False := by
  simp only [checkTailQ2] at hchk
  by_cases hlim : LIMIT ≤ M1 * (q1 + 2) * (q1 + 4) * (q1 + 6)
  · have h1 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
    have h2 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have h3 : q1 + 6 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
    have : M1 * (q1 + 2) * (q1 + 4) * (q1 + 6) ≤ M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2) h3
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
    have hqStart_ge2 : 2 ≤ qStart := by
      have : q1 + 2 ≤ q0 := le_max_left _ _
      dsimp only [qStart]; split_ifs <;> omega
    exact checkQ2Blocks_sound hΔ hS_gt hqStart_odd hqStart_ge2 hchk
      q2 e2 q3 e3 q4 e4 hqStart_le (by omega) hq23 hq34 hq2p hq3p hq4p hq2o hq3o hq4o
      he2 he3 he4 hsz hdef2 hdef_q3 hdef3 hdef4 h2nd h2ndS h3nd h3ndS heq

private lemma q1_stop_4_contra {P S qCap q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hS_pos : 0 < S) (hqCap_lo : 2 ≤ qCap)
    (hq1_ge : qCap ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hcap : S * qCap * (qCap + 2) * (qCap + 4) * (qCap + 6) ≤
      2 * P * (qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5))
    (hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) : False := by
  have hb1 := sigmaPE_bound_step (p := qCap) (q := q1) (e := e1) hqCap_lo hq1_ge
  have hb2 := sigmaPE_bound_step (p := qCap + 2) (q := q2) (e := e2) (by omega) (by omega)
  have hb3 := sigmaPE_bound_step (p := qCap + 4) (q := q3) (e := e3) (by omega) (by omega)
  have hb4 := sigmaPE_bound_step (p := qCap + 6) (q := q4) (e := e4) (by omega) (by omega)
  rw [show qCap + 2 - 1 = qCap + 1 by omega] at hb2
  rw [show qCap + 4 - 1 = qCap + 3 by omega] at hb3
  rw [show qCap + 6 - 1 = qCap + 5 by omega] at hb4
  have hprod12 := Nat.mul_lt_mul'' hb1 hb2
  have hprod123 := Nat.mul_lt_mul'' hprod12 hb3
  have hprod1234 := Nat.mul_lt_mul'' hprod123 hb4
  have hmul : S * ((sigmaPE q1 e1 * (qCap - 1)) * (sigmaPE q2 e2 * (qCap + 1)) *
        (sigmaPE q3 e3 * (qCap + 3)) * (sigmaPE q4 e4 * (qCap + 5))) <
      S * ((qCap * q1 ^ e1) * ((qCap + 2) * q2 ^ e2) *
        ((qCap + 4) * q3 ^ e3) * ((qCap + 6) * q4 ^ e4)) :=
    Nat.mul_lt_mul_of_pos_left hprod1234 hS_pos
  have hpos_den : 0 < (qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hlt_rhs : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) *
        ((qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5)) <
      (S * qCap * (qCap + 2) * (qCap + 4) * (qCap + 6)) *
        (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    calc 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) *
            ((qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5))
        < (S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) *
            ((qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5)) :=
          Nat.mul_lt_mul_of_pos_right hAb hpos_den
      _ = S * ((sigmaPE q1 e1 * (qCap - 1)) * (sigmaPE q2 e2 * (qCap + 1)) *
            (sigmaPE q3 e3 * (qCap + 3)) * (sigmaPE q4 e4 * (qCap + 5))) := by ring
      _ < S * ((qCap * q1 ^ e1) * ((qCap + 2) * q2 ^ e2) *
            ((qCap + 4) * q3 ^ e3) * ((qCap + 6) * q4 ^ e4)) := hmul
      _ = (S * qCap * (qCap + 2) * (qCap + 4) * (qCap + 6)) *
            (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
  have hle_rhs : (S * qCap * (qCap + 2) * (qCap + 4) * (qCap + 6)) *
        (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) ≤
      2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) *
        ((qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5)) := by
    have := Nat.mul_le_mul_right (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) hcap
    calc (S * qCap * (qCap + 2) * (qCap + 4) * (qCap + 6)) *
            (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)
        ≤ (2 * P * (qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5)) *
            (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := this
      _ = 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) *
            ((qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5)) := by ring
  omega

private def checkQ1Inner (P S : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, q1 =>
      (badQ q1 ||
        decide (LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6)) ||
        checkExpModS q1 ((q1 + 2) * (q1 + 4) * (q1 + 6)) (checkTailQ2 q1) 4 P S q1 (1 + q1)) &&
      checkQ1Inner P S k (q1 + 2)

private lemma checkQ1Inner_sound {P S k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkQ1Inner P S k qStart = true) :
    ∀ q1, qStart ≤ q1 → q1 < qStart + 2 * k → q1 % 2 = 1 →
      (badQ q1 ||
        decide (LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6)) ||
        checkExpModS q1 ((q1 + 2) * (q1 + 4) * (q1 + 6)) (checkTailQ2 q1) 4 P S q1 (1 + q1)) = true := by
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
      decide (LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6)) ||
      decide (S * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) ≤
        2 * P * (q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5))
  | b + 1, q1 =>
      if LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) then true
      else if S * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) ≤
          2 * P * (q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5) then true
      else checkQ1Inner P S 8 q1 && checkQ1Blocks P S b (q1 + 16)

private lemma checkQ1Blocks_sound {Δ P S b qStart : ℕ}
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hS_gt : 18 < S) (hqS_odd : qStart % 2 = 1) (hqS_ge : 2 ≤ qStart)
    (hchk : checkQ1Blocks P S b qStart = true) :
    ∀ q1 e1 q2 e2 q3 e3 q4 e4, qStart ≤ q1 → 79 ≤ q1 → q1 + 2 ≤ q2 → q2 + 2 ≤ q3 → q3 + 2 ≤ q4 →
      q1.Prime → q2.Prime → q3.Prime → q4.Prime → Odd q1 → Odd q2 → Odd q3 → Odd q4 →
      1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 →
      P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT →
      S * sigmaPE q1 e1 < 2 * (P * q1 ^ e1) →
      S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 < 2 * (P * q1 ^ e1 * q2 ^ e2) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) →
      (2 ≤ e4 → S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) <
        2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4)) →
      badSE (sigmaPE q1 e1) = false → badS (S * sigmaPE q1 e1) = false →
      badSE (sigmaPE q2 e2) = false → badS (S * sigmaPE q1 e1 * sigmaPE q2 e2) = false →
      badSE (sigmaPE q3 e3) = false → badS (S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 =
        2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) + Δ →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q1 e1 q2 e2 q3 e3 q4 e4 hle _ hq12 hq23 hq34 _ _ _ _ _ _ _ _ he1 he2 he3 he4 hsz
      _ _ _ _ _ _ _ _ _ _ _ _ heq
    simp only [checkQ1Blocks, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have h1 : qStart ≤ q1 ^ e1 := le_trans hle (le_pow_of_pos q1 he1)
      have h2 : qStart + 2 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      have h3 : qStart + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have h4 : qStart + 6 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have hp1 := Nat.mul_le_mul_left P h1
      have hp2 := Nat.mul_le_mul hp1 h2
      have hp3 := Nat.mul_le_mul hp2 h3
      have hp4 := Nat.mul_le_mul hp3 h4
      omega
    · have hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
          S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
        rcases hΔ with rfl | rfl | rfl | rfl <;> omega
      exact q1_stop_4_contra (by omega) hqS_ge hle hq12 hq23 hq34 hab hAb
  | succ b ih =>
    intro q1 e1 q2 e2 q3 e3 q4 e4 hle h79 hq12 hq23 hq34 hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o
      he1 he2 he3 he4 hsz hdef1 hdef_q2 hdef2 hdef_q3 hdef3 hdef4 h1nd h1ndS h2nd h2ndS h3nd h3ndS heq
    simp only [checkQ1Blocks] at hchk
    by_cases hlim : LIMIT ≤ P * qStart * (qStart + 2) * (qStart + 4) * (qStart + 6)
    · have h1 : qStart ≤ q1 ^ e1 := le_trans hle (le_pow_of_pos q1 he1)
      have h2 : qStart + 2 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      have h3 : qStart + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have h4 : qStart + 6 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have hp1 := Nat.mul_le_mul_left P h1
      have hp2 := Nat.mul_le_mul hp1 h2
      have hp3 := Nat.mul_le_mul hp2 h3
      have hp4 := Nat.mul_le_mul hp3 h4
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : S * qStart * (qStart + 2) * (qStart + 4) * (qStart + 6) ≤
          2 * P * (qStart - 1) * (qStart + 1) * (qStart + 3) * (qStart + 5)
      · have hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
            S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
          rcases hΔ with rfl | rfl | rfl | rfl <;> omega
        exact q1_stop_4_contra (by omega) hqS_ge hle hq12 hq23 hq34 hab hAb
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hblk, hnext⟩
        by_cases hin : q1 < qStart + 16
        · have hq1_odd_mod : q1 % 2 = 1 := by rcases hq1o with ⟨k, hk⟩; omega
          have hstep := checkQ1Inner_sound hqS_odd hblk q1 hle (by omega) hq1_odd_mod
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
          have hbq : badQ q1 = false := badQ_false_of_prime hq1p (by omega)
          have hsz_q1 : P * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) < LIMIT := by
            have h1 : q1 ≤ q1 ^ e1 := le_pow_of_pos q1 he1
            have h2 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
            have h3 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
            have h4 : q1 + 6 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
            have hp1 := Nat.mul_le_mul_left P h1
            have hp2 := Nat.mul_le_mul hp1 h2
            have hp3 := Nat.mul_le_mul hp2 h3
            have hp4 := Nat.mul_le_mul hp3 h4
            omega
          have hce : checkExpModS q1 ((q1 + 2) * (q1 + 4) * (q1 + 6)) (checkTailQ2 q1) 4 P S (q1 ^ 1) (sigmaPE q1 1) = true := by
            rcases hstep with (h | h) | h
            · exact absurd (hbq.symm.trans h) Bool.false_ne_true
            · omega
            · simpa [pow_one, sigmaPE_one, Nat.add_comm] using h
          have hsz_e1 : P * q1 ^ e1 * ((q1 + 2) * (q1 + 4) * (q1 + 6)) < LIMIT := by
            have h2 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
            have h3 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
            have h4 : q1 + 6 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
            have h234 : (q1 + 2) * (q1 + 4) * (q1 + 6) ≤ q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
              Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4
            have hmul := Nat.mul_le_mul_left (P * q1 ^ e1) h234
            have hassoc : P * q1 ^ e1 * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
                P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
            exact lt_of_le_of_lt (hassoc ▸ hmul) hsz
          have hBad : ∀ M1 S1, checkTailQ2 q1 M1 S1 = true →
              (M1 = P * q1 ^ e1 ∧ S1 = S * sigmaPE q1 e1 → False) := by
            intro M1 S1 hct ⟨hM, hS⟩
            subst hM; subst hS
            have hS1_gt : 18 < S * sigmaPE q1 e1 := by
              have := sigmaPE_pos q1 e1; nlinarith
            exact checkTailQ2_sound hΔ hS1_gt hdef1 h79 hq12 hq23 hq34 hq2p hq3p hq4p
              hq2o hq3o hq4o he2 he3 he4 hsz hdef_q2 hdef2 hdef_q3 hdef3 hdef4
              h2nd h2ndS h3nd h3ndS heq hct
          exact checkExpModS_sound (p := q1) (rp := (q1 + 2) * (q1 + 4) * (q1 + 6)) (by omega)
            hBad hce e1 he1 hsz_e1 hdef1 h1nd h1ndS ⟨rfl, rfl⟩
        · exact ih (by omega) (by omega) hnext q1 e1 q2 e2 q3 e3 q4 e4 (by omega) h79 hq12 hq23 hq34
            hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o he1 he2 he3 he4 hsz
            hdef1 hdef_q2 hdef2 hdef_q3 hdef3 hdef4 h1nd h1ndS h2nd h2ndS h3nd h3ndS heq

/- ### 5. Six balanced `decide +kernel` shards and assembly -/

private abbrev TAIL_MIN : ℕ := 45144945
private abbrev RP_E : ℕ := 45144945
private abbrev RP_D : ℕ := 73 * RP_E
private abbrev RP_C : ℕ := 43 * RP_D
private abbrev RP_B : ℕ := 23 * RP_C
private abbrev RP_A : ℕ := 19 * RP_B

private def chkE (P S : ℕ) : Bool :=
  checkExpModS 73 RP_E (fun P1 S1 => checkQ1Blocks P1 S1 8 79) 5 P S 73 74

private def chkD (P S : ℕ) : Bool :=
  checkExpModS 43 RP_D chkE 5 P S 43 44

private def chkC (P S : ℕ) : Bool :=
  checkExpModS 23 RP_C chkD 6 P S 23 24

private def chkB (P S : ℕ) : Bool :=
  checkExpModS 19 RP_B chkC 6 P S 19 20

private lemma cert_a3 : chkB (7 * 3 ^ 3) (8 * sigmaPE 3 3) = true := by decide +kernel
private lemma cert_a4 : chkB (7 * 3 ^ 4) (8 * sigmaPE 3 4) = true := by decide +kernel
private lemma cert_a5 : chkB (7 * 3 ^ 5) (8 * sigmaPE 3 5) = true := by decide +kernel
private lemma cert_a6 : chkB (7 * 3 ^ 6) (8 * sigmaPE 3 6) = true := by decide +kernel
private lemma cert_a7 : chkB (7 * 3 ^ 7) (8 * sigmaPE 3 7) = true := by decide +kernel
private lemma cert_a8p :
    checkExpModS 3 RP_A chkB 10 7 8 (3 ^ 8) (sigmaPE 3 8) = true := by decide +kernel

private lemma sigma5_gt18 {a b c d e : ℕ} (ha : 3 ≤ a) :
    18 < 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e := by
  have ha1 : 40 ≤ sigmaPE 3 a := by
    have := sigmaPE_ratio_mono (p := 3) (by norm_num) ha
    have h1 : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have h40 : sigmaPE 3 3 = 40 := by decide
    have h27 : (3 : ℕ) ^ 3 = 27 := by norm_num
    rw [h27] at h1
    rw [h40, h27] at this
    nlinarith
  have hb1 := sigmaPE_pos 19 b
  have hc1 := sigmaPE_pos 23 c
  have hd1 := sigmaPE_pos 43 d
  have he1 := sigmaPE_pos 73 e
  have h1 : 0 < sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e := by positivity
  calc 18 < 8 * 40 := by norm_num
    _ ≤ 8 * sigmaPE 3 a := Nat.mul_le_mul_left 8 ha1
    _ ≤ (8 * sigmaPE 3 a) * (sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e) :=
      Nat.le_mul_of_pos_right _ h1
    _ = 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e := by ring

private lemma mul_rp_lt {M p e r L : ℕ} (he : 1 ≤ e) (h : M * p ^ e * r < L) :
    M * (p * r) < L :=
  lt_of_le_of_lt
    (calc M * (p * r) ≤ M * (p ^ e * r) :=
            Nat.mul_le_mul_left M (Nat.mul_le_mul_right r (le_pow_of_pos p he))
      _ = M * p ^ e * r := (mul_assoc M (p ^ e) r).symm)
    h

private lemma dispatch_certs {Δ a b c d e q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1_lo : 79 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3) (hq4o : Odd q4)
    (hn_lt : 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e *
        q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hsz_a : 7 * 3 ^ a * RP_A < LIMIT)
    (hsz_b : 7 * 3 ^ a * 19 ^ b * RP_B < LIMIT)
    (hsz_c : 7 * 3 ^ a * 19 ^ b * 23 ^ c * RP_C < LIMIT)
    (hsz_d : 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * RP_D < LIMIT)
    (hsz_e : 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * RP_E < LIMIT)
    (hdef_a : 8 * sigmaPE 3 a < 2 * (7 * 3 ^ a))
    (hdef_b : 8 * sigmaPE 3 a * sigmaPE 19 b < 2 * (7 * 3 ^ a * 19 ^ b))
    (hdef_c : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c < 2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c))
    (hdef_d : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d))
    (hdef_e : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e))
    (hdef_M1 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e * sigmaPE q1 e1 <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1))
    (hdef_M1q2 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * (q2 + 1) <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2))
    (hdef_M2 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2))
    (hdef_M2q3 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3))
    (hdef_M3 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3))
    (hdef_M3q4 : 2 ≤ e4 →
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4))
    (hnd_a : badSE (sigmaPE 3 a) = false) (hndS_a : badS (8 * sigmaPE 3 a) = false)
    (hnd_b : badSE (sigmaPE 19 b) = false) (hndS_b : badS (8 * sigmaPE 3 a * sigmaPE 19 b) = false)
    (hnd_c : badSE (sigmaPE 23 c) = false) (hndS_c : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c) = false)
    (hnd_d : badSE (sigmaPE 43 d) = false) (hndS_d : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d) = false)
    (hnd_e : badSE (sigmaPE 73 e) = false) (hndS_e : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e) = false)
    (hnd_1 : badSE (sigmaPE q1 e1) = false) (hndS_1 : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e * sigmaPE q1 e1) = false)
    (hnd_2 : badSE (sigmaPE q2 e2) = false) (hndS_2 : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e * sigmaPE q1 e1 * sigmaPE q2 e2) = false)
    (hnd_3 : badSE (sigmaPE q3 e3) = false) (hndS_3 : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false)
    (hdelta : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 =
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e *
        q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) + Δ) :
    False := by
  have hBad_e : ∀ Pe Se, checkQ1Blocks Pe Se 8 79 = true →
      (Pe = 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e ∧
       Se = 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e → False) := by
    intro Pe Se hq ⟨hP, hS⟩
    subst hP; subst hS
    exact checkQ1Blocks_sound hΔ (sigma5_gt18 ha) (by norm_num) (by norm_num) hq
      q1 e1 q2 e2 q3 e3 q4 e4 hq1_lo hq1_lo hq12 hq23 hq34 hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o
      he1 he2 he3 he4 hn_lt hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hdef_M3 hdef_M3q4
      hnd_1 hndS_1 hnd_2 hndS_2 hnd_3 hndS_3 hdelta
  have hBad_d : ∀ Pd Sd, chkE Pd Sd = true →
      (Pd = 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d ∧
       Sd = 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d → False) := by
    intro Pd Sd hce ⟨hP, hS⟩
    have hce' : checkExpModS 73 RP_E (fun P1 S1 => checkQ1Blocks P1 S1 8 79) 5 Pd Sd (73 ^ 1) (sigmaPE 73 1) = true := by
      simpa [chkE, pow_one, sigmaPE_one] using hce
    subst hP; subst hS
    exact checkExpModS_sound (p := 73) (rp := RP_E) (by norm_num) hBad_e hce' e he hsz_e hdef_e hnd_e hndS_e ⟨rfl, rfl⟩
  have hBad_c : ∀ Pc Sc, chkD Pc Sc = true →
      (Pc = 7 * 3 ^ a * 19 ^ b * 23 ^ c ∧
       Sc = 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c → False) := by
    intro Pc Sc hcd ⟨hP, hS⟩
    have hcd' : checkExpModS 43 RP_D chkE 5 Pc Sc (43 ^ 1) (sigmaPE 43 1) = true := by
      simpa [chkD, pow_one, sigmaPE_one] using hcd
    subst hP; subst hS
    exact checkExpModS_sound (p := 43) (rp := RP_D) (by norm_num) hBad_d hcd' d hd hsz_d hdef_d hnd_d hndS_d ⟨rfl, rfl⟩
  have hBad_b : ∀ Pb Sb, chkC Pb Sb = true →
      (Pb = 7 * 3 ^ a * 19 ^ b ∧
       Sb = 8 * sigmaPE 3 a * sigmaPE 19 b → False) := by
    intro Pb Sb hcc ⟨hP, hS⟩
    have hcc' : checkExpModS 23 RP_C chkD 6 Pb Sb (23 ^ 1) (sigmaPE 23 1) = true := by
      simpa [chkC, pow_one, sigmaPE_one] using hcc
    subst hP; subst hS
    exact checkExpModS_sound (p := 23) (rp := RP_C) (by norm_num) hBad_c hcc' c hc hsz_c hdef_c hnd_c hndS_c ⟨rfl, rfl⟩
  have hBad_a : ∀ Pa Sa, chkB Pa Sa = true →
      (Pa = 7 * 3 ^ a ∧ Sa = 8 * sigmaPE 3 a → False) := by
    intro Pa Sa hcb ⟨hP, hS⟩
    have hcb' : checkExpModS 19 RP_B chkC 6 Pa Sa (19 ^ 1) (sigmaPE 19 1) = true := by
      simpa [chkB, pow_one, sigmaPE_one] using hcb
    subst hP; subst hS
    exact checkExpModS_sound (p := 19) (rp := RP_B) (by norm_num) hBad_b hcb' b hb hsz_b hdef_b hnd_b hndS_b ⟨rfl, rfl⟩
  by_cases ha3 : a = 3
  · subst ha3; exact hBad_a _ _ cert_a3 ⟨rfl, rfl⟩
  · by_cases ha4 : a = 4
    · subst ha4; exact hBad_a _ _ cert_a4 ⟨rfl, rfl⟩
    · by_cases ha5 : a = 5
      · subst ha5; exact hBad_a _ _ cert_a5 ⟨rfl, rfl⟩
      · by_cases ha6 : a = 6
        · subst ha6; exact hBad_a _ _ cert_a6 ⟨rfl, rfl⟩
        · by_cases ha7 : a = 7
          · subst ha7; exact hBad_a _ _ cert_a7 ⟨rfl, rfl⟩
          · exact checkExpModS_sound (p := 3) (rp := RP_A) (by norm_num) hBad_a cert_a8p a (by omega)
              hsz_a hdef_a hnd_a hndS_a ⟨rfl, rfl⟩

private lemma close_box {a b c d e q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1_lo : 79 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3) (hq4o : Odd q4)
    (hn_lt : 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e *
        q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hw : (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e *
        q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e *
        q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, x.Deficient) : False := by
  rcases delta_in_4d_of_box ha hb hc hd he he1 he2 he3 he4 hq1p hq2p hq3p hq4p
    hq1_lo hq12 hq23 hq34 hq1o hq2o hq3o hq4o hn_lt hw hdef with ⟨Δ, hΔ, hdelta⟩
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hq4_pos : 0 < q4 := by omega
  have hnd3 : ¬ 3 ∣ 7 := by norm_num
  have hnd19 : ¬ 19 ∣ 7 * 3 ^ a :=
    ndvd_mul2 prime_19 (by norm_num) (ndvd_pow prime_19 prime_3 (by norm_num) a)
  have hnd23 : ¬ 23 ∣ 7 * 3 ^ a * 19 ^ b :=
    ndvd_mul2 prime_23
      (ndvd_mul2 prime_23 (by norm_num) (ndvd_pow prime_23 prime_3 (by norm_num) a))
      (ndvd_pow prime_23 prime_19 (by norm_num) b)
  have hnd43 : ¬ 43 ∣ 7 * 3 ^ a * 19 ^ b * 23 ^ c :=
    ndvd_mul2 prime_43
      (ndvd_mul2 prime_43
        (ndvd_mul2 prime_43 (by norm_num) (ndvd_pow prime_43 prime_3 (by norm_num) a))
        (ndvd_pow prime_43 prime_19 (by norm_num) b))
      (ndvd_pow prime_43 prime_23 (by norm_num) c)
  have hndq1 : ¬ q1 ∣ 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e :=
    ndvd_prefix5_of_gt73 hq1p (by omega)
  have hndq2 : ¬ q2 ∣ 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix5_of_gt73 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hndq3 : ¬ q3 ∣ 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix5_of_gt73 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hndq4 : ¬ q4 ∣ 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    ndvd_mul2 hq4p
      (ndvd_mul2 hq4p
        (ndvd_mul2 hq4p (ndvd_prefix5_of_gt73 hq4p (by omega)) (ndvd_pow hq4p hq1p (by omega) e1))
        (ndvd_pow hq4p hq2p (by omega) e2))
      (ndvd_pow hq4p hq3p (by omega) e3)
  have hsig_a : ∑ x ∈ (7 * 3 ^ a).divisors, x = 8 * sigmaPE 3 a := by
    rw [sig_mul_pow prime_3 hnd3 a, sig_7]
  have hsig_b : ∑ x ∈ (7 * 3 ^ a * 19 ^ b).divisors, x = 8 * sigmaPE 3 a * sigmaPE 19 b := by
    rw [sig_mul_pow prime_19 hnd19 b, hsig_a]
  have hsig_c : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c := by
    rw [sig_mul_pow prime_23 hnd23 c, hsig_b]
  have hsig_d : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d := by
    rw [sig_mul_pow prime_43 hnd43 d, hsig_c]
  have hsig_e : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e := sig_prefix5
  have hsig_M1 : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e * sigmaPE q1 e1 := by
    rw [sig_mul_pow hq1p hndq1 e1, hsig_e]
  have hsig_M2 : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 := by
    rw [sig_mul_pow hq2p hndq2 e2, hsig_M1]
  have hsig_M3 : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    rw [sig_mul_pow hq3p hndq3 e3, hsig_M2]
  have hsig_n : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).divisors, x =
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
    rw [sig_mul_pow hq4p hndq4 e4, hsig_M3]
  rw [hsig_n] at hdelta
  -- None of {19, 23, 43, 73, 27, 21} divides σ(n) = 2n + Δ
  have hΔ_ndvd : ∀ m, 19 ≤ m → ¬ m ∣ Δ := by
    intro m hm hdvd
    rcases hΔ with rfl | rfl | rfl | rfl <;>
    · have := Nat.le_of_dvd (by norm_num) hdvd; omega
  have ha3_eq : 3 ^ a = 27 * 3 ^ (a - 3) := by
    have : a = 3 + (a - 3) := by omega
    rw [this, pow_add]; norm_num
  have hb_eq : 19 ^ b = 19 * 19 ^ (b - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  have hc_eq : 23 ^ c = 23 * 23 ^ (c - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hc, pow_succ']
  have hd_eq : 43 ^ d = 43 * 43 ^ (d - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have he_eq : 73 ^ e = 73 * 73 ^ (e - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  set S_all := 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4
  have hnd_19_all : ¬ 19 ∣ S_all := fun hdiv => hΔ_ndvd 19 (by norm_num)
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right ⟨7 * 3 ^ a * 19 ^ (b - 1) * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by rw [hb_eq]; ring⟩ 2)).mp (hdelta ▸ hdiv))
  have hnd_23_all : ¬ 23 ∣ S_all := fun hdiv => hΔ_ndvd 23 (by norm_num)
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right ⟨7 * 3 ^ a * 19 ^ b * 23 ^ (c - 1) * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by rw [hc_eq]; ring⟩ 2)).mp (hdelta ▸ hdiv))
  have hnd_43_all : ¬ 43 ∣ S_all := fun hdiv => hΔ_ndvd 43 (by norm_num)
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right ⟨7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ (d - 1) * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by rw [hd_eq]; ring⟩ 2)).mp (hdelta ▸ hdiv))
  have hnd_73_all : ¬ 73 ∣ S_all := fun hdiv => hΔ_ndvd 73 (by norm_num)
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right ⟨7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ (e - 1) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by rw [he_eq]; ring⟩ 2)).mp (hdelta ▸ hdiv))
  have hnd_27_all : ¬ 27 ∣ S_all := fun hdiv => hΔ_ndvd 27 (by norm_num)
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right ⟨7 * 3 ^ (a - 3) * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by rw [ha3_eq]; ring⟩ 2)).mp (hdelta ▸ hdiv))
  have hnd_21_all : ¬ 21 ∣ S_all := fun hdiv => hΔ_ndvd 21 (by norm_num)
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right ⟨9 * 3 ^ (a - 3) * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by rw [ha3_eq]; ring⟩ 2)).mp (hdelta ▸ hdiv))
  have hbadSE_f : ∀ x, x ∣ S_all → badSE x = false := fun x hx =>
    badSE_false_of_ndvd (fun h => hnd_19_all (dvd_trans h hx)) (fun h => hnd_23_all (dvd_trans h hx))
      (fun h => hnd_43_all (dvd_trans h hx)) (fun h => hnd_73_all (dvd_trans h hx))
  have hbadS_f : ∀ x, x ∣ S_all → badS x = false := fun x hx =>
    badS_false_of_ndvd (fun h => hnd_27_all (dvd_trans h hx)) (fun h => hnd_21_all (dvd_trans h hx))
  have hnd_a : badSE (sigmaPE 3 a) = false := hbadSE_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _) _) _)
  have hnd_b : badSE (sigmaPE 19 b) = false := hbadSE_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _) _)
  have hnd_c : badSE (sigmaPE 23 c) = false := hbadSE_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _)
  have hnd_d : badSE (sigmaPE 43 d) = false := hbadSE_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _)
  have hnd_e : badSE (sigmaPE 73 e) = false := hbadSE_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
  have hnd_1 : badSE (sigmaPE q1 e1) = false := hbadSE_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have hnd_2 : badSE (sigmaPE q2 e2) = false := hbadSE_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hnd_3 : badSE (sigmaPE q3 e3) = false := hbadSE_f _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hndS_a : badS (8 * sigmaPE 3 a) = false := hbadS_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _) _) _)
  have hndS_b : badS (8 * sigmaPE 3 a * sigmaPE 19 b) = false := hbadS_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _) _)
  have hndS_c : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c) = false := hbadS_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _)
  have hndS_d : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d) = false := hbadS_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _)
  have hndS_e : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e) = false := hbadS_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have hndS_1 : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e * sigmaPE q1 e1) = false := hbadS_f _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have hndS_2 : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e * sigmaPE q1 e1 * sigmaPE q2 e2) = false := hbadS_f _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hndS_3 : badS (8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3) = false := hbadS_f _ (dvd_mul_right _ _)
  -- Proper-divisor deficiencies at every prefix level
  have h19g : 2 ≤ 19 ^ b := le_trans (by norm_num) (le_pow_of_pos 19 hb)
  have h23g : 2 ≤ 23 ^ c := le_trans (by norm_num) (le_pow_of_pos 23 hc)
  have h43g : 2 ≤ 43 ^ d := le_trans (by norm_num) (le_pow_of_pos 43 hd)
  have h73g : 2 ≤ 73 ^ e := le_trans (by norm_num) (le_pow_of_pos 73 he)
  have hq4g : 2 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
  have hdef_a : 8 * sigmaPE 3 a < 2 * (7 * 3 ^ a) := by
    rw [← hsig_a]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h19g (by positivity : 0 < 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by ring)
  have hdef_b : 8 * sigmaPE 3 a * sigmaPE 19 b < 2 * (7 * 3 ^ a * 19 ^ b) := by
    rw [← hsig_b]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h23g (by positivity : 0 < 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by ring)
  have hdef_c : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c < 2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c) := by
    rw [← hsig_c]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h43g (by positivity : 0 < 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by ring)
  have hdef_d : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d) := by
    rw [← hsig_d]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h73g (by positivity : 0 < q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by ring)
  have hdef_e : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e) := by
    rw [← hsig_e]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_M1 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e * sigmaPE q1 e1 <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1) := by
    rw [← hsig_M1]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_M1q2 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * (q2 + 1) <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2) := by
    have hsig_M1q2 : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2).divisors, x =
        8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e * sigmaPE q1 e1 * (q2 + 1) := by
      have := sig_mul_pow hq2p hndq2 1
      rw [hsig_M1, show q2 ^ 1 = q2 from pow_one q2, sigmaPE_one] at this; exact this
    rw [← hsig_M1q2]
    have hp2 : q2 ^ e2 = q2 * q2 ^ (e2 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he2, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q2 ^ (e2 - 1) * q3 ^ e3)) (by rw [hp2]; ring)
  have hdef_M2 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2) := by
    rw [← hsig_M2]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q3 ^ e3)) (by ring)
  have hdef_M2q3 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3) := by
    have hsig_M2q3 : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3).divisors, x =
        8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
          sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) := by
      have := sig_mul_pow hq3p hndq3 1
      rw [hsig_M2, show q3 ^ 1 = q3 from pow_one q3, sigmaPE_one] at this; exact this
    rw [← hsig_M2q3]
    have hp3 : q3 ^ e3 = q3 * q3 ^ (e3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he3, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q3 ^ (e3 - 1))) (by rw [hp3]; ring)
  have hdef_M3 : 8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by
    rw [← hsig_M3]
    exact def_of_mul_factor hdef (by positivity) (by omega : 1 < q4 ^ e4) rfl
  have hdef_M3q4 : 2 ≤ e4 →
      8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) <
      2 * (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4) := by
    intro he4_ge2
    have hsig_M3q4 : ∑ x ∈ (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4).divisors, x =
        8 * sigmaPE 3 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 43 d * sigmaPE 73 e *
          sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) := by
      have := sig_mul_pow hq4p hndq4 1
      rw [hsig_M3, show q4 ^ 1 = q4 from pow_one q4, sigmaPE_one] at this; exact this
    rw [← hsig_M3q4]
    have hp4 : q4 ^ e4 = q4 * q4 ^ (e4 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he4, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (lt_of_lt_of_le (by omega) (le_pow_of_pos q4 (show 1 ≤ e4 - 1 by omega))) (by rw [hp4]; ring)
  -- Size lower bounds for nested checkExpModS calls
  have htail_ge : TAIL_MIN ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
    have h1 : 79 ≤ q1 ^ e1 := le_trans hq1_lo (le_pow_of_pos q1 he1)
    have h2 : 81 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
    have h3 : 83 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have h4 : 85 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
    have hp1 := Nat.mul_le_mul h1 h2
    have hp2 := Nat.mul_le_mul hp1 h3
    have hp3 := Nat.mul_le_mul hp2 h4
    dsimp only [TAIL_MIN]; omega
  have hsz_e : 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * RP_E < LIMIT := by
    have hmul := Nat.mul_le_mul_left (7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e) htail_ge
    have hassoc : 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
        7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * 73 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
    exact lt_of_le_of_lt (hassoc ▸ hmul) hn_lt
  have hsz_d : 7 * 3 ^ a * 19 ^ b * 23 ^ c * 43 ^ d * RP_D < LIMIT := mul_rp_lt he hsz_e
  have hsz_c : 7 * 3 ^ a * 19 ^ b * 23 ^ c * RP_C < LIMIT := mul_rp_lt hd hsz_d
  have hsz_b : 7 * 3 ^ a * 19 ^ b * RP_B < LIMIT := mul_rp_lt hc hsz_c
  have hsz_a : 7 * 3 ^ a * RP_A < LIMIT := mul_rp_lt hb hsz_b
  exact dispatch_certs hΔ ha hb hc hd he he1 he2 he3 he4 hq1p hq2p hq3p hq4p
    hq1_lo hq12 hq23 hq34 hq1o hq2o hq3o hq4o
    hn_lt hsz_a hsz_b hsz_c hsz_d hsz_e hdef_a hdef_b hdef_c hdef_d hdef_e
    hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hdef_M3 hdef_M3q4
    hnd_a hndS_a hnd_b hndS_b hnd_c hndS_c hnd_d hndS_d hnd_e hndS_e
    hnd_1 hndS_1 hnd_2 hndS_2 hnd_3 hndS_3 hdelta

private lemma h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro xs ys ⟨hxs, hys, hylen⟩ _
  dsimp only
  intro hn_lt hw hdef
  rcases xs with _ | ⟨x3, _ | ⟨x7, _ | ⟨x19, _ | ⟨x23, _ | ⟨x43, _ | ⟨x73, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hxs; done)
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  rcases hxs with ⟨⟨_, h3eq, ha, _⟩, ⟨_, h7eq, _, h7fix⟩, ⟨_, h19eq, hb, _⟩,
    ⟨_, h23eq, hc, _⟩, ⟨_, h43eq, hd, _⟩, ⟨_, h73eq, he, _⟩⟩
  rcases ys with _ | ⟨y1, ys1⟩; · simp at hylen
  rcases ys1 with _ | ⟨y2, ys2⟩; · simp at hylen
  rcases ys2 with _ | ⟨y3, ys3⟩; · simp at hylen
  rcases ys3 with _ | ⟨y4, ys4⟩; · simp at hylen
  rcases ys4 with _ | ⟨_, _⟩; swap; · simp at hylen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_75, _, hq1p, hq1o, he1, hq12, _, hq2p, hq2o, he2, hq23, _, hq3p, hq3o, he3, hq34, _, hq4p, hq4o, he4, _⟩
  have hq1_79 : 79 ≤ y1.1 := by
    have h75 : y1.1 ≠ 75 := by intro h; rw [h] at hq1p; exact absurd hq1p (by norm_num)
    have h77 : y1.1 ≠ 77 := by intro h; rw [h] at hq1p; exact absurd hq1p (by norm_num)
    rcases hq1o with ⟨k, hk⟩
    omega
  have h7e : x7.2 = 1 := (h7fix trivial).symm
  have hn_eq :
      (([x3, x7, x19, x23, x43, x73] ++ [y1, y2, y3, y4]).map fun (p, e) => p ^ e).prod =
        7 * 3 ^ x3.2 * 19 ^ x19.2 * 23 ^ x23.2 * 43 ^ x43.2 * 73 ^ x73.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← h3eq, ← h7eq, ← h19eq,
      ← h23eq, ← h43eq, ← h73eq, h7e]
    ring
  rw [hn_eq] at hn_lt hw hdef
  exact close_box ha hb hc hd he he1 he2 he3 he4 hq1p hq2p hq3p hq4p
    hq1_79 hq12 hq23 hq34 hq1o hq2o hq3o hq4o hn_lt hw hdef

end Erdos470Cutoff75H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  Erdos470Cutoff75H2.h2_proof
