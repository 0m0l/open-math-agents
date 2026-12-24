import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction blob 527b3637fbeacbceac2a1fadea28be28c290f296;
-- adapts the audited 19425 = 525·37 GoodCov interval-lifting framework and 4-tail
-- exact-excess refutation (Δ ∈ {2, 14}) from @bdolan02's accepted cutoff 165 H4,
-- cutoff 159 H4, and cutoff 309 H4 proofs.

/-!
# Closure of `[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(71,1,false)]`, Cutoff 73, 4 Tails (`n < 10^21`)

Proves `H2`: no primitive abundant odd weird number `n < 10^21` has prime factorization
`525 · 37^a · 71^b · q₁^e₁ · q₂^e₂ · q₃^e₃ · q₄^e₄` with `a, b, e₁, e₂, e₃, e₄ ≥ 1`,
and odd primes `73 ≤ q₁ < q₂ < q₃ < q₄`.

1. **Abundance upper bound:** `79 ≤ q₄` and deficiency of `n / q₄^e₄` give `39 · Δ < n`,
   where `Δ = σ(n) - 2n`.
2. **Unified `GoodCov` divisor-sum lifting from `19425 = 525 · 37`:**
   - Certifies `GoodCov (19425).divisors 18253` with gaps `{2, 14, 17}`.
   - Lifts `37^(a-1)` (`res37_cover` on `525`, `B = 54`) and coprime prime powers
     `71^b, q₁^e₁, q₂^e₂, q₃^e₃, q₄^e₄` (`19p + 16 ≤ U`) to `GoodCov n.divisors Uₙ` with
     `19425 · Uₙ = 18253 · n > 19425 · Δ`, forcing `isGap Δ = true`.
3. **Two-value excess set `Δ ∈ {2, 14}` and modular exclusions:**
   - `32 ∣ 992 = σ(525) ∣ σ(n)` and `Odd n` give `Δ % 4 = 2`, isolating `Δ ∈ {2, 14}`.
   - Since `3, 5, 37, 71 ∣ n` and none divides `2` or `14`, none divides any `sigmaPE p k` (`badSE`),
     while `7 ∣ S₃ → Δ = 14`.
4. **Balanced 9-shard 4-tail refutation (`b = 1` pruned directly by `3 ∣ σ(71^1) = 72`):**
   - Nested `checkExpMod` over `37, 71, q₁, q₂, q₃` with `q1_stop_4_contra`, `q1_stop_3_contra`,
     `checkTailQ3`, and O(1) `checkQ4_all`, verified via nine balanced pure `decide +kernel` shards
     (`cert_12_a..g`, `cert_a1_b3p`, `cert_a2p`; `7,862` `checkQ4_all` calls total, zero hits).
-/

namespace Erdos470Cutoff73H2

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

/- ### 2. Subset-sum coverage `GoodCov` from `19425 = 525 * 37` and lifting -/

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private def isGap (s : ℕ) : Bool :=
  s == 2 || s == 14 || s == 17

private lemma isGap_false_of_ge18 {s : ℕ} (hs : 18 ≤ s) : isGap s = false := by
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

private def seed7List : List ℕ := [1, 3, 5, 7, 15, 21, 25]

private def extra16List : List ℕ := [35, 37, 75, 105, 111, 175, 185, 259, 525, 555, 777, 925, 1295, 2775, 3885, 6475]

private lemma seed7_goodCov : GoodCov seed7List.toFinset 59 := by
  have hchk : (List.range 60).all
      (fun s => isGap s || canMake seed7List s) = true := by
    decide +kernel
  have hnd : seed7List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 60 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hU : 59 ≤ U) (hd_not : d ∉ D) (hd_le : d ≤ U - 17) :
    GoodCov (insert d D) (U + d) := by
  intro s hs hgap
  by_cases hsU : s ≤ U
  · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · have ht_lo : 18 ≤ s - d := by omega
    have ht_hi : s - d ≤ U := by omega
    rcases hcov (s - d) ht_hi (isGap_false_of_ge18 ht_lo) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 17) && checkInsertChain (u + d) ds

private lemma goodCov_chain {D : Finset ℕ} {U : ℕ} {ds : List ℕ}
    (hcov : GoodCov D U) (hU : 59 ≤ U) (hnd : ds.Nodup)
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

private lemma base19425_goodCov : GoodCov (19425 : ℕ).divisors 18253 := by
  have hchk : checkInsertChain 59 extra16List = true := by decide
  have hnd : extra16List.Nodup := by decide
  have hdisj : ∀ d ∈ extra16List, d ∉ seed7List.toFinset := by decide
  have hsum : 59 + extra16List.sum = 18253 := by decide
  have hcov := goodCov_chain seed7_goodCov (le_refl 59) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed7List.toFinset ∪ extra16List.toFinset ⊆ (19425 : ℕ).divisors := by
    have hall : (seed7List ++ extra16List).all (fun d => decide (19425 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed7List ++ extra16List := by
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
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U) (hstep : 19 * p + 16 ≤ U) (e : ℕ) :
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
    · set t := 18 + (s - 18) % p
      have hmod_lt : (s - 18) % p < p := Nat.mod_lt _ hppos
      have ht1 : 18 ≤ t := by omega
      have ht2 : t ≤ U := by omega
      have hsub_ge : 18 * p ≤ s - t := by omega
      have hq_lo : 18 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
      have hq_hi : (s - t) / p ≤ U * p ^ e := by
        apply Nat.div_le_of_le_mul
        have : p * (U * p ^ e) = U * p ^ (e + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + p * ((s - t) / p) = s := by
        have h1 : (s - t) % p = 0 := by
          have : s - t = (s - 18) - (s - 18) % p := by omega
          rw [this]
          have hdiv := Nat.div_add_mod (s - 18) p
          have : (s - 18) - (s - 18) % p = p * ((s - 18) / p) := by omega
          rw [this, Nat.mul_mod_right]
        have h2 := Nat.div_add_mod (s - t) p
        omega
      have htSum := hcov t ht2 (isGap_false_of_ge18 ht1)
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge18 hq_lo)
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

private lemma goodCov_mul_res_pow {m r U p B : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hr_dvd : r ∣ m) (hnd : ¬ p ∣ r)
    (hres : ∀ j < p, ∃ s ≤ B, s % p = j ∧ HasSum r.divisors s)
    (hcov : GoodCov m.divisors U) (hstep : 18 * p + B ≤ U) (e : ℕ) :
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
      have hsub_ge : 18 * p ≤ s - t := by omega
      have hq_lo : 18 ≤ (s - t) / p := (Nat.le_div_iff_mul_le hppos).mpr hsub_ge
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
      have hqSum := ih ((s - t) / p) hq_hi (isGap_false_of_ge18 hq_lo)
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




private def res37Tbl : List (List ℕ) :=
  [[], [1], [3, 15, 21], [3], [1, 3], [5], [1, 5], [7], [3, 5], [1, 3, 5], [3, 7], [1, 3, 7], [5, 7], [1, 5, 7], [3, 5, 7, 15, 21], [3, 5, 7], [1, 3, 5, 7], [3, 5, 21, 25], [3, 15], [1, 3, 15], [5, 15], [1, 5, 15], [7, 15], [3, 5, 15], [1, 3, 5, 15], [3, 7, 15], [1, 3, 7, 15], [5, 7, 15], [1, 5, 7, 15], [3, 5, 21], [3, 5, 7, 15], [1, 3, 5, 7, 15], [1, 3, 7, 21], [5, 7, 21], [1, 5, 7, 21], [3, 7, 25], [3, 5, 7, 21]]

private lemma res37_cover :
    ∀ j < 37, ∃ s ≤ 54, s % 37 = j ∧ HasSum (525 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 525 37 54 res37Tbl = true)

/- ### 3. Prime facts, divisor-sum formula, and reduction to `Δ ∈ {2, 14}` -/

private lemma prime_3 : (3 : ℕ).Prime := by norm_num
private lemma prime_5 : (5 : ℕ).Prime := by norm_num
private lemma prime_7 : (7 : ℕ).Prime := by norm_num
private lemma prime_37 : (37 : ℕ).Prime := by norm_num
private lemma prime_43 : (43 : ℕ).Prime := by norm_num
private lemma prime_71 : (71 : ℕ).Prime := by norm_num

private lemma sig_525 : ∑ d ∈ (525 : ℕ).divisors, d = 992 := by decide

private lemma ndvd_525_of_gt7 {p : ℕ} (hp : p.Prime) (hgt : 7 < p) : ¬ p ∣ 525 := by
  have h525 : (525 : ℕ) = 3 * 5 ^ 2 * 7 := by norm_num
  rw [h525]
  exact ndvd_mul2 hp
    (ndvd_mul2 hp (by simpa using ndvd_pow hp prime_3 (by omega) 1) (ndvd_pow hp prime_5 (by omega) 2))
    (by simpa using ndvd_pow hp prime_7 (by omega) 1)

private lemma sig_prefix2 {a b : ℕ} :
    ∑ x ∈ (525 * 37 ^ a * 71 ^ b).divisors, x =
      992 * sigmaPE 37 a * sigmaPE 71 b := by
  have h37 : ¬ 37 ∣ 525 := ndvd_525_of_gt7 prime_37 (by omega)
  have h71 : ¬ 71 ∣ 525 * 37 ^ a :=
    ndvd_mul2 prime_71 (ndvd_525_of_gt7 prime_71 (by omega)) (ndvd_pow prime_71 prime_37 (by omega) a)
  rw [sig_mul_pow prime_71 h71 b, sig_mul_pow prime_37 h37 a, sig_525]

private lemma ndvd_prefix2_of_gt71 {a b q : ℕ} (hq : q.Prime) (hgt : 71 < q) :
    ¬ q ∣ 525 * 37 ^ a * 71 ^ b :=
  ndvd_mul2 hq
    (ndvd_mul2 hq (ndvd_525_of_gt7 hq (by omega)) (ndvd_pow hq prime_37 (by omega) a))
    (ndvd_pow hq prime_71 (by omega) b)

private lemma mod4_sub_two_mul_odd {s n : ℕ} (hs : s % 4 = 0) (hn : Odd n) (hlt : 2 * n < s) :
    (s - 2 * n) % 4 = 2 := by
  rcases hn with ⟨k, rfl⟩
  omega

private lemma gap_mod4_eq_2 {Δ : ℕ} (hgap : isGap Δ = true) (h4 : Δ % 4 = 2) :
    Δ = 2 ∨ Δ = 14 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with (h | h) | h <;> omega

private lemma goodCov_n_of_box {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1_lo : 73 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hn_lt : 525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT) :
    ∃ U, 19425 * U = 18253 * (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) ∧
      GoodCov (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).divisors U := by
  have ha_eq : 37 ^ a = 37 * 37 ^ (a - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
  have hM1_eq : 525 * 37 ^ a = 19425 * 37 ^ (a - 1) := by rw [ha_eq]; ring
  have h37p : 1 ≤ 37 ^ (a - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h71p : 71 ≤ 71 ^ b := le_pow_of_pos 71 hb
  have hq1_pow : q1 ≤ q1 ^ e1 := le_pow_of_pos q1 he1
  have hq2_pow : q2 ≤ q2 ^ e2 := le_pow_of_pos q2 he2
  have hq3_pow : q3 ≤ q3 ^ e3 := le_pow_of_pos q3 he3
  have hq4_pow : q4 ≤ q4 ^ e4 := le_pow_of_pos q4 he4
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  -- Lift 37^(a-1)
  have hcov1 : GoodCov (19425 * 37 ^ (a - 1)).divisors (18253 * 37 ^ (a - 1)) :=
    goodCov_mul_res_pow (by norm_num) prime_37 (by norm_num : 525 ∣ 19425)
      (by norm_num : ¬ 37 ∣ 525) res37_cover base19425_goodCov (by norm_num) (a - 1)
  rw [← hM1_eq] at hcov1
  set M1 := 525 * 37 ^ a
  set U1 := 18253 * 37 ^ (a - 1)
  have hU1_ge : 18253 ≤ U1 := Nat.le_mul_of_pos_right _ (by omega)
  -- Lift 71^b
  have hnd71 : ¬ 71 ∣ M1 :=
    ndvd_mul2 prime_71 (ndvd_525_of_gt7 prime_71 (by omega)) (ndvd_pow prime_71 prime_37 (by omega) a)
  have hcov2 : GoodCov (M1 * 71 ^ b).divisors (U1 * 71 ^ b) :=
    goodCov_mul_prime_pow (by positivity) prime_71 hnd71 hcov1 (by omega) b
  set P := M1 * 71 ^ b
  set U2 := U1 * 71 ^ b
  have hU2_ge : 1295963 ≤ U2 := by
    dsimp only [U2]; have := Nat.mul_le_mul hU1_ge h71p; omega
  have hP_ge : 1379175 ≤ P := by
    have h1 : 19425 ≤ M1 := by rw [hM1_eq]; exact Nat.le_mul_of_pos_right _ (by omega)
    have := Nat.mul_le_mul h1 h71p; omega
  -- Size bound on q1
  have hq1_le : q1 ≤ 5186 := by
    by_contra h
    have h1 : 5187 ≤ q1 ^ e1 := le_trans (by omega) hq1_pow
    have h2 : 5189 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 5191 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have h4 : 5193 ≤ q4 ^ e4 := le_trans (by omega) hq4_pow
    have hp4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP_ge h1) h2) h3) h4
    have hbig : LIMIT ≤ 1379175 * 5187 * 5189 * 5191 * 5193 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT := hn_lt
    omega
  -- Lift q1^e1
  have hndq1 : ¬ q1 ∣ P := ndvd_prefix2_of_gt71 hq1p (by omega)
  have hcov3 : GoodCov (P * q1 ^ e1).divisors (U2 * q1 ^ e1) :=
    goodCov_mul_prime_pow (by positivity) hq1p hndq1 hcov2 (by omega) e1
  have hU3_ge : 94605299 ≤ U2 * q1 ^ e1 := by
    have := Nat.mul_le_mul hU2_ge (le_trans hq1_lo hq1_pow); omega
  -- Size bound on q2
  have hq2_le : q2 ≤ 21493 := by
    by_contra h
    have h1 : 73 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 21494 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 21496 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have h4 : 21498 ≤ q4 ^ e4 := le_trans (by omega) hq4_pow
    have hp4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP_ge h1) h2) h3) h4
    have hbig : LIMIT ≤ 1379175 * 73 * 21494 * 21496 * 21498 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT := hn_lt
    omega
  -- Lift q2^e2
  have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix2_of_gt71 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hcov4 : GoodCov (P * q1 ^ e1 * q2 ^ e2).divisors (U2 * q1 ^ e1 * q2 ^ e2) :=
    goodCov_mul_prime_pow (by positivity) hq2p hndq2 hcov3 (by omega) e2
  have hU4_ge : 7095397425 ≤ U2 * q1 ^ e1 * q2 ^ e2 := by
    have := Nat.mul_le_mul hU3_ge (le_trans (by omega : 75 ≤ q2) hq2_pow); omega
  -- Size bound on q3
  have hq3_le : q3 ≤ 363912 := by
    by_contra h
    have h1 : 73 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 75 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 363913 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have h4 : 363915 ≤ q4 ^ e4 := le_trans (by omega) hq4_pow
    have hp4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP_ge h1) h2) h3) h4
    have hbig : LIMIT ≤ 1379175 * 73 * 75 * 363913 * 363915 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT := hn_lt
    omega
  -- Lift q3^e3
  have hndq3 : ¬ q3 ∣ P * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix2_of_gt71 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hcov5 : GoodCov (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors (U2 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    goodCov_mul_prime_pow (by positivity) hq3p hndq3 hcov4 (by omega) e3
  have hU5_ge : 546345601725 ≤ U2 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
    have := Nat.mul_le_mul hU4_ge (le_trans (by omega : 77 ≤ q3) hq3_pow); omega
  -- Size bound on q4
  have hq4_le : q4 ≤ 1719910211 := by
    by_contra h
    have h1 : 73 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 75 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 77 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have h4 : 1719910212 ≤ q4 ^ e4 := le_trans (by omega) hq4_pow
    have hp4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP_ge h1) h2) h3) h4
    have hbig : LIMIT ≤ 1379175 * 73 * 75 * 77 * 1719910212 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT := hn_lt
    omega
  -- Lift q4^e4
  have hndq4 : ¬ q4 ∣ P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    ndvd_mul2 hq4p
      (ndvd_mul2 hq4p
        (ndvd_mul2 hq4p (ndvd_prefix2_of_gt71 hq4p (by omega)) (ndvd_pow hq4p hq1p (by omega) e1))
        (ndvd_pow hq4p hq2p (by omega) e2))
      (ndvd_pow hq4p hq3p (by omega) e3)
  have hcov6 : GoodCov (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).divisors
      (U2 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    goodCov_mul_prime_pow (by positivity) hq4p hndq4 hcov5 (by omega) e4
  refine ⟨U2 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, ?_, hcov6⟩
  have hM1U1 : 19425 * U1 = 18253 * M1 := by
    dsimp only [U1]; rw [hM1_eq]; ring
  dsimp only [U2, P]
  calc 19425 * (U1 * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)
      = (19425 * U1) * (71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
    _ = (18253 * M1) * (71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by rw [hM1U1]
    _ = 18253 * (M1 * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring

private lemma delta_in_two_of_box {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1_lo : 73 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3) (hq4o : Odd q4)
    (hn_lt : 525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hw : (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors,
      x.Deficient) :
    let n := 525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4
    ∃ Δ, (Δ = 2 ∨ Δ = 14) ∧ ∑ x ∈ n.divisors, x = 2 * n + Δ := by
  set P := 525 * 37 ^ a * 71 ^ b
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
        (ndvd_mul2 hq4p (ndvd_prefix2_of_gt71 hq4p (by omega)) (ndvd_pow hq4p hq1p (by omega) e1))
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
  have hsub : 2 * n + Δ = ∑ x ∈ n.divisors, x := Nat.add_sub_of_le (le_of_lt hAb)
  have hΔ_lt : 39 * Δ < n := by
    have hq4_1 : 1 ≤ q4 := Nat.succ_le_of_lt hq4_pos
    have h1 : Δ * (q4 - 1) < 2 * n := by
      rw [← hsub] at hsig_bound
      have hmul : (2 * n + Δ) * (q4 - 1) + 2 * n = 2 * n * q4 + Δ * (q4 - 1) := by
        rw [Nat.add_mul, Nat.add_right_comm]
        congr 1
        conv_rhs => rw [← Nat.sub_add_cancel hq4_1, Nat.mul_add, mul_one]
      have hlt : 2 * n * q4 + Δ * (q4 - 1) < 2 * n * q4 + 2 * n := by
        rw [← hmul]
        exact Nat.add_lt_add_right hsig_bound (2 * n)
      exact Nat.lt_of_add_lt_add_left hlt
    have hq4_79 : 79 ≤ q4 := by omega
    have h2 : 78 * Δ ≤ Δ * (q4 - 1) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left Δ (Nat.le_sub_of_add_le hq4_79)
    have h3 : 2 * (39 * Δ) < 2 * n := by
      rw [show 2 * (39 * Δ) = 78 * Δ by ring]
      exact lt_of_le_of_lt h2 h1
    exact Nat.lt_of_mul_lt_mul_left h3
  rcases goodCov_n_of_box ha hb he1 he2 he3 he4 hq1p hq2p hq3p hq4p hq1_lo hq12 hq23 hq34 hn_lt with ⟨U, hUeq, hcov⟩
  have hUeq' : 19425 * U = 18253 * n := hUeq
  have hΔ_le_U : Δ ≤ U := by
    have h1 : 19425 * Δ ≤ 18253 * (39 * Δ) := by
      rw [show 18253 * (39 * Δ) = 711867 * Δ by ring]
      exact Nat.mul_le_mul_right Δ (by norm_num)
    have h2 : 18253 * (39 * Δ) < 18253 * n := Nat.mul_lt_mul_of_pos_left hΔ_lt (by norm_num)
    have h3 : 19425 * Δ < 19425 * U := hUeq'.symm ▸ lt_of_le_of_lt h1 h2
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
          lt_of_le_of_lt hxle (lt_of_le_of_lt (Nat.le_mul_of_pos_left Δ (by norm_num : 0 < 39)) hΔ_lt)⟩
    exact hw.2 (pseudoperfect_of_complement hn_pos hAb hSprop hSsum)
  have hsig_full : ∑ x ∈ n.divisors, x =
      992 * sigmaPE 37 a * sigmaPE 71 b *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
    have hndq3 : ¬ q3 ∣ P * q1 ^ e1 * q2 ^ e2 :=
      ndvd_mul2 hq3p
        (ndvd_mul2 hq3p (ndvd_prefix2_of_gt71 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
        (ndvd_pow hq3p hq2p (by omega) e2)
    have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
      ndvd_mul2 hq2p (ndvd_prefix2_of_gt71 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
    rw [hsig_n, sig_mul_pow hq3p hndq3 e3, sig_mul_pow hq2p hndq2 e2,
      sig_mul_pow hq1p (ndvd_prefix2_of_gt71 hq1p (by omega)) e1, sig_prefix2]
  have h4_sig : (∑ x ∈ n.divisors, x) % 4 = 0 := by
    have h4 : 4 ∣ ∑ x ∈ n.divisors, x := by
      rw [hsig_full]
      refine ⟨248 * sigmaPE 37 a * sigmaPE 71 b *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4, by ring⟩
    exact Nat.mod_eq_zero_of_dvd h4
  have hn_odd : Odd n := by
    dsimp only [n, M3, P]
    have o525 : Odd (525 : ℕ) := ⟨262, by norm_num⟩
    have o37 : Odd (37 ^ a) := Odd.pow ⟨18, by norm_num⟩
    have o71 : Odd (71 ^ b) := Odd.pow ⟨35, by norm_num⟩
    exact ((((((o525.mul o37).mul o71).mul (Odd.pow hq1o)).mul (Odd.pow hq2o)).mul
      (Odd.pow hq3o)).mul (Odd.pow hq4o))
  have h4_Δ : Δ % 4 = 2 := mod4_sub_two_mul_odd h4_sig hn_odd hAb
  exact ⟨Δ, gap_mod4_eq_2 hgap h4_Δ, hsub.symm⟩

/- ### 4. Generic sound nested 4-tail refutation of `σ(n) = 2 * n + Δ` (`Δ ∈ {2, 14}`) -/

private def badQ (q : ℕ) : Bool :=
  q % 3 == 0 || q % 5 == 0 || q % 7 == 0 || q % 11 == 0 || q % 13 == 0 ||
  q % 17 == 0 || q % 19 == 0 || q % 23 == 0 || q % 29 == 0 || q % 31 == 0 ||
  q % 37 == 0 || q % 41 == 0 || q % 43 == 0

private lemma badQ_false_of_prime {q : ℕ} (hq : q.Prime) (hgt : 43 < q) : badQ q = false := by
  have nd : ∀ p, 1 < p → p ≤ 43 → q % p ≠ 0 := by
    intro p hp1 hp2 h0
    rcases hq.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  simp only [badQ, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nd 3 (by omega) (by omega), nd 5 (by omega) (by omega)⟩,
    nd 7 (by omega) (by omega)⟩, nd 11 (by omega) (by omega)⟩,
    nd 13 (by omega) (by omega)⟩, nd 17 (by omega) (by omega)⟩,
    nd 19 (by omega) (by omega)⟩, nd 23 (by omega) (by omega)⟩,
    nd 29 (by omega) (by omega)⟩, nd 31 (by omega) (by omega)⟩,
    nd 37 (by omega) (by omega)⟩, nd 41 (by omega) (by omega)⟩,
    nd 43 (by omega) (by omega)⟩

private def badSE (se : ℕ) : Bool :=
  se % 3 == 0 || se % 5 == 0 || se % 37 == 0 || se % 71 == 0

private lemma badSE_false_of_ndvd {se : ℕ}
    (h3 : ¬ 3 ∣ se) (h5 : ¬ 5 ∣ se) (h37 : ¬ 37 ∣ se) (h71 : ¬ 71 ∣ se) :
    badSE se = false := by
  simp only [badSE, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨fun h => h3 (Nat.dvd_of_mod_eq_zero h), fun h => h5 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h37 (Nat.dvd_of_mod_eq_zero h)⟩, fun h => h71 (Nat.dvd_of_mod_eq_zero h)⟩

private def checkQ4_delta (Δ q2 M2 S2 : ℕ) : Bool :=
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

private lemma checkQ4_delta_sound {Δ q2 M2 S2 q3 e3 : ℕ}
    (hΔ_pos : 0 < Δ) (hq2_lo : 73 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq3p : q3.Prime) (hq3_odd : Odd q3) (he3 : 1 ≤ e3)
    (hS2_gt : Δ < S2) (hM2_def : S2 < 2 * M2)
    (hsize : M2 * q3 ^ e3 < LIMIT)
    (hM2q3_def : 2 ≤ e3 → S2 * (q3 + 1) < 2 * (M2 * q3))
    (heq : S2 * sigmaPE q3 e3 = 2 * (M2 * q3 ^ e3) + Δ)
    (hchk : checkQ4_delta Δ q2 M2 S2 = true) : False := by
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
  simp only [checkQ4_delta, Bool.and_eq_true, Bool.not_eq_true'] at hchk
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



private def checkQ4_all (q3 M3 S3 : ℕ) : Bool :=
  if S3 % 7 == 0 then checkQ4_delta 14 q3 M3 S3
  else checkQ4_delta 2 q3 M3 S3 && checkQ4_delta 14 q3 M3 S3

private lemma checkQ4_all_sound {Δ q3 M3 S3 q4 e4 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 14)
    (h7 : 7 ∣ S3 → Δ = 14)
    (hq3_lo : 73 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq4p : q4.Prime) (hq4_odd : Odd q4) (he4 : 1 ≤ e4)
    (hS3_gt : 14 < S3) (hM3_def : S3 < 2 * M3)
    (hsize : M3 * q4 ^ e4 < LIMIT)
    (hM3q4_def : 2 ≤ e4 → S3 * (q4 + 1) < 2 * (M3 * q4))
    (heq : S3 * sigmaPE q4 e4 = 2 * (M3 * q4 ^ e4) + Δ)
    (hchk : checkQ4_all q3 M3 S3 = true) : False := by
  have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl <;> omega
  have hΔ_lt : Δ < S3 := by rcases hΔ_mem with rfl | rfl <;> omega
  have hgo : checkQ4_delta Δ q3 M3 S3 = true → False :=
    checkQ4_delta_sound hΔ_pos hq3_lo hq34 hq4p hq4_odd he4 hΔ_lt hM3_def hsize hM3q4_def heq
  simp only [checkQ4_all] at hchk
  by_cases h7m : S3 % 7 == 0
  · rw [if_pos h7m] at hchk
    have hd : Δ = 14 := h7 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7m))
    subst hd; exact hgo hchk
  · rw [if_neg h7m] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hΔ_mem with rfl | rfl
    · exact hgo hchk.1
    · exact hgo hchk.2

private def checkExpMod (p rp : ℕ) (cont : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, S, pe, se => decide (LIMIT ≤ P * pe * rp) || decide (2 * (P * pe) ≤ S * se)
  | fuel + 1, P, S, pe, se =>
      if LIMIT ≤ P * pe * rp then true
      else if 2 * (P * pe) ≤ S * se then true
      else
        (badSE se || cont (P * pe) (S * se)) &&
        checkExpMod p rp cont fuel P S (pe * p) (se + pe * p)

private lemma checkExpMod_sound {p rp : ℕ} {cont : ℕ → ℕ → Bool} {Bad : ℕ → ℕ → Prop}
    (hp : 2 ≤ p)
    (hcont : ∀ P' S', cont P' S' = true → Bad P' S')
    {fuel P S k : ℕ}
    (hchk : checkExpMod p rp cont fuel P S (p ^ k) (sigmaPE p k) = true) :
    ∀ e, k ≤ e → P * p ^ e * rp < LIMIT → S * sigmaPE p e < 2 * (P * p ^ e) →
      badSE (sigmaPE p e) = false →
      Bad (P * p ^ e) (S * sigmaPE p e) := by
  induction fuel generalizing k with
  | zero =>
    intro e hke hsz hdef _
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
    intro e hke hsz hdef hnd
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
          rcases hhere with hbad | hok
          · exact absurd (hnd.symm.trans hbad) Bool.false_ne_true
          · exact hcont _ _ hok
        · have hnext' : checkExpMod p rp cont fuel P S (p ^ (k + 1)) (sigmaPE p (k + 1)) = true := by
            simpa [pow_succ, sigmaPE] using hnext
          exact ih hnext' e (by omega) hsz hdef hnd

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





private def checkQ3Inner (M2 S2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, q3 =>
      (badQ q3 ||
        decide (LIMIT ≤ M2 * q3 * (q3 + 2)) ||
        checkExpMod q3 (q3 + 2) (checkQ4_all q3) 4 M2 S2 q3 (1 + q3)) &&
      checkQ3Inner M2 S2 k (q3 + 2)

private lemma checkQ3Inner_sound {M2 S2 k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkQ3Inner M2 S2 k qStart = true) :
    ∀ q3, qStart ≤ q3 → q3 < qStart + 2 * k → q3 % 2 = 1 →
      (badQ q3 ||
        decide (LIMIT ≤ M2 * q3 * (q3 + 2)) ||
        checkExpMod q3 (q3 + 2) (checkQ4_all q3) 4 M2 S2 q3 (1 + q3)) = true := by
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
    (hΔ_mem : Δ = 2 ∨ Δ = 14)
    (hS_gt : 14 < S2) (hS_lt : S2 < 2 * M2)
    (hqS_odd : qStart % 2 = 1) (hqS_lo : S2 < (2 * M2 - S2) * qStart)
    (hchk : checkQ3Blocks M2 S2 b qStart = true) :
    ∀ q3 e3 q4 e4, qStart ≤ q3 → 73 ≤ q3 → q3 + 2 ≤ q4 →
      q3.Prime → q4.Prime → Odd q3 → Odd q4 → 1 ≤ e3 → 1 ≤ e4 →
      M2 * q3 ^ e3 * q4 ^ e4 < LIMIT →
      S2 * sigmaPE q3 e3 < 2 * (M2 * q3 ^ e3) →
      (2 ≤ e4 → S2 * sigmaPE q3 e3 * (q4 + 1) < 2 * (M2 * q3 ^ e3 * q4)) →
      badSE (sigmaPE q3 e3) = false →
      (7 ∣ S2 * sigmaPE q3 e3 → Δ = 14) →
      S2 * sigmaPE q3 e3 * sigmaPE q4 e4 = 2 * (M2 * q3 ^ e3 * q4 ^ e4) + Δ →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q3 e3 q4 e4 hle _ hq34 _ _ _ _ he3 he4 hsz _ _ _ _ heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl <;> omega
    simp only [checkQ3Blocks, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have h1 : qStart ≤ q3 ^ e3 := le_trans hle (le_pow_of_pos q3 he3)
      have h2 : qStart + 2 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have : M2 * qStart * (qStart + 2) ≤ M2 * q3 ^ e3 * q4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M2 h1) h2
      omega
    · have hab_n : 2 * (M2 * q3 ^ e3 * q4 ^ e4) < S2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
      have hab_q3 : (2 * M2 - S2) * q3 * q3 < 2 * S2 * q3 + 2 * M2 :=
        q2_abund_ineq hS_lt (by omega) hq34 hab_n
      have hmono := q2_stop_mono hqS_lo hle hab
      omega
  | succ b ih =>
    intro q3 e3 q4 e4 hle h73 hq34 hq3p hq4p hq3o hq4o he3 he4 hsz hdef3 hdef4 h3nd h7 heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl <;> omega
    simp only [checkQ3Blocks] at hchk
    by_cases hlim : LIMIT ≤ M2 * qStart * (qStart + 2)
    · have h1 : qStart ≤ q3 ^ e3 := le_trans hle (le_pow_of_pos q3 he3)
      have h2 : qStart + 2 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have : M2 * qStart * (qStart + 2) ≤ M2 * q3 ^ e3 * q4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M2 h1) h2
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : 2 * S2 * qStart + 2 * M2 ≤ (2 * M2 - S2) * qStart * qStart
      · have hab_n : 2 * (M2 * q3 ^ e3 * q4 ^ e4) < S2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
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
          have hce : checkExpMod q3 (q3 + 2) (checkQ4_all q3) 4 M2 S2 (q3 ^ 1) (sigmaPE q3 1) = true := by
            rcases hstep with (h | h) | h
            · exact absurd (hbq.symm.trans h) Bool.false_ne_true
            · omega
            · simpa [pow_one, sigmaPE_one, Nat.add_comm] using h
          have hsz_e3 : M2 * q3 ^ e3 * (q3 + 2) < LIMIT := by
            have h2 : q3 + 2 ≤ q4 ^ e4 := le_trans hq34 (le_pow_of_pos q4 he4)
            have : M2 * q3 ^ e3 * (q3 + 2) ≤ M2 * q3 ^ e3 * q4 ^ e4 :=
              Nat.mul_le_mul_left _ h2
            omega
          have hBad : ∀ M3 S3, checkQ4_all q3 M3 S3 = true →
              (M3 = M2 * q3 ^ e3 ∧ S3 = S2 * sigmaPE q3 e3 → False) := by
            intro M3 S3 hcq ⟨hM, hS⟩
            subst hM; subst hS
            have hS3_gt14 : 14 < S2 * sigmaPE q3 e3 := by
              have := sigmaPE_pos q3 e3; nlinarith
            exact checkQ4_all_sound hΔ_mem h7 h73 hq34 hq4p hq4o he4 hS3_gt14 hdef3 hsz hdef4 heq hcq
          exact checkExpMod_sound (p := q3) (rp := q3 + 2) (by omega) hBad hce e3 he3
            hsz_e3 hdef3 h3nd ⟨rfl, rfl⟩
        · have hlo2 : S2 < (2 * M2 - S2) * (qStart + 64) := by
            have := Nat.mul_le_mul_left (2 * M2 - S2) (by omega : qStart ≤ qStart + 64)
            omega
          exact ih (by omega) hlo2 hnext q3 e3 q4 e4 (by omega) h73 hq34 hq3p hq4p hq3o hq4o
            he3 he4 hsz hdef3 hdef4 h3nd h7 heq

private def checkTailQ3 (q2 M2 S2 : ℕ) : Bool :=
  if LIMIT ≤ M2 * (q2 + 2) * (q2 + 4) then true
  else if 2 * M2 ≤ S2 then true
  else
    let D2 := 2 * M2 - S2
    let q0 := max (q2 + 2) (S2 / D2 + 1)
    let qStart := if q0 % 2 == 0 then q0 + 1 else q0
    checkQ3Blocks M2 S2 90 qStart

private lemma checkTailQ3_sound {Δ q2 M2 S2 q3 e3 q4 e4 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 14)
    (hS_gt : 14 < S2) (hS_lt : S2 < 2 * M2)
    (hq2_lo : 73 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq3p : q3.Prime) (hq4p : q4.Prime) (hq3o : Odd q3) (hq4o : Odd q4)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hsz : M2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hdef_q3 : S2 * (q3 + 1) < 2 * (M2 * q3))
    (hdef3 : S2 * sigmaPE q3 e3 < 2 * (M2 * q3 ^ e3))
    (hdef4 : 2 ≤ e4 → S2 * sigmaPE q3 e3 * (q4 + 1) < 2 * (M2 * q3 ^ e3 * q4))
    (h3nd : badSE (sigmaPE q3 e3) = false)
    (h7 : 7 ∣ S2 * sigmaPE q3 e3 → Δ = 14)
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
    exact checkQ3Blocks_sound hΔ_mem hS_gt hS_lt hqStart_odd hqStart_lo hchk
      q3 e3 q4 e4 hqStart_le (by omega) hq34 hq3p hq4p hq3o hq4o he3 he4 hsz
      hdef3 hdef4 h3nd h7 heq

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




private def checkQ2Inner (M1 S1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, q2 =>
      (badQ q2 ||
        decide (LIMIT ≤ M1 * q2 * (q2 + 2) * (q2 + 4)) ||
        checkExpMod q2 ((q2 + 2) * (q2 + 4)) (checkTailQ3 q2) 4 M1 S1 q2 (1 + q2)) &&
      checkQ2Inner M1 S1 k (q2 + 2)

private lemma checkQ2Inner_sound {M1 S1 k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkQ2Inner M1 S1 k qStart = true) :
    ∀ q2, qStart ≤ q2 → q2 < qStart + 2 * k → q2 % 2 = 1 →
      (badQ q2 ||
        decide (LIMIT ≤ M1 * q2 * (q2 + 2) * (q2 + 4)) ||
        checkExpMod q2 ((q2 + 2) * (q2 + 4)) (checkTailQ3 q2) 4 M1 S1 q2 (1 + q2)) = true := by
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
    (hΔ_mem : Δ = 2 ∨ Δ = 14)
    (hS_gt : 14 < S1) (hqS_odd : qStart % 2 = 1) (hqS_ge : 2 ≤ qStart)
    (hchk : checkQ2Blocks M1 S1 b qStart = true) :
    ∀ q2 e2 q3 e3 q4 e4, qStart ≤ q2 → 73 ≤ q2 → q2 + 2 ≤ q3 → q3 + 2 ≤ q4 →
      q2.Prime → q3.Prime → q4.Prime → Odd q2 → Odd q3 → Odd q4 →
      1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 →
      M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT →
      S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2) →
      S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3) →
      S1 * sigmaPE q2 e2 * sigmaPE q3 e3 < 2 * (M1 * q2 ^ e2 * q3 ^ e3) →
      (2 ≤ e4 → S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) < 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4)) →
      badSE (sigmaPE q2 e2) = false → badSE (sigmaPE q3 e3) = false →
      (7 ∣ S1 * sigmaPE q2 e2 * sigmaPE q3 e3 → Δ = 14) →
      S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 =
        2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) + Δ →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q2 e2 q3 e3 q4 e4 hle _ hq23 hq34 _ _ _ _ _ _ he2 he3 he4 hsz _ _ _ _ _ _ _ heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl <;> omega
    simp only [checkQ2Blocks, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have h1 : qStart ≤ q2 ^ e2 := le_trans hle (le_pow_of_pos q2 he2)
      have h2 : qStart + 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have h3 : qStart + 4 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2) h3
      omega
    · have hAb : 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
          S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
      exact q1_stop_3_contra (by omega) hqS_ge hle hq23 hq34 hab hAb
  | succ b ih =>
    intro q2 e2 q3 e3 q4 e4 hle h73 hq23 hq34 hq2p hq3p hq4p hq2o hq3o hq4o
      he2 he3 he4 hsz hdef2 hdef_q3 hdef3 hdef4 h2nd h3nd h7 heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl <;> omega
    simp only [checkQ2Blocks] at hchk
    by_cases hlim : LIMIT ≤ M1 * qStart * (qStart + 2) * (qStart + 4)
    · have h1 : qStart ≤ q2 ^ e2 := le_trans hle (le_pow_of_pos q2 he2)
      have h2 : qStart + 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have h3 : qStart + 4 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2) h3
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : S1 * qStart * (qStart + 2) * (qStart + 4) ≤
          2 * M1 * (qStart - 1) * (qStart + 1) * (qStart + 3)
      · have hAb : 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
            S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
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
            have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2) h3
            omega
          have hce : checkExpMod q2 ((q2 + 2) * (q2 + 4)) (checkTailQ3 q2) 4 M1 S1 (q2 ^ 1) (sigmaPE q2 1) = true := by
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
            have hS2_gt : 14 < S1 * sigmaPE q2 e2 := by
              have := sigmaPE_pos q2 e2; nlinarith
            exact checkTailQ3_sound hΔ_mem hS2_gt hdef2 h73 hq23 hq34 hq3p hq4p hq3o hq4o he3 he4
              hsz hdef_q3 hdef3 hdef4 h3nd h7 heq hct
          exact checkExpMod_sound (p := q2) (rp := (q2 + 2) * (q2 + 4)) (by omega) hBad hce e2 he2
            hsz_e2 hdef2 h2nd ⟨rfl, rfl⟩
        · exact ih (by omega) (by omega) hnext q2 e2 q3 e3 q4 e4 (by omega) h73 hq23 hq34
            hq2p hq3p hq4p hq2o hq3o hq4o he2 he3 he4 hsz hdef2 hdef_q3 hdef3 hdef4
            h2nd h3nd h7 heq

private def checkTailQ2 (q1 M1 S1 : ℕ) : Bool :=
  if LIMIT ≤ M1 * (q1 + 2) * (q1 + 4) * (q1 + 6) then true
  else if 2 * M1 ≤ S1 then true
  else checkQ2Blocks M1 S1 50 (q1 + 2)

private lemma checkTailQ2_sound {Δ q1 M1 S1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 14)
    (hS_gt : 14 < S1) (hS_lt : S1 < 2 * M1)
    (hq1_lo : 73 ≤ q1) (hq1_odd : Odd q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq2o : Odd q2) (hq3o : Odd q3) (hq4o : Odd q4)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hsz : M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hdef2 : S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2))
    (hdef_q3 : S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3))
    (hdef3 : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 < 2 * (M1 * q2 ^ e2 * q3 ^ e3))
    (hdef4 : 2 ≤ e4 → S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) < 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4))
    (h2nd : badSE (sigmaPE q2 e2) = false) (h3nd : badSE (sigmaPE q3 e3) = false)
    (h7 : 7 ∣ S1 * sigmaPE q2 e2 * sigmaPE q3 e3 → Δ = 14)
    (heq : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 =
      2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) + Δ)
    (hchk : checkTailQ2 q1 M1 S1 = true) : False := by
  simp only [checkTailQ2] at hchk
  by_cases hlim : LIMIT ≤ M1 * (q1 + 2) * (q1 + 4) * (q1 + 6)
  · have h1 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
    have h2 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have h3 : q1 + 6 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
    have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2) h3
    omega
  · rw [if_neg hlim, if_neg (by omega : ¬ 2 * M1 ≤ S1)] at hchk
    have hq12_odd : (q1 + 2) % 2 = 1 := by rcases hq1_odd with ⟨k, hk⟩; omega
    exact checkQ2Blocks_sound hΔ_mem hS_gt hq12_odd (by omega) hchk
      q2 e2 q3 e3 q4 e4 hq12 (by omega) hq23 hq34 hq2p hq3p hq4p hq2o hq3o hq4o
      he2 he3 he4 hsz hdef2 hdef_q3 hdef3 hdef4 h2nd h3nd h7 heq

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
  have hprod1234 := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hb1 hb2) hb3) hb4
  have hmul : S * ((sigmaPE q1 e1 * (qCap - 1)) * (sigmaPE q2 e2 * (qCap + 1)) *
      (sigmaPE q3 e3 * (qCap + 3)) * (sigmaPE q4 e4 * (qCap + 5))) <
      S * ((qCap * q1 ^ e1) * ((qCap + 2) * q2 ^ e2) * ((qCap + 4) * q3 ^ e3) * ((qCap + 6) * q4 ^ e4)) :=
    Nat.mul_lt_mul_of_pos_left hprod1234 hS_pos
  have hpos_den : 0 < (qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hlt_rhs : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) * ((qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5)) <
      (S * qCap * (qCap + 2) * (qCap + 4) * (qCap + 6)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    calc 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) * ((qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5))
        < (S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) *
            ((qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5)) :=
          Nat.mul_lt_mul_of_pos_right hAb hpos_den
      _ = S * ((sigmaPE q1 e1 * (qCap - 1)) * (sigmaPE q2 e2 * (qCap + 1)) *
            (sigmaPE q3 e3 * (qCap + 3)) * (sigmaPE q4 e4 * (qCap + 5))) := by ring
      _ < S * ((qCap * q1 ^ e1) * ((qCap + 2) * q2 ^ e2) * ((qCap + 4) * q3 ^ e3) * ((qCap + 6) * q4 ^ e4)) := hmul
      _ = (S * qCap * (qCap + 2) * (qCap + 4) * (qCap + 6)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
  have hle_rhs : (S * qCap * (qCap + 2) * (qCap + 4) * (qCap + 6)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) ≤
      2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) * ((qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5)) := by
    have := Nat.mul_le_mul_right (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) hcap
    calc (S * qCap * (qCap + 2) * (qCap + 4) * (qCap + 6)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)
        ≤ (2 * P * (qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5)) * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := this
      _ = 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) * ((qCap - 1) * (qCap + 1) * (qCap + 3) * (qCap + 5)) := by ring
  omega

private def checkQ1Inner (P S : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, q1 =>
      (badQ q1 ||
        decide (LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6)) ||
        checkExpMod q1 ((q1 + 2) * (q1 + 4) * (q1 + 6)) (checkTailQ2 q1) 4 P S q1 (1 + q1)) &&
      checkQ1Inner P S k (q1 + 2)

private lemma checkQ1Inner_sound {P S k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkQ1Inner P S k qStart = true) :
    ∀ q1, qStart ≤ q1 → q1 < qStart + 2 * k → q1 % 2 = 1 →
      (badQ q1 ||
        decide (LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6)) ||
        checkExpMod q1 ((q1 + 2) * (q1 + 4) * (q1 + 6)) (checkTailQ2 q1) 4 P S q1 (1 + q1)) = true := by
  induction k generalizing qStart with
  | zero => intro q1 h1 h2; omega
  | succ k ih =>
    intro q1 hlo hhi hodd
    simp only [checkQ1Inner, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hchk.1
    · exact ih (by omega) hchk.2 q1 (by omega) (by omega) hodd

private lemma checkQ1Inner_refute {Δ P S k qStart q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 14)
    (hS_gt : 14 < S) (hqS_odd : qStart % 2 = 1)
    (hchk : checkQ1Inner P S k qStart = true)
    (hle : qStart ≤ q1) (hhi : q1 < qStart + 2 * k)
    (h73 : 73 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3) (hq4o : Odd q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hsz : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hdef1 : S * sigmaPE q1 e1 < 2 * (P * q1 ^ e1))
    (hdef2 : S * sigmaPE q1 e1 * sigmaPE q2 e2 < 2 * (P * q1 ^ e1 * q2 ^ e2))
    (hdef_q3 : S * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3))
    (hdef3 : S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3))
    (hdef4 : 2 ≤ e4 → S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) <
      2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4))
    (h1nd : badSE (sigmaPE q1 e1) = false) (h2nd : badSE (sigmaPE q2 e2) = false)
    (h3nd : badSE (sigmaPE q3 e3) = false)
    (h7 : 7 ∣ S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 → Δ = 14)
    (heq : S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 =
      2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) + Δ) : False := by
  have hq1_odd_mod : q1 % 2 = 1 := by rcases hq1o with ⟨m, hm⟩; omega
  have hstep := checkQ1Inner_sound hqS_odd hchk q1 hle hhi hq1_odd_mod
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
  have hbq : badQ q1 = false := badQ_false_of_prime hq1p (by omega)
  have hsz_q1 : P * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) < LIMIT := by
    have h1 : q1 ≤ q1 ^ e1 := le_pow_of_pos q1 he1
    have h2 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
    have h3 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have h4 : q1 + 6 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
    have hp4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P h1) h2) h3) h4
    omega
  have hce : checkExpMod q1 ((q1 + 2) * (q1 + 4) * (q1 + 6)) (checkTailQ2 q1) 4 P S (q1 ^ 1) (sigmaPE q1 1) = true := by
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
    have hassoc : P * q1 ^ e1 * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4) = P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
    exact lt_of_le_of_lt (hassoc ▸ hmul) hsz
  have hBad : ∀ M1 S1, checkTailQ2 q1 M1 S1 = true →
      (M1 = P * q1 ^ e1 ∧ S1 = S * sigmaPE q1 e1 → False) := by
    intro M1 S1 hct ⟨hM, hS⟩
    subst hM; subst hS
    have hS1_gt : 14 < S * sigmaPE q1 e1 := by
      have := sigmaPE_pos q1 e1; nlinarith
    exact checkTailQ2_sound hΔ_mem hS1_gt hdef1 h73 hq1o hq12 hq23 hq34
      hq2p hq3p hq4p hq2o hq3o hq4o he2 he3 he4
      hsz hdef2 hdef_q3 hdef3 hdef4 h2nd h3nd h7 heq hct
  exact checkExpMod_sound (p := q1) (rp := (q1 + 2) * (q1 + 4) * (q1 + 6)) (by omega) hBad hce e1 he1
    hsz_e1 hdef1 h1nd ⟨rfl, rfl⟩

private def checkQ1Blocks (P S : ℕ) : ℕ → ℕ → Bool
  | 0, q1 =>
      decide (LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6)) ||
      decide (S * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) ≤ 2 * P * (q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5))
  | b + 1, q1 =>
      if LIMIT ≤ P * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) then true
      else if S * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) ≤ 2 * P * (q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5) then true
      else checkQ1Inner P S 8 q1 && checkQ1Blocks P S b (q1 + 16)

private lemma checkQ1Blocks_sound {Δ P S b qStart : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 14)
    (hS_gt : 14 < S) (hqS_odd : qStart % 2 = 1) (hqS_ge : 2 ≤ qStart)
    (hchk : checkQ1Blocks P S b qStart = true) :
    ∀ q1 e1 q2 e2 q3 e3 q4 e4, qStart ≤ q1 → 73 ≤ q1 → q1 + 2 ≤ q2 → q2 + 2 ≤ q3 → q3 + 2 ≤ q4 →
      q1.Prime → q2.Prime → q3.Prime → q4.Prime → Odd q1 → Odd q2 → Odd q3 → Odd q4 →
      1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 →
      P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT →
      S * sigmaPE q1 e1 < 2 * (P * q1 ^ e1) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 < 2 * (P * q1 ^ e1 * q2 ^ e2) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) →
      (2 ≤ e4 → S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) <
        2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4)) →
      badSE (sigmaPE q1 e1) = false → badSE (sigmaPE q2 e2) = false → badSE (sigmaPE q3 e3) = false →
      (7 ∣ S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 → Δ = 14) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 =
        2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) + Δ →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q1 e1 q2 e2 q3 e3 q4 e4 hle _ hq12 hq23 hq34 _ _ _ _ _ _ _ _ he1 he2 he3 he4 hsz _ _ _ _ _ _ _ _ _ heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl <;> omega
    simp only [checkQ1Blocks, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have h1 : qStart ≤ q1 ^ e1 := le_trans hle (le_pow_of_pos q1 he1)
      have h2 : qStart + 2 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      have h3 : qStart + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have h4 : qStart + 6 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have hp4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P h1) h2) h3) h4
      omega
    · have hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
          S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
      exact q1_stop_4_contra (by omega) hqS_ge hle hq12 hq23 hq34 hab hAb
  | succ b ih =>
    intro q1 e1 q2 e2 q3 e3 q4 e4 hle h73 hq12 hq23 hq34 hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o
      he1 he2 he3 he4 hsz hdef1 hdef2 hdef_q3 hdef3 hdef4 h1nd h2nd h3nd h7 heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl <;> omega
    simp only [checkQ1Blocks] at hchk
    by_cases hlim : LIMIT ≤ P * qStart * (qStart + 2) * (qStart + 4) * (qStart + 6)
    · have h1 : qStart ≤ q1 ^ e1 := le_trans hle (le_pow_of_pos q1 he1)
      have h2 : qStart + 2 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      have h3 : qStart + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have h4 : qStart + 6 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have hp4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P h1) h2) h3) h4
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : S * qStart * (qStart + 2) * (qStart + 4) * (qStart + 6) ≤
          2 * P * (qStart - 1) * (qStart + 1) * (qStart + 3) * (qStart + 5)
      · have hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
            S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
        exact q1_stop_4_contra (by omega) hqS_ge hle hq12 hq23 hq34 hab hAb
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hblk, hnext⟩
        by_cases hin : q1 < qStart + 16
        · exact checkQ1Inner_refute hΔ_mem hS_gt hqS_odd hblk hle (by omega) h73 hq12 hq23 hq34
            hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o he1 he2 he3 he4 hsz
            hdef1 hdef2 hdef_q3 hdef3 hdef4 h1nd h2nd h3nd h7 heq
        · exact ih (by omega) (by omega) hnext q1 e1 q2 e2 q3 e3 q4 e4 (by omega) h73 hq12 hq23 hq34
            hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o he1 he2 he3 he4 hsz
            hdef1 hdef2 hdef_q3 hdef3 hdef4 h1nd h2nd h3nd h7 heq


/- ### 5. Nine balanced `decide +kernel` shards and assembly -/

private abbrev TAIL_MIN : ℕ := 33304425
private abbrev RP_B : ℕ := 33304425
private abbrev RP_A : ℕ := 71 * RP_B

private def chkQ1 (P S : ℕ) : Bool :=
  checkQ1Blocks P S 15 73

private def chkB (P S : ℕ) : Bool :=
  checkExpMod 71 RP_B chkQ1 6 P S 71 72

private lemma cert_12_a :
    checkQ1Inner (525 * 37 ^ 1 * 71 ^ 2) (992 * sigmaPE 37 1 * sigmaPE 71 2) 12 73 = true := by
  decide +kernel
private lemma cert_12_b :
    checkQ1Inner (525 * 37 ^ 1 * 71 ^ 2) (992 * sigmaPE 37 1 * sigmaPE 71 2) 1 97 = true := by
  decide +kernel
private lemma cert_12_c :
    checkQ1Inner (525 * 37 ^ 1 * 71 ^ 2) (992 * sigmaPE 37 1 * sigmaPE 71 2) 2 99 = true := by
  decide +kernel
private lemma cert_12_d :
    checkQ1Inner (525 * 37 ^ 1 * 71 ^ 2) (992 * sigmaPE 37 1 * sigmaPE 71 2) 1 103 = true := by
  decide +kernel
private lemma cert_12_e :
    checkQ1Inner (525 * 37 ^ 1 * 71 ^ 2) (992 * sigmaPE 37 1 * sigmaPE 71 2) 12 105 = true := by
  decide +kernel
private lemma cert_12_f :
    checkQ1Inner (525 * 37 ^ 1 * 71 ^ 2) (992 * sigmaPE 37 1 * sigmaPE 71 2) 16 129 = true := by
  decide +kernel
private lemma cert_12_g :
    checkQ1Blocks (525 * 37 ^ 1 * 71 ^ 2) (992 * sigmaPE 37 1 * sigmaPE 71 2) 10 161 = true := by
  decide +kernel
private lemma cert_a1_b3p :
    checkExpMod 71 RP_B chkQ1 5 (525 * 37 ^ 1) (992 * sigmaPE 37 1) (71 ^ 3) (sigmaPE 71 3) = true := by
  decide +kernel
private lemma cert_a2p :
    checkExpMod 37 RP_A chkB 5 525 992 (37 ^ 2) (sigmaPE 37 2) = true := by
  decide +kernel

private lemma sigma2_gt14 {a b : ℕ} :
    14 < 992 * sigmaPE 37 a * sigmaPE 71 b := by
  have ha1 := sigmaPE_pos 37 a
  have hb1 := sigmaPE_pos 71 b
  have h1 : 0 < sigmaPE 37 a * sigmaPE 71 b := by positivity
  calc 14 < 992 := by norm_num
    _ ≤ 992 * (sigmaPE 37 a * sigmaPE 71 b) := Nat.le_mul_of_pos_right _ h1
    _ = 992 * sigmaPE 37 a * sigmaPE 71 b := by ring

private lemma dispatch_certs {Δ a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 14)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1_lo : 73 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3) (hq4o : Odd q4)
    (hn_lt : 525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hsz_a : 525 * 37 ^ a * RP_A < LIMIT)
    (hsz_b : 525 * 37 ^ a * 71 ^ b * RP_B < LIMIT)
    (hdef_a : 992 * sigmaPE 37 a < 2 * (525 * 37 ^ a))
    (hdef_b : 992 * sigmaPE 37 a * sigmaPE 71 b < 2 * (525 * 37 ^ a * 71 ^ b))
    (hdef_M1 : 992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 <
      2 * (525 * 37 ^ a * 71 ^ b * q1 ^ e1))
    (hdef_M2 : 992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2))
    (hdef_M2q3 : 992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) <
      2 * (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3))
    (hdef_M3 : 992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 <
      2 * (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3))
    (hdef_M3q4 : 2 ≤ e4 →
      992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) <
      2 * (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4))
    (hnd_a : badSE (sigmaPE 37 a) = false)
    (hnd_b : badSE (sigmaPE 71 b) = false)
    (hnd_1 : badSE (sigmaPE q1 e1) = false)
    (hnd_2 : badSE (sigmaPE q2 e2) = false)
    (hnd_3 : badSE (sigmaPE q3 e3) = false)
    (h7 : 7 ∣ 992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 → Δ = 14)
    (hdelta : 992 * sigmaPE 37 a * sigmaPE 71 b *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 =
      2 * (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) + Δ) :
    False := by
  have hBad_b : ∀ Pb Sb, chkQ1 Pb Sb = true →
      (Pb = 525 * 37 ^ a * 71 ^ b ∧ Sb = 992 * sigmaPE 37 a * sigmaPE 71 b → False) := by
    intro Pb Sb hq ⟨hP, hS⟩
    subst hP; subst hS
    exact checkQ1Blocks_sound hΔ_mem sigma2_gt14 (by norm_num) (by norm_num) hq
      q1 e1 q2 e2 q3 e3 q4 e4 hq1_lo hq1_lo hq12 hq23 hq34 hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o
      he1 he2 he3 he4 hn_lt hdef_M1 hdef_M2 hdef_M2q3 hdef_M3 hdef_M3q4 hnd_1 hnd_2 hnd_3 h7 hdelta
  have hBad_a : ∀ Pa Sa, chkB Pa Sa = true →
      (Pa = 525 * 37 ^ a ∧ Sa = 992 * sigmaPE 37 a → False) := by
    intro Pa Sa hcb ⟨hP, hS⟩
    have hcb' : checkExpMod 71 RP_B chkQ1 6 Pa Sa (71 ^ 1) (sigmaPE 71 1) = true := by
      simpa [chkB, pow_one, sigmaPE_one] using hcb
    subst hP; subst hS
    exact checkExpMod_sound (p := 71) (rp := RP_B) (by norm_num) hBad_b hcb' b hb hsz_b hdef_b hnd_b ⟨rfl, rfl⟩
  by_cases ha1 : a = 1
  · subst ha1
    by_cases hb1 : b = 1
    · subst hb1
      have hbad71 : badSE (sigmaPE 71 1) = true := by decide
      exact Bool.false_ne_true (hnd_b.symm.trans hbad71)
    · by_cases hb2 : b = 2
      · subst hb2
        by_cases h1 : q1 < 97
        · exact checkQ1Inner_refute hΔ_mem sigma2_gt14 (by norm_num) cert_12_a hq1_lo (by omega)
            hq1_lo hq12 hq23 hq34 hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o he1 he2 he3 he4
            hn_lt hdef_M1 hdef_M2 hdef_M2q3 hdef_M3 hdef_M3q4 hnd_1 hnd_2 hnd_3 h7 hdelta
        · by_cases h2 : q1 < 99
          · exact checkQ1Inner_refute hΔ_mem sigma2_gt14 (by norm_num) cert_12_b (by omega) (by omega)
              hq1_lo hq12 hq23 hq34 hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o he1 he2 he3 he4
              hn_lt hdef_M1 hdef_M2 hdef_M2q3 hdef_M3 hdef_M3q4 hnd_1 hnd_2 hnd_3 h7 hdelta
          · by_cases h3 : q1 < 103
            · exact checkQ1Inner_refute hΔ_mem sigma2_gt14 (by norm_num) cert_12_c (by omega) (by omega)
                hq1_lo hq12 hq23 hq34 hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o he1 he2 he3 he4
                hn_lt hdef_M1 hdef_M2 hdef_M2q3 hdef_M3 hdef_M3q4 hnd_1 hnd_2 hnd_3 h7 hdelta
            · by_cases h4 : q1 < 105
              · exact checkQ1Inner_refute hΔ_mem sigma2_gt14 (by norm_num) cert_12_d (by omega) (by omega)
                  hq1_lo hq12 hq23 hq34 hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o he1 he2 he3 he4
                  hn_lt hdef_M1 hdef_M2 hdef_M2q3 hdef_M3 hdef_M3q4 hnd_1 hnd_2 hnd_3 h7 hdelta
              · by_cases h5 : q1 < 129
                · exact checkQ1Inner_refute hΔ_mem sigma2_gt14 (by norm_num) cert_12_e (by omega) (by omega)
                    hq1_lo hq12 hq23 hq34 hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o he1 he2 he3 he4
                    hn_lt hdef_M1 hdef_M2 hdef_M2q3 hdef_M3 hdef_M3q4 hnd_1 hnd_2 hnd_3 h7 hdelta
                · by_cases h6 : q1 < 161
                  · exact checkQ1Inner_refute hΔ_mem sigma2_gt14 (by norm_num) cert_12_f (by omega) (by omega)
                      hq1_lo hq12 hq23 hq34 hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o he1 he2 he3 he4
                      hn_lt hdef_M1 hdef_M2 hdef_M2q3 hdef_M3 hdef_M3q4 hnd_1 hnd_2 hnd_3 h7 hdelta
                  · exact checkQ1Blocks_sound hΔ_mem sigma2_gt14 (by norm_num) (by norm_num) cert_12_g
                      q1 e1 q2 e2 q3 e3 q4 e4 (by omega) hq1_lo hq12 hq23 hq34 hq1p hq2p hq3p hq4p
                      hq1o hq2o hq3o hq4o he1 he2 he3 he4 hn_lt hdef_M1 hdef_M2 hdef_M2q3 hdef_M3 hdef_M3q4
                      hnd_1 hnd_2 hnd_3 h7 hdelta
      · exact checkExpMod_sound (p := 71) (rp := RP_B) (by norm_num) hBad_b cert_a1_b3p b (by omega) hsz_b hdef_b hnd_b ⟨rfl, rfl⟩
  · exact checkExpMod_sound (p := 37) (rp := RP_A) (by norm_num) hBad_a cert_a2p a (by omega) hsz_a hdef_a hnd_a ⟨rfl, rfl⟩

private lemma mul_rp_lt {M p e r L : ℕ} (he : 1 ≤ e) (h : M * p ^ e * r < L) :
    M * (p * r) < L :=
  lt_of_le_of_lt
    (calc M * (p * r) ≤ M * (p ^ e * r) :=
            Nat.mul_le_mul_left M (Nat.mul_le_mul_right r (le_pow_of_pos p he))
      _ = M * p ^ e * r := (mul_assoc M (p ^ e) r).symm)
    h

private lemma close_box {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1_lo : 73 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3) (hq4o : Odd q4)
    (hn_lt : 525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hw : (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors,
      x.Deficient) : False := by
  rcases delta_in_two_of_box ha hb he1 he2 he3 he4 hq1p hq2p hq3p hq4p hq1_lo hq12 hq23 hq34
    hq1o hq2o hq3o hq4o hn_lt hw hdef with ⟨Δ, hΔ_mem, hdelta⟩
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hq4_pos : 0 < q4 := by omega
  have hnd37 : ¬ 37 ∣ 525 := ndvd_525_of_gt7 prime_37 (by omega)
  have hndq1 : ¬ q1 ∣ 525 * 37 ^ a * 71 ^ b := ndvd_prefix2_of_gt71 hq1p (by omega)
  have hndq2 : ¬ q2 ∣ 525 * 37 ^ a * 71 ^ b * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix2_of_gt71 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hndq3 : ¬ q3 ∣ 525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix2_of_gt71 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hndq4 : ¬ q4 ∣ 525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    ndvd_mul2 hq4p
      (ndvd_mul2 hq4p
        (ndvd_mul2 hq4p (ndvd_prefix2_of_gt71 hq4p (by omega)) (ndvd_pow hq4p hq1p (by omega) e1))
        (ndvd_pow hq4p hq2p (by omega) e2))
      (ndvd_pow hq4p hq3p (by omega) e3)
  have hsig_a : ∑ x ∈ (525 * 37 ^ a).divisors, x = 992 * sigmaPE 37 a := by
    rw [sig_mul_pow prime_37 hnd37 a, sig_525]
  have hsig_b : ∑ x ∈ (525 * 37 ^ a * 71 ^ b).divisors, x = 992 * sigmaPE 37 a * sigmaPE 71 b := sig_prefix2
  have hsig_M1 : ∑ x ∈ (525 * 37 ^ a * 71 ^ b * q1 ^ e1).divisors, x =
      992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 := by
    rw [sig_mul_pow hq1p hndq1 e1, hsig_b]
  have hsig_M2 : ∑ x ∈ (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2).divisors, x =
      992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 := by
    rw [sig_mul_pow hq2p hndq2 e2, hsig_M1]
  have hsig_M3 : ∑ x ∈ (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors, x =
      992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    rw [sig_mul_pow hq3p hndq3 e3, hsig_M2]
  have hsig_n : ∑ x ∈ (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).divisors, x =
      992 * sigmaPE 37 a * sigmaPE 71 b *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
    rw [sig_mul_pow hq4p hndq4 e4, hsig_M3]
  rw [hsig_n] at hdelta
  let SIG := 992 * sigmaPE 37 a * sigmaPE 71 b *
    sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4
  let N := 525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4
  have ha_eq : 37 ^ a = 37 * 37 ^ (a - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
  have hb_eq : 71 ^ b = 71 * 71 ^ (b - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  have h7_N : 7 ∣ N :=
    ⟨75 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by dsimp only [N]; ring⟩
  have hnd_div : ∀ m, m ∣ N → ¬ m ∣ Δ → ¬ m ∣ SIG := by
    intro m hmN hmΔ hmS
    exact hmΔ ((Nat.dvd_add_right (dvd_mul_of_dvd_right hmN 2)).mp (hdelta ▸ hmS))
  have hnd_3 : ¬ 3 ∣ SIG := hnd_div 3
    ⟨175 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by dsimp only [N]; ring⟩
    (by rcases hΔ_mem with rfl | rfl <;> omega)
  have hnd_5 : ¬ 5 ∣ SIG := hnd_div 5
    ⟨105 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by dsimp only [N]; ring⟩
    (by rcases hΔ_mem with rfl | rfl <;> omega)
  have hnd_37 : ¬ 37 ∣ SIG := hnd_div 37
    ⟨525 * 37 ^ (a - 1) * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by dsimp only [N]; rw [ha_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl <;> omega)
  have hnd_71 : ¬ 71 ∣ SIG := hnd_div 71
    ⟨525 * 37 ^ a * 71 ^ (b - 1) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by dsimp only [N]; rw [hb_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl <;> omega)
  have hbad_factor : ∀ x, x ∣ SIG → badSE x = false := fun x hx =>
    badSE_false_of_ndvd (fun h => hnd_3 (dvd_trans h hx)) (fun h => hnd_5 (dvd_trans h hx))
      (fun h => hnd_37 (dvd_trans h hx)) (fun h => hnd_71 (dvd_trans h hx))
  have hnd_a : badSE (sigmaPE 37 a) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _)
  have hnd_b : badSE (sigmaPE 71 b) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
  have hnd_1 : badSE (sigmaPE q1 e1) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have hnd_2 : badSE (sigmaPE q2 e2) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hnd_3 : badSE (sigmaPE q3 e3) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h7_S3 : 7 ∣ 992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 → Δ = 14 := by
    intro h7s
    have h7S : 7 ∣ SIG := dvd_mul_of_dvd_left h7s _
    have h7Δ : 7 ∣ Δ := (Nat.dvd_add_right (dvd_mul_of_dvd_right h7_N 2)).mp (hdelta ▸ h7S)
    rcases hΔ_mem with rfl | rfl <;> omega
  -- Proper-divisor deficiencies at every prefix level
  have h71g : 2 ≤ 71 ^ b := le_trans (by norm_num) (le_pow_of_pos 71 hb)
  have hq4g : 2 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
  have hdef_a : 992 * sigmaPE 37 a < 2 * (525 * 37 ^ a) := by
    rw [← hsig_a]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h71g (by positivity : 0 < q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by ring)
  have hdef_b : 992 * sigmaPE 37 a * sigmaPE 71 b < 2 * (525 * 37 ^ a * 71 ^ b) := by
    rw [← hsig_b]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_M1 : 992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 <
      2 * (525 * 37 ^ a * 71 ^ b * q1 ^ e1) := by
    rw [← hsig_M1]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_M2 : 992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2) := by
    rw [← hsig_M2]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q3 ^ e3)) (by ring)
  have hdef_M2q3 : 992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) <
      2 * (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3) := by
    have hsig_M2q3 : ∑ x ∈ (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3).divisors, x =
        992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) := by
      have := sig_mul_pow hq3p hndq3 1
      rw [hsig_M2, show q3 ^ 1 = q3 from pow_one q3, sigmaPE_one] at this; exact this
    rw [← hsig_M2q3]
    have hp3 : q3 ^ e3 = q3 * q3 ^ (e3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he3, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q3 ^ (e3 - 1)))
      (by rw [hp3]; ring)
  have hdef_M3 : 992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 <
      2 * (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by
    rw [← hsig_M3]
    exact def_of_mul_factor hdef (by positivity) (by omega : 1 < q4 ^ e4) rfl
  have hdef_M3q4 : 2 ≤ e4 →
      992 * sigmaPE 37 a * sigmaPE 71 b * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) <
      2 * (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4) := by
    intro he4_ge2
    have hsig_M3q4 : ∑ x ∈ (525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4).divisors, x =
        992 * sigmaPE 37 a * sigmaPE 71 b *
          sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) := by
      have := sig_mul_pow hq4p hndq4 1
      rw [hsig_M3, show q4 ^ 1 = q4 from pow_one q4, sigmaPE_one] at this; exact this
    rw [← hsig_M3q4]
    have hp4 : q4 ^ e4 = q4 * q4 ^ (e4 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he4, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (lt_of_lt_of_le (by omega) (le_pow_of_pos q4 (show 1 ≤ e4 - 1 by omega)))
      (by rw [hp4]; ring)
  -- Size lower bounds for nested checkExpMod calls
  have htail_ge : TAIL_MIN ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
    have h1 : 73 ≤ q1 ^ e1 := le_trans hq1_lo (le_pow_of_pos q1 he1)
    have h2 : 75 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
    have h3 : 77 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have h4 : 79 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
    have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    dsimp only [TAIL_MIN]; omega
  have hsz_b : 525 * 37 ^ a * 71 ^ b * RP_B < LIMIT := by
    have hmul := Nat.mul_le_mul_left (525 * 37 ^ a * 71 ^ b) htail_ge
    have hassoc : 525 * 37 ^ a * 71 ^ b * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
        525 * 37 ^ a * 71 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
    exact lt_of_le_of_lt (hassoc ▸ hmul) hn_lt
  have hsz_a : 525 * 37 ^ a * RP_A < LIMIT := mul_rp_lt hb hsz_b
  exact dispatch_certs hΔ_mem ha hb he1 he2 he3 he4 hq1p hq2p hq3p hq4p hq1_lo hq12 hq23 hq34
    hq1o hq2o hq3o hq4o hn_lt hsz_a hsz_b hdef_a hdef_b hdef_M1 hdef_M2 hdef_M2q3 hdef_M3 hdef_M3q4
    hnd_a hnd_b hnd_1 hnd_2 hnd_3 h7_S3 hdelta

private lemma h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro xs ys ⟨hxs, hys, hylen⟩ _
  dsimp only
  intro hn_lt hw hdef
  rcases xs with _ | ⟨x3, _ | ⟨x5, _ | ⟨x7, _ | ⟨x37, _ | ⟨x71, _ | _⟩⟩⟩⟩⟩
  all_goals try (simp at hxs; done)
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  rcases hxs with ⟨⟨_, h3eq, _, h3fix⟩, ⟨_, h5eq, _, h5fix⟩, ⟨_, h7eq, _, h7fix⟩,
    ⟨_, h37eq, ha, _⟩, ⟨_, h71eq, hb, _⟩⟩
  rcases ys with _ | ⟨y1, ys1⟩; · simp at hylen
  rcases ys1 with _ | ⟨y2, ys2⟩; · simp at hylen
  rcases ys2 with _ | ⟨y3, ys3⟩; · simp at hylen
  rcases ys3 with _ | ⟨y4, ys4⟩; · simp at hylen
  rcases ys4 with _ | ⟨_, _⟩; swap; · simp at hylen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1p, hq1o, he1, hq12, _, hq2p, hq2o, he2, hq23, _, hq3p, hq3o, he3,
    hq34, _, hq4p, hq4o, he4, _⟩
  have h3e : x3.2 = 1 := (h3fix trivial).symm
  have h5e : x5.2 = 2 := (h5fix trivial).symm
  have h7e : x7.2 = 1 := (h7fix trivial).symm
  have hn_eq :
      (([x3, x5, x7, x37, x71] ++ [y1, y2, y3, y4]).map fun (p, e) => p ^ e).prod =
        525 * 37 ^ x37.2 * 71 ^ x71.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← h3eq, ← h5eq, ← h7eq, ← h37eq, ← h71eq,
      h3e, h5e, h7e]
    ring
  rw [hn_eq] at hn_lt hw hdef
  exact close_box ha hb he1 he2 he3 he4 hq1p hq2p hq3p hq4p hq1_lo hq12 hq23 hq34
    hq1o hq2o hq3o hq4o hn_lt hw hdef

end Erdos470Cutoff73H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 :=
  Erdos470Cutoff73H2.h2_proof
