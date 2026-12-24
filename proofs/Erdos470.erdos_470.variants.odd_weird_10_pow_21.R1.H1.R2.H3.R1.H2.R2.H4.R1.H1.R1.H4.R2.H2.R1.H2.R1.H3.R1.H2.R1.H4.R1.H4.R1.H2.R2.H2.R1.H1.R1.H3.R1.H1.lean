import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.R2.H2.R1.H1.R1.H3.R1.H1:
-- hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.R2.H2.R1.H1.R1.H3.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- establishes a new 2025 = 3⁴·5² GoodCov interval-lifting base (4 gaps {2, 7, 11, 22})
-- with a certified small-M₂ deficiency check (D₂ ≥ 60) and 4-delta exact-excess refutation,
-- adapting the audited lifting and nested 3-tail architecture from @bdolan02's accepted
-- cutoff 49 H2 and cutoff 69 H2 (3591 template) proofs.

/-!
# Closure of `[(3,4,true),(5,2,false),(23,1,false),(37,1,false)]`, Cutoff 39, 3 Tails (`n < 10^21`)

Proves `H1`: no primitive abundant odd weird number `n < 10^21` has prime factorization
`81 · 5^a · 23^b · 37^c · q₁^e₁ · q₂^e₂ · q₃^e₃` with `a ≥ 2`, `b, c, e₁, e₂, e₃ ≥ 1`,
and odd primes `39 ≤ q₁ < q₂ < q₃` (so `41 ≤ q₁`).

1. **Uniform lower bound `137 ≤ q₁` and abundance upper bound `70 · Δ < n`:**
   - Monotonicity of `σ(p^e)/p^e` gives `3420912 · P ≤ 1723275 · S_P` for every prefix
     `P = 81 · 5^a · 23^b · 37^c`, so proper-divisor deficiency of `P · q₁` forces `134 ≤ q₁`
     (hence `137 ≤ q₁` by primality/oddness, `141 ≤ q₃`, and `70 · Δ < n`).
   - When `a ≥ 3`, the same bound gives `966 ≤ q₁`.
2. **Unified `GoodCov` divisor-sum lifting from `2025 = 81 · 25`:**
   - Certifies `GoodCov (2025).divisors 1703` with only four gaps `{2, 7, 11, 22}`.
   - Lifts `5^(a-2)` (`res5_cover` on `81`, `B = 12`) via `goodCov_mul_res_pow` (`23p + B ≤ U`),
     then lifts `23^b, 37^c, q₁^e₁, q₂^e₂, q₃^e₃` via `goodCov_mul_prime_pow` (`24p + 21 ≤ U`).
   - For `q₃`, `M₂ ≥ 169,000,000,000` satisfies `24q₃ + 21 ≤ U₂` by size alone, while
     `M₂ < 169,000,000,000` forces `(a, b, c, e₁, e₂) = (2, 1, 1, 1, 1)` and `137 ≤ q₁ ≤ 410`,
     where a compact `decide +kernel` lemma (`cert_small_M2`) certifies `60 ≤ 2M₂ - S₂`,
     forcing `30q₃ < M₂` and hence `24q₃ + 21 ≤ U₂`.
   - Thus `2025 · Uₙ = 1703 · n > 2025 · Δ`, forcing `Δ ∈ {2, 7, 11, 22}`.
3. **Modular collapse and 4-shard refutation:**
   - Since `3, 5, 23, 37 ∣ n` and none divides any `Δ ∈ {2, 7, 11, 22}`, none divides any
     `sigmaPE p k` (`badSE`), immediately killing `b = 1` (`3 ∣ 24 = σ(23)`) and `a ≥ 3`
     (`3 ∣ σ(5³)` and abundancy of `81 · 5⁴ · 23² · 37`), leaving only 7 prefixes (`4,354`
     `checkQ3_all` calls total), verified via four compact `decide +kernel` shards.
-/

namespace Erdos470Cutoff39H1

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
  s == 2 || s == 7 || s == 11 || s == 22

private lemma isGap_false_of_ge23 {s : ℕ} (hs : 23 ≤ s) : isGap s = false := by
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

private def seed8List : List ℕ := [1, 3, 5, 9, 15, 25, 27, 45]

private def extra6List : List ℕ := [75, 81, 135, 225, 405, 675]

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

private lemma base2025_goodCov : GoodCov (2025 : ℕ).divisors 1703 := by
  have hchk : checkInsertChain 107 extra6List = true := by decide
  have hnd : extra6List.Nodup := by decide
  have hdisj : ∀ d ∈ extra6List, d ∉ seed8List.toFinset := by decide
  have hsum : 107 + extra6List.sum = 1703 := by decide
  have hcov := goodCov_chain seed8_goodCov (le_refl 107) hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed8List.toFinset ∪ extra6List.toFinset ⊆ (2025 : ℕ).divisors := by
    have hall : (seed8List ++ extra6List).all (fun d => decide (2025 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed8List ++ extra6List := by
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
    ∀ j < 5, ∃ s ≤ 12, s % 5 = j ∧ HasSum (81 : ℕ).divisors s :=
  resCover_of_table (by norm_num) (by decide : checkResTable 81 5 12 res5Tbl = true)

/- ### 3. Prime facts, uniform `137 ≤ q₁`, small-`M₂` check, and `Δ ∈ {2, 7, 11, 22}` -/

private lemma prime_3 : (3 : ℕ).Prime := by norm_num
private lemma prime_5 : (5 : ℕ).Prime := by norm_num
private lemma prime_23 : (23 : ℕ).Prime := by norm_num
private lemma prime_37 : (37 : ℕ).Prime := by norm_num

private lemma sig_81 : ∑ d ∈ (81 : ℕ).divisors, d = 121 := by decide

private lemma ndvd_81_of_ne3 {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) : ¬ p ∣ 81 := by
  simpa using ndvd_pow hp prime_3 hne 4

private lemma sig_prefix3 {a b c : ℕ} :
    ∑ x ∈ (81 * 5 ^ a * 23 ^ b * 37 ^ c).divisors, x =
      121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c := by
  have h5 : ¬ 5 ∣ 81 := ndvd_81_of_ne3 prime_5 (by omega)
  have h23 : ¬ 23 ∣ 81 * 5 ^ a :=
    ndvd_mul2 prime_23 (ndvd_81_of_ne3 prime_23 (by omega)) (ndvd_pow prime_23 prime_5 (by omega) a)
  have h37 : ¬ 37 ∣ 81 * 5 ^ a * 23 ^ b :=
    ndvd_mul2 prime_37
      (ndvd_mul2 prime_37 (ndvd_81_of_ne3 prime_37 (by omega)) (ndvd_pow prime_37 prime_5 (by omega) a))
      (ndvd_pow prime_37 prime_23 (by omega) b)
  rw [sig_mul_pow prime_37 h37 c, sig_mul_pow prime_23 h23 b, sig_mul_pow prime_5 h5 a, sig_81]

private lemma ndvd_prefix3_of_gt37 {a b c q : ℕ} (hq : q.Prime) (hgt : 37 < q) :
    ¬ q ∣ 81 * 5 ^ a * 23 ^ b * 37 ^ c :=
  ndvd_mul2 hq
    (ndvd_mul2 hq
      (ndvd_mul2 hq (ndvd_81_of_ne3 hq (by omega)) (ndvd_pow hq prime_5 (by omega) a))
      (ndvd_pow hq prime_23 (by omega) b))
    (ndvd_pow hq prime_37 (by omega) c)

private lemma gap_four {Δ : ℕ} (hgap : isGap Δ = true) :
    Δ = 2 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 22 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with ((h | h) | h) | h <;> omega

private def badQ (q : ℕ) : Bool :=
  q % 3 == 0 || q % 5 == 0 || q % 7 == 0 || q % 11 == 0 || q % 13 == 0 ||
  q % 17 == 0 || q % 19 == 0 || q % 23 == 0 || q % 29 == 0 || q % 31 == 0 || q % 37 == 0

private lemma badQ_false_of_prime {q : ℕ} (hq : q.Prime) (hgt : 37 < q) : badQ q = false := by
  have nd : ∀ p, 1 < p → p ≤ 37 → q % p ≠ 0 := by
    intro p hp1 hp2 h0
    rcases hq.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  simp only [badQ, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nd 3 (by omega) (by omega), nd 5 (by omega) (by omega)⟩,
    nd 7 (by omega) (by omega)⟩, nd 11 (by omega) (by omega)⟩,
    nd 13 (by omega) (by omega)⟩, nd 17 (by omega) (by omega)⟩,
    nd 19 (by omega) (by omega)⟩, nd 23 (by omega) (by omega)⟩,
    nd 29 (by omega) (by omega)⟩, nd 31 (by omega) (by omega)⟩,
    nd 37 (by omega) (by omega)⟩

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



private lemma q1_ge_137_of_box {a b c q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he1 : 1 ≤ e1) (_he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq1o : Odd q1) (hq1_lo : 41 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hdef : ∀ x ∈ (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors,
      x.Deficient) : 137 ≤ q1 := by
  set P := 81 * 5 ^ a * 23 ^ b * 37 ^ c
  set SP := 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hndq1 : ¬ q1 ∣ P := ndvd_prefix3_of_gt37 hq1p (by omega)
  have hsig_Pq1 : ∑ x ∈ (P * q1).divisors, x = SP * (q1 + 1) := by
    have := sig_mul_pow hq1p hndq1 1
    rw [sig_prefix3, show q1 ^ 1 = q1 from pow_one q1, sigmaPE_one] at this
    exact this
  have hq1_eq : q1 ^ e1 = q1 * q1 ^ (e1 - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
  have hq3g : 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
  have hdef_Pq1 : SP * (q1 + 1) < 2 * (P * q1) := by
    rw [← hsig_Pq1]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq3g (by positivity : 0 < q1 ^ (e1 - 1) * q2 ^ e2))
      (by dsimp only [P]; rw [hq1_eq]; ring)
  have hm5 : 31 * 5 ^ a ≤ 25 * sigmaPE 5 a := by
    have := sigmaPE_ratio_mono (p := 5) (by norm_num) ha
    have h1 : sigmaPE 5 2 = 31 := by decide
    have h2 : 5 ^ 2 = 25 := by norm_num
    rw [h1, h2] at this; linarith
  have hm23 : 24 * 23 ^ b ≤ 23 * sigmaPE 23 b := by
    have := sigmaPE_ratio_mono (p := 23) (by norm_num) hb
    have h1 : sigmaPE 23 1 = 24 := by decide
    have h2 : 23 ^ 1 = 23 := by norm_num
    rw [h1, h2] at this; linarith
  have hm37 : 38 * 37 ^ c ≤ 37 * sigmaPE 37 c := by
    have := sigmaPE_ratio_mono (p := 37) (by norm_num) hc
    have h1 : sigmaPE 37 1 = 38 := by decide
    have h2 : 37 ^ 1 = 37 := by norm_num
    rw [h1, h2] at this; linarith
  have hratio : 3420912 * P ≤ 1723275 * SP := by
    have h12 := Nat.mul_le_mul hm5 hm23
    have h123 := Nat.mul_le_mul h12 hm37
    have h4 := Nat.mul_le_mul_left (121 * 81) h123
    dsimp only [P, SP]
    linarith
  have hmul1 : 3420912 * P * (q1 + 1) ≤ 1723275 * (SP * (q1 + 1)) := by
    have := Nat.mul_le_mul_right (q1 + 1) hratio; linarith
  have hmul2 : 1723275 * (SP * (q1 + 1)) < 1723275 * (2 * (P * q1)) :=
    Nat.mul_lt_mul_of_pos_left hdef_Pq1 (by norm_num)
  have hP_pos : 0 < P := by positivity
  have hlt : 3420912 * (q1 + 1) * P < 2 * 1723275 * q1 * P := by linarith
  have hlt' : 3420912 * (q1 + 1) < 2 * 1723275 * q1 := Nat.lt_of_mul_lt_mul_right hlt
  have h135 : q1 ≠ 135 := by intro h; rw [h] at hq1p; exact absurd hq1p (by norm_num)
  rcases hq1o with ⟨k, hk⟩
  omega

private lemma q1_ge_966_of_a_ge_3 {a b c q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he1 : 1 ≤ e1) (_he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq1_lo : 41 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hdef : ∀ x ∈ (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors,
      x.Deficient) : 966 ≤ q1 := by
  set P := 81 * 5 ^ a * 23 ^ b * 37 ^ c
  set SP := 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hndq1 : ¬ q1 ∣ P := ndvd_prefix3_of_gt37 hq1p (by omega)
  have hsig_Pq1 : ∑ x ∈ (P * q1).divisors, x = SP * (q1 + 1) := by
    have := sig_mul_pow hq1p hndq1 1
    rw [sig_prefix3, show q1 ^ 1 = q1 from pow_one q1, sigmaPE_one] at this
    exact this
  have hq1_eq : q1 ^ e1 = q1 * q1 ^ (e1 - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
  have hq3g : 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
  have hdef_Pq1 : SP * (q1 + 1) < 2 * (P * q1) := by
    rw [← hsig_Pq1]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq3g (by positivity : 0 < q1 ^ (e1 - 1) * q2 ^ e2))
      (by dsimp only [P]; rw [hq1_eq]; ring)
  have hm5 : 156 * 5 ^ a ≤ 125 * sigmaPE 5 a := by
    have := sigmaPE_ratio_mono (p := 5) (by norm_num) ha
    have h1 : sigmaPE 5 3 = 156 := by decide
    have h2 : 5 ^ 3 = 125 := by norm_num
    rw [h1, h2] at this; linarith
  have hm23 : 24 * 23 ^ b ≤ 23 * sigmaPE 23 b := by
    have := sigmaPE_ratio_mono (p := 23) (by norm_num) hb
    have h1 : sigmaPE 23 1 = 24 := by decide
    have h2 : 23 ^ 1 = 23 := by norm_num
    rw [h1, h2] at this; linarith
  have hm37 : 38 * 37 ^ c ≤ 37 * sigmaPE 37 c := by
    have := sigmaPE_ratio_mono (p := 37) (by norm_num) hc
    have h1 : sigmaPE 37 1 = 38 := by decide
    have h2 : 37 ^ 1 = 37 := by norm_num
    rw [h1, h2] at this; linarith
  have hratio : 17214912 * P ≤ 8616375 * SP := by
    have h12 := Nat.mul_le_mul hm5 hm23
    have h123 := Nat.mul_le_mul h12 hm37
    have h4 := Nat.mul_le_mul_left (121 * 81) h123
    dsimp only [P, SP]
    linarith
  have hmul1 : 17214912 * P * (q1 + 1) ≤ 8616375 * (SP * (q1 + 1)) := by
    have := Nat.mul_le_mul_right (q1 + 1) hratio; linarith
  have hmul2 : 8616375 * (SP * (q1 + 1)) < 8616375 * (2 * (P * q1)) :=
    Nat.mul_lt_mul_of_pos_left hdef_Pq1 (by norm_num)
  have hP_pos : 0 < P := by positivity
  have hlt : 17214912 * (q1 + 1) * P < 2 * 8616375 * q1 * P := by linarith
  have hlt' : 17214912 * (q1 + 1) < 2 * 8616375 * q1 := Nat.lt_of_mul_lt_mul_right hlt
  omega

private def checkSmallM2Q2 (M1 S1 : ℕ) : ℕ → ℕ → Bool
  | 0, q2 => decide (169000000000 ≤ M1 * q2)
  | k + 1, q2 =>
      if 169000000000 ≤ M1 * q2 then true
      else (badQ q2 || decide (2 * (M1 * q2) ≤ S1 * (q2 + 1)) ||
            decide (60 ≤ 2 * (M1 * q2) - S1 * (q2 + 1))) &&
           checkSmallM2Q2 M1 S1 k (q2 + 2)

private lemma checkSmallM2Q2_sound {M1 S1 k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkSmallM2Q2 M1 S1 k qStart = true) :
    ∀ q2, qStart ≤ q2 → q2.Prime → 37 < q2 → Odd q2 →
      M1 * q2 < 169000000000 → S1 * (q2 + 1) < 2 * (M1 * q2) →
      60 ≤ 2 * (M1 * q2) - S1 * (q2 + 1) := by
  induction k generalizing qStart with
  | zero =>
    intro q2 hle _ _ _ hlt _
    simp only [checkSmallM2Q2, decide_eq_true_eq] at hchk
    have : M1 * qStart ≤ M1 * q2 := Nat.mul_le_mul_left M1 hle
    omega
  | succ k ih =>
    intro q2 hle hq2p hq2gt hq2o hlt hdef
    simp only [checkSmallM2Q2] at hchk
    by_cases hlim : 169000000000 ≤ M1 * qStart
    · have : M1 * qStart ≤ M1 * q2 := Nat.mul_le_mul_left M1 hle
      omega
    · rw [if_neg hlim, Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hle with rfl | hgt
      · have hstep := hchk.1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
        have hbq : badQ qStart = false := badQ_false_of_prime hq2p hq2gt
        rcases hstep with (h | h) | h
        · exact absurd (hbq.symm.trans h) Bool.false_ne_true
        · omega
        · exact h
      · have hq2_mod : q2 % 2 = 1 := by rcases hq2o with ⟨m, hm⟩; omega
        exact ih (by omega) hchk.2 q2 (by omega) hq2p hq2gt hq2o hlt hdef

private def checkSmallM2Q1 : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, q1 =>
      (badQ q1 || decide (2 * (1723275 * q1) ≤ 3420912 * (q1 + 1)) ||
        checkSmallM2Q2 (1723275 * q1) (3420912 * (q1 + 1)) 290 (q1 + 2)) &&
      checkSmallM2Q1 k (q1 + 2)

private lemma checkSmallM2Q1_sound {k qStart : ℕ}
    (hqS_odd : qStart % 2 = 1) (hchk : checkSmallM2Q1 k qStart = true) :
    ∀ q1 q2, qStart ≤ q1 → q1 < qStart + 2 * k → q1 + 2 ≤ q2 →
      q1.Prime → q2.Prime → 37 < q1 → Odd q1 → Odd q2 →
      1723275 * q1 * q2 < 169000000000 →
      3420912 * (q1 + 1) < 2 * (1723275 * q1) →
      3420912 * (q1 + 1) * (q2 + 1) < 2 * (1723275 * q1 * q2) →
      60 ≤ 2 * (1723275 * q1 * q2) - 3420912 * (q1 + 1) * (q2 + 1) := by
  induction k generalizing qStart with
  | zero => intro q1 _ h1 h2; omega
  | succ k ih =>
    intro q1 q2 hlo hhi hq12 hq1p hq2p hq1gt hq1o hq2o hlt hdef1 hdef2
    simp only [checkSmallM2Q1, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · have hstep := hchk.1
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
      have hbq : badQ qStart = false := badQ_false_of_prime hq1p hq1gt
      rcases hstep with (h | h) | h
      · exact absurd (hbq.symm.trans h) Bool.false_ne_true
      · omega
      · exact checkSmallM2Q2_sound (by omega) h q2 hq12 hq2p (by omega) hq2o hlt hdef2
    · have hq1_mod : q1 % 2 = 1 := by rcases hq1o with ⟨m, hm⟩; omega
      exact ih (by omega) hchk.2 q1 q2 (by omega) (by omega) hq12 hq1p hq2p hq1gt hq1o hq2o hlt hdef1 hdef2

private lemma cert_small_M2 : checkSmallM2Q1 138 137 = true := by decide +kernel

private lemma goodCov_n_of_box {a b c q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1o : Odd q1) (hq2o : Odd q2)
    (hq1_lo : 137 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hn_lt : 81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hw : (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).Weird)
    (hdef : ∀ x ∈ (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors,
      x.Deficient) :
    ∃ U, 2025 * U = 1703 * (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∧
      GoodCov (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors U := by
  have ha_eq : 5 ^ a = 25 * 5 ^ (a - 2) := by
    have h : a = 2 + (a - 2) := by omega
    conv_lhs => rw [h, pow_add]; norm_num
  have hM1_eq : 81 * 5 ^ a = 2025 * 5 ^ (a - 2) := by rw [ha_eq]; ring
  have h5p : 1 ≤ 5 ^ (a - 2) := Nat.one_le_pow _ _ (by norm_num)
  have h23p : 23 ≤ 23 ^ b := le_pow_of_pos 23 hb
  have h37p : 37 ≤ 37 ^ c := le_pow_of_pos 37 hc
  have hq1_pow : q1 ≤ q1 ^ e1 := le_pow_of_pos q1 he1
  have hq2_pow : q2 ≤ q2 ^ e2 := le_pow_of_pos q2 he2
  have hq3_pow : q3 ≤ q3 ^ e3 := le_pow_of_pos q3 he3
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  -- Lift 5^(a-2)
  have hcov1 : GoodCov (2025 * 5 ^ (a - 2)).divisors (1703 * 5 ^ (a - 2)) :=
    goodCov_mul_res_pow (by norm_num) prime_5 (by norm_num : 81 ∣ 2025)
      (by norm_num : ¬ 5 ∣ 81) res5_cover base2025_goodCov (by norm_num) (a - 2)
  rw [← hM1_eq] at hcov1
  set M1 := 81 * 5 ^ a
  set U1 := 1703 * 5 ^ (a - 2)
  have hU1_ge : 1703 ≤ U1 := Nat.le_mul_of_pos_right _ (by omega)
  -- Lift 23^b
  have hnd23 : ¬ 23 ∣ M1 :=
    ndvd_mul2 prime_23 (ndvd_81_of_ne3 prime_23 (by omega)) (ndvd_pow prime_23 prime_5 (by omega) a)
  have hcov2 : GoodCov (M1 * 23 ^ b).divisors (U1 * 23 ^ b) :=
    goodCov_mul_prime_pow (by positivity) prime_23 hnd23 hcov1 (by omega) b
  have hU2_ge : 39169 ≤ U1 * 23 ^ b := by
    have := Nat.mul_le_mul hU1_ge h23p; omega
  -- Lift 37^c
  have hnd37 : ¬ 37 ∣ M1 * 23 ^ b :=
    ndvd_mul2 prime_37
      (ndvd_mul2 prime_37 (ndvd_81_of_ne3 prime_37 (by omega)) (ndvd_pow prime_37 prime_5 (by omega) a))
      (ndvd_pow prime_37 prime_23 (by omega) b)
  have hcov3 : GoodCov (M1 * 23 ^ b * 37 ^ c).divisors (U1 * 23 ^ b * 37 ^ c) :=
    goodCov_mul_prime_pow (by positivity) prime_37 hnd37 hcov2 (by omega) c
  set P := M1 * 23 ^ b * 37 ^ c
  set U3 := U1 * 23 ^ b * 37 ^ c
  have hU3_ge : 1449253 ≤ U3 := by
    dsimp only [U3]
    have := Nat.mul_le_mul hU2_ge h37p; omega
  have hP_ge : 1723275 ≤ P := by
    have h1 : 81 * 25 ≤ M1 := by dsimp only [M1]; rw [ha_eq]; exact Nat.mul_le_mul_left 81 (Nat.le_mul_of_pos_right 25 (by omega))
    have h2 : 81 * 25 * 23 ≤ M1 * 23 ^ b := Nat.mul_le_mul h1 h23p
    have h3 : 81 * 25 * 23 * 37 ≤ P := Nat.mul_le_mul h2 h37p
    omega
  -- Helper: sig(n) = S_P * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3
  have hndq1 : ¬ q1 ∣ P := ndvd_prefix3_of_gt37 hq1p (by omega)
  have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix3_of_gt37 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hndq3 : ¬ q3 ∣ P * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix3_of_gt37 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  -- Lift step for q1: 24 * q1 + 21 ≤ U3
  have hstep_q1 : 24 * q1 + 21 ≤ U3 := by
    by_cases h211 : a = 2 ∧ b = 1 ∧ c = 1
    · rcases h211 with ⟨rfl, rfl, rfl⟩
      have hq1_le : q1 ≤ 410 := by
        by_contra hgt
        have hAb : 2 * (1723275 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
            3420912 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
          have h1 := abundant_lt_sigma hw.1
          have hsig : ∑ x ∈ (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors, x =
              3420912 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
            rw [sig_mul_pow hq3p hndq3 e3, sig_mul_pow hq2p hndq2 e2, sig_mul_pow hq1p hndq1 e1, sig_prefix3]
            have hval : 121 * sigmaPE 5 2 * sigmaPE 23 1 * sigmaPE 37 1 = 3420912 := by decide
            rw [hval]
          have hPval : P = 1723275 := by dsimp only [P, M1]; norm_num
          rw [hsig, hPval] at h1
          exact h1
        exact q1_stop_3_contra (by norm_num) (by norm_num) (by omega : 411 ≤ q1) hq12 hq23 (by norm_num) hAb
      omega
    · have h5fold : 5 * 1449253 ≤ U3 ∧ 5 * 1723275 ≤ P := by
        by_cases ha3 : 3 ≤ a
        · have h5a : 5 ≤ 5 ^ (a - 2) := le_pow_of_pos 5 (by omega)
          have hU1' : 1703 * 5 ≤ U1 := Nat.mul_le_mul_left 1703 h5a
          have hU2' : 1703 * 5 * 23 ≤ U1 * 23 ^ b := Nat.mul_le_mul hU1' h23p
          have hU3' : 1703 * 5 * 23 * 37 ≤ U3 := Nat.mul_le_mul hU2' h37p
          have hM1' : 81 * 25 * 5 ≤ M1 := by
            dsimp only [M1]; rw [ha_eq]
            have := Nat.mul_le_mul_left (81 * 25) h5a; linarith
          have hP' : 81 * 25 * 5 * 23 * 37 ≤ P := Nat.mul_le_mul (Nat.mul_le_mul hM1' h23p) h37p
          omega
        · by_cases hb2 : 2 ≤ b
          · have h23_2 : 529 ≤ 23 ^ b := by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 23) hb2; norm_num at this; exact this
            have hU2' : 1703 * 529 ≤ U1 * 23 ^ b := Nat.mul_le_mul hU1_ge h23_2
            have hU3' : 1703 * 529 * 37 ≤ U3 := Nat.mul_le_mul hU2' h37p
            have hM1' : 81 * 25 ≤ M1 := by
              dsimp only [M1]; rw [ha_eq]; exact Nat.mul_le_mul_left 81 (Nat.le_mul_of_pos_right 25 (by omega))
            have hP' : 81 * 25 * 529 * 37 ≤ P := Nat.mul_le_mul (Nat.mul_le_mul hM1' h23_2) h37p
            omega
          · have hc2 : 2 ≤ c := by omega
            have h37_2 : 1369 ≤ 37 ^ c := by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 37) hc2; norm_num at this; exact this
            have hU3' : 39169 * 1369 ≤ U3 := Nat.mul_le_mul hU2_ge h37_2
            have hM1' : 81 * 25 ≤ M1 := by
              dsimp only [M1]; rw [ha_eq]; exact Nat.mul_le_mul_left 81 (Nat.le_mul_of_pos_right 25 (by omega))
            have hP' : 81 * 25 * 23 * 1369 ≤ P := Nat.mul_le_mul (Nat.mul_le_mul hM1' h23p) h37_2
            omega
      have hq1_le : q1 ≤ 48779 := by
        by_contra h
        have h1 : 48780 ≤ q1 ^ e1 := le_trans (by omega) hq1_pow
        have h2 : 48782 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
        have h3 : 48784 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
        have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5fold.2 h1) h2) h3
        have hbig : LIMIT ≤ 5 * 1723275 * 48780 * 48782 * 48784 := by norm_num [LIMIT]
        have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT := hn_lt
        omega
      omega
  -- Lift q1^e1
  have hcov4 : GoodCov (P * q1 ^ e1).divisors (U3 * q1 ^ e1) :=
    goodCov_mul_prime_pow (by positivity) hq1p hndq1 hcov3 hstep_q1 e1
  have hU4_ge : 198547661 ≤ U3 * q1 ^ e1 := by
    have := Nat.mul_le_mul hU3_ge (le_trans hq1_lo hq1_pow); omega
  have hM1_ge : 236088675 ≤ P * q1 ^ e1 := by
    have := Nat.mul_le_mul hP_ge (le_trans hq1_lo hq1_pow); omega
  -- Size bound on q2
  have hq2_le : q2 ≤ 2058079 := by
    by_contra h
    have h2 : 2058080 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 2058082 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have hp3 := Nat.mul_le_mul (Nat.mul_le_mul hM1_ge h2) h3
    have hbig : LIMIT ≤ 236088675 * 2058080 * 2058082 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT := hn_lt
    omega
  -- Lift q2^e2
  have hcov5 : GoodCov (P * q1 ^ e1 * q2 ^ e2).divisors (U3 * q1 ^ e1 * q2 ^ e2) :=
    goodCov_mul_prime_pow (by positivity) hq2p hndq2 hcov4 (by omega) e2
  -- Ratio identity for M2 and U5
  have hMU1 : 2025 * U1 = 1703 * M1 := by
    dsimp only [U1, M1]; rw [ha_eq]; ring
  set M2 := P * q1 ^ e1 * q2 ^ e2
  set U5 := U3 * q1 ^ e1 * q2 ^ e2
  have hM2U5 : 2025 * U5 = 1703 * M2 := by
    dsimp only [U5, M2, U3, P]
    calc 2025 * (U1 * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2)
        = (2025 * U1) * (23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2) := by ring
      _ = (1703 * M1) * (23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2) := by rw [hMU1]
      _ = 1703 * (M1 * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2) := by ring
  -- Lift step for q3: 24 * q3 + 21 ≤ U5
  have hstep_q3 : 24 * q3 + 21 ≤ U5 := by
    by_cases hbigM2 : 169000000000 ≤ M2
    · have hM2q3 : M2 * q3 < LIMIT :=
        lt_of_le_of_lt (Nat.mul_le_mul_left M2 hq3_pow) hn_lt
      have hmul1 : 2025 * (24 * q3 + 21) * M2 < 2025 * (24 * LIMIT + 21 * M2) := by
        have h1 : 2025 * 24 * (M2 * q3) < 2025 * 24 * LIMIT :=
          Nat.mul_lt_mul_of_pos_left hM2q3 (by norm_num)
        have h2 : 2025 * (24 * q3 + 21) * M2 = 2025 * 24 * (M2 * q3) + 2025 * 21 * M2 := by ring
        have h3 : 2025 * (24 * LIMIT + 21 * M2) = 2025 * 24 * LIMIT + 2025 * 21 * M2 := by ring
        omega
      have hmul2 : 2025 * (24 * LIMIT + 21 * M2) ≤ 1703 * M2 * M2 := by
        have h1 : 2025 * 24 * LIMIT ≤ 1702 * 169000000000 * 169000000000 := by norm_num [LIMIT]
        have h2 : 1702 * 169000000000 * 169000000000 ≤ 1702 * M2 * M2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 1702 hbigM2) hbigM2
        have h3 : 2025 * 21 * M2 ≤ M2 * M2 :=
          Nat.mul_le_mul_right M2 (le_trans (by norm_num : 2025 * 21 ≤ 169000000000) hbigM2)
        have h4 : 2025 * (24 * LIMIT + 21 * M2) = 2025 * 24 * LIMIT + 2025 * 21 * M2 := by ring
        have h5 : 1703 * M2 * M2 = 1702 * M2 * M2 + M2 * M2 := by ring
        omega
      have hlt : 2025 * (24 * q3 + 21) * M2 < 2025 * U5 * M2 := by
        rw [hM2U5]; exact lt_of_lt_of_le hmul1 hmul2
      have hM2_pos : 0 < M2 := by positivity
      have hlt' := Nat.lt_of_mul_lt_mul_right hlt
      omega
    · have hsmallM2 : M2 < 169000000000 := by omega
      have ha2 : a = 2 := by
        by_contra hne
        have ha3 : 3 ≤ a := by omega
        have hq966 := q1_ge_966_of_a_ge_3 ha3 hb hc he1 he2 he3 hq1p (by omega) hq12 hq23 hdef
        have h5a : 5 ≤ 5 ^ (a - 2) := le_pow_of_pos 5 (by omega)
        have hM1' : 81 * 25 * 5 ≤ M1 := by
          dsimp only [M1]; rw [ha_eq]
          have := Nat.mul_le_mul_left (81 * 25) h5a; linarith
        have hP' : 8616375 ≤ P := by
          have := Nat.mul_le_mul (Nat.mul_le_mul hM1' h23p) h37p; omega
        have h1 : 966 ≤ q1 ^ e1 := le_trans hq966 hq1_pow
        have h2 : 968 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
        have := Nat.mul_le_mul (Nat.mul_le_mul hP' h1) h2
        omega
      have hb1 : b = 1 := by
        by_contra hne
        have hb2 : 2 ≤ b := by omega
        have h23_2 : 529 ≤ 23 ^ b := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 23) hb2; norm_num at this; exact this
        have hM1' : 81 * 25 ≤ M1 := by
          dsimp only [M1]; rw [ha_eq]; exact Nat.mul_le_mul_left 81 (Nat.le_mul_of_pos_right 25 (by omega))
        have hP' : 39635325 ≤ P := by
          have := Nat.mul_le_mul (Nat.mul_le_mul hM1' h23_2) h37p; omega
        have h1 : 137 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
        have h2 : 139 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
        have := Nat.mul_le_mul (Nat.mul_le_mul hP' h1) h2
        omega
      have hc1 : c = 1 := by
        by_contra hne
        have hc2 : 2 ≤ c := by omega
        have h37_2 : 1369 ≤ 37 ^ c := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 37) hc2; norm_num at this; exact this
        have hM1' : 81 * 25 ≤ M1 := by
          dsimp only [M1]; rw [ha_eq]; exact Nat.mul_le_mul_left 81 (Nat.le_mul_of_pos_right 25 (by omega))
        have hP' : 63761175 ≤ P := by
          have := Nat.mul_le_mul (Nat.mul_le_mul hM1' h23p) h37_2; omega
        have h1 : 137 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
        have h2 : 139 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
        have := Nat.mul_le_mul (Nat.mul_le_mul hP' h1) h2
        omega
      have he1_1 : e1 = 1 := by
        by_contra hne
        have h1 : 137 ^ 2 ≤ q1 ^ e1 :=
          le_trans (Nat.pow_le_pow_left hq1_lo 2) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ e1))
        have h2 : 139 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
        have := Nat.mul_le_mul (Nat.mul_le_mul hP_ge h1) h2
        omega
      have he2_1 : e2 = 1 := by
        by_contra hne
        have h1 : 137 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
        have h2 : 139 ^ 2 ≤ q2 ^ e2 :=
          le_trans (Nat.pow_le_pow_left (by omega : 139 ≤ q2) 2) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ e2))
        have := Nat.mul_le_mul (Nat.mul_le_mul hP_ge h1) h2
        omega
      have hPval : P = 1723275 := by dsimp only [P, M1]; rw [ha2, hb1, hc1]; norm_num
      have hM2val : M2 = 1723275 * q1 * q2 := by
        dsimp only [M2]; rw [hPval, he1_1, he2_1, pow_one, pow_one]
      have hsig_P : ∑ x ∈ P.divisors, x = 3420912 := by
        dsimp only [P, M1]; rw [ha2, hb1, hc1, sig_prefix3]; decide
      have hsig_M1 : ∑ x ∈ (P * q1 ^ e1).divisors, x = 3420912 * (q1 + 1) := by
        rw [sig_mul_pow hq1p hndq1 e1, hsig_P, he1_1, sigmaPE_one]
      have hsig_M2 : ∑ x ∈ M2.divisors, x = 3420912 * (q1 + 1) * (q2 + 1) := by
        dsimp only [M2]; rw [sig_mul_pow hq2p hndq2 e2, hsig_M1, he2_1, sigmaPE_one]
      have hq3g : 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have hdef1 : 3420912 * (q1 + 1) < 2 * (1723275 * q1) := by
        have h1 : ∑ x ∈ (P * q1 ^ e1).divisors, x < 2 * (P * q1 ^ e1) :=
          def_of_mul_factor hdef (by positivity)
            (one_lt_mul_of_ge hq3g (by positivity : 0 < q2 ^ e2)) (by ring)
        rw [hsig_M1, hPval, he1_1, pow_one] at h1; exact h1
      have hdef2 : 3420912 * (q1 + 1) * (q2 + 1) < 2 * (1723275 * q1 * q2) := by
        have h1 : ∑ x ∈ M2.divisors, x < 2 * M2 :=
          def_of_mul_factor hdef (by positivity) (by omega : 1 < q3 ^ e3) rfl
        rw [hsig_M2, hM2val] at h1; exact h1
      have hq1_le410 : q1 ≤ 410 := by
        by_contra hgt
        have hAb : 2 * (1723275 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
            3420912 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
          have h1 := abundant_lt_sigma hw.1
          have hsig_n : ∑ x ∈ (M2 * q3 ^ e3).divisors, x =
              3420912 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
            dsimp only [M2]
            rw [sig_mul_pow hq3p hndq3 e3, sig_mul_pow hq2p hndq2 e2, sig_mul_pow hq1p hndq1 e1, hsig_P]
          have hn_eq' : M2 * q3 ^ e3 = 1723275 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
            dsimp only [M2]; rw [hPval]
          rw [hsig_n, hn_eq'] at h1; exact h1
        exact q1_stop_3_contra (by norm_num) (by norm_num) (by omega : 411 ≤ q1) hq12 hq23 (by norm_num) hAb
      have hD2_ge : 60 ≤ 2 * (1723275 * q1 * q2) - 3420912 * (q1 + 1) * (q2 + 1) :=
        checkSmallM2Q1_sound (by norm_num) cert_small_M2 q1 q2 hq1_lo (by omega) hq12
          hq1p hq2p (by omega) hq1o hq2o (hM2val ▸ hsmallM2) hdef1 hdef2
      -- From abundancy of M2 * q3^e3: (2*M2 - S2) * q3 < 2 * M2
      have hAb_n : 2 * (M2 * q3 ^ e3) < (3420912 * (q1 + 1) * (q2 + 1)) * sigmaPE q3 e3 := by
        have h1 := abundant_lt_sigma hw.1
        rw [sig_mul_pow hq3p hndq3 e3, hsig_M2] at h1
        exact h1
      have hsig_q3 : sigmaPE q3 e3 * (q3 - 1) < q3 * q3 ^ e3 := sigmaPE_mul_sub_lt (by omega) e3
      have hmul_ab : 2 * M2 * (q3 - 1) * q3 ^ e3 < 3420912 * (q1 + 1) * (q2 + 1) * q3 * q3 ^ e3 := by
        calc 2 * M2 * (q3 - 1) * q3 ^ e3
            = 2 * (M2 * q3 ^ e3) * (q3 - 1) := by ring
          _ < 3420912 * (q1 + 1) * (q2 + 1) * sigmaPE q3 e3 * (q3 - 1) :=
              Nat.mul_lt_mul_of_pos_right hAb_n (by omega)
          _ = 3420912 * (q1 + 1) * (q2 + 1) * (sigmaPE q3 e3 * (q3 - 1)) := by ring
          _ < 3420912 * (q1 + 1) * (q2 + 1) * (q3 * q3 ^ e3) :=
              Nat.mul_lt_mul_of_pos_left hsig_q3 (by positivity)
          _ = 3420912 * (q1 + 1) * (q2 + 1) * q3 * q3 ^ e3 := by ring
      have hq3_ab : 2 * M2 * (q3 - 1) < 3420912 * (q1 + 1) * (q2 + 1) * q3 :=
        Nat.lt_of_mul_lt_mul_right hmul_ab
      have hq3_30 : 30 * q3 < M2 := by
        set S2v := 3420912 * (q1 + 1) * (q2 + 1)
        have hS2_le : S2v ≤ 2 * M2 := by rw [hM2val]; exact le_of_lt hdef2
        have h1 : (2 * M2 - S2v) * q3 < 2 * M2 := by
          have ha1 : (2 * M2 - S2v) * q3 + S2v * q3 = 2 * M2 * q3 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hS2_le]
          have hq3_1 : 1 ≤ q3 := Nat.succ_le_of_lt hq3_pos
          have ha2 : 2 * M2 * (q3 - 1) + 2 * M2 = 2 * M2 * q3 := by
            conv_rhs => rw [← Nat.sub_add_cancel hq3_1, Nat.mul_add, mul_one]
          have ha3 : (2 * M2 - S2v) * q3 + S2v * q3 = 2 * M2 * (q3 - 1) + 2 * M2 := ha1.trans ha2.symm
          have ha4 : (2 * M2 - S2v) * q3 + S2v * q3 < 2 * M2 + S2v * q3 := by
            rw [ha3, Nat.add_comm (2 * M2) (S2v * q3)]
            exact Nat.add_lt_add_right hq3_ab (2 * M2)
          exact Nat.lt_of_add_lt_add_right ha4
        have h2 : 60 * q3 ≤ (2 * M2 - S2v) * q3 :=
          Nat.mul_le_mul_right q3 (by rw [hM2val]; exact hD2_ge)
        have h3 : 2 * (30 * q3) < 2 * M2 := by
          rw [show 2 * (30 * q3) = 60 * q3 by ring]
          exact lt_of_le_of_lt h2 h1
        exact Nat.lt_of_mul_lt_mul_left h3
      have hM2_lo : 1723275 ≤ M2 := by
        rw [hM2val, mul_assoc]
        exact Nat.le_mul_of_pos_right 1723275 (Nat.mul_pos hq1_pos hq2_pos)
      omega
  -- Lift q3^e3
  have hcov6 : GoodCov (M2 * q3 ^ e3).divisors (U5 * q3 ^ e3) :=
    goodCov_mul_prime_pow (by positivity) hq3p hndq3 hcov5 hstep_q3 e3
  refine ⟨U5 * q3 ^ e3, ?_, hcov6⟩
  calc 2025 * (U5 * q3 ^ e3)
      = (2025 * U5) * q3 ^ e3 := by ring
    _ = (1703 * M2) * q3 ^ e3 := by rw [hM2U5]
    _ = 1703 * (M2 * q3 ^ e3) := by ring

private lemma delta_in_four_of_box {a b c q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1o : Odd q1) (hq2o : Odd q2)
    (hq1_lo : 137 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hn_lt : 81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hw : (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).Weird)
    (hdef : ∀ x ∈ (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors,
      x.Deficient) :
    let n := 81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3
    ∃ Δ, (Δ = 2 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 22) ∧ ∑ x ∈ n.divisors, x = 2 * n + Δ := by
  set P := 81 * 5 ^ a * 23 ^ b * 37 ^ c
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
      (ndvd_mul2 hq3p (ndvd_prefix3_of_gt37 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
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
  have hΔ_lt : 70 * Δ < n := by
    have hq3_141 : 141 ≤ q3 := by omega
    have h1 : Δ * (q3 - 1) < 2 * n := by
      have hsub : (∑ x ∈ n.divisors, x) = 2 * n + Δ := by omega
      rw [hsub] at hsig_bound
      have hmul : (2 * n + Δ) * (q3 - 1) + 2 * n = 2 * n * q3 + Δ * (q3 - 1) := by
        zify [show 1 ≤ q3 by omega]; ring
      omega
    have h2 : 140 * Δ ≤ Δ * (q3 - 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Δ (by omega)
    omega
  rcases goodCov_n_of_box ha hb hc he1 he2 he3 hq1p hq2p hq3p hq1o hq2o hq1_lo hq12 hq23 hn_lt hw hdef with ⟨U, hUeq, hcov⟩
  have hUeq' : 2025 * U = 1703 * n := hUeq
  have hΔ_le_U : Δ ≤ U := by
    have : 2025 * Δ < 2025 * U := by omega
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
  refine ⟨Δ, gap_four hgap, ?_⟩
  omega

/- ### 4. Generic sound nested 4-delta refutation of `σ(n) = 2 * n + Δ` -/

private def badSE (se : ℕ) : Bool :=
  se % 3 == 0 || se % 5 == 0 || se % 23 == 0 || se % 37 == 0

private lemma badSE_false_of_ndvd {se : ℕ}
    (h3 : ¬ 3 ∣ se) (h5 : ¬ 5 ∣ se) (h23 : ¬ 23 ∣ se) (h37 : ¬ 37 ∣ se) :
    badSE se = false := by
  simp only [badSE, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨fun h => h3 (Nat.dvd_of_mod_eq_zero h), fun h => h5 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h23 (Nat.dvd_of_mod_eq_zero h)⟩, fun h => h37 (Nat.dvd_of_mod_eq_zero h)⟩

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
    (hΔ_pos : 0 < Δ) (hq2_lo : 137 ≤ q2) (hq23 : q2 + 2 ≤ q3)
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
  if S2 % 2 == 0 then
    checkQ3_delta 2 q2 M2 S2 && checkQ3_delta 22 q2 M2 S2
  else
    checkQ3_delta 2 q2 M2 S2 && checkQ3_delta 7 q2 M2 S2 &&
    checkQ3_delta 11 q2 M2 S2 && checkQ3_delta 22 q2 M2 S2

private lemma checkQ3_all_sound {Δ q2 M2 S2 q3 e3 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 22)
    (h2 : 2 ∣ S2 → Δ = 2 ∨ Δ = 22)
    (hq2_lo : 137 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq3p : q3.Prime) (hq3_odd : Odd q3) (he3 : 1 ≤ e3)
    (hS2_gt : 22 < S2) (hM2_def : S2 < 2 * M2)
    (hsize : M2 * q3 ^ e3 < LIMIT)
    (hM2q3_def : 2 ≤ e3 → S2 * (q3 + 1) < 2 * (M2 * q3))
    (heq : S2 * sigmaPE q3 e3 = 2 * (M2 * q3 ^ e3) + Δ)
    (hchk : checkQ3_all q2 M2 S2 = true) : False := by
  have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl <;> omega
  have hΔ_lt : Δ < S2 := by rcases hΔ_mem with rfl | rfl | rfl | rfl <;> omega
  have hgo : checkQ3_delta Δ q2 M2 S2 = true → False :=
    checkQ3_delta_sound hΔ_pos hq2_lo hq23 hq3p hq3_odd he3 hΔ_lt hM2_def hsize hM2q3_def heq
  simp only [checkQ3_all] at hchk
  by_cases h2m : S2 % 2 == 0
  · rw [if_pos h2m] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases h2 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2m)) with rfl | rfl
    · exact hgo hchk.1
    · exact hgo hchk.2
  · rw [if_neg h2m] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hΔ_mem with rfl | rfl | rfl | rfl
    · exact hgo hchk.1.1.1
    · exact hgo hchk.1.1.2
    · exact hgo hchk.1.2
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
    (hΔ_mem : Δ = 2 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 22)
    (hS_gt : 22 < S1) (hS_lt : S1 < 2 * M1)
    (hqS_odd : qStart % 2 = 1) (hqS_lo : S1 < (2 * M1 - S1) * qStart)
    (hchk : checkQ2Blocks M1 S1 b qStart = true) :
    ∀ q2 e2 q3 e3, qStart ≤ q2 → 137 ≤ q2 → q2 + 2 ≤ q3 →
      q2.Prime → q3.Prime → Odd q2 → Odd q3 → 1 ≤ e2 → 1 ≤ e3 →
      M1 * q2 ^ e2 * q3 ^ e3 < LIMIT →
      S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2) →
      (2 ≤ e3 → S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3)) →
      badSE (sigmaPE q2 e2) = false →
      (2 ∣ S1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 22) →
      S1 * sigmaPE q2 e2 * sigmaPE q3 e3 = 2 * (M1 * q2 ^ e2 * q3 ^ e3) + Δ →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q2 e2 q3 e3 hle _ hq23 _ _ _ _ he2 he3 hsz _ _ _ _ heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl <;> omega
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
    intro q2 e2 q3 e3 hle h137 hq23 hq2p hq3p hq2o hq3o he2 he3 hsz hdef2 hdef3 h2nd h2 heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl <;> omega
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
          have hce : checkExpMod q2 (q2 + 2) (checkQ3_all q2) 5 M1 S1 (q2 ^ 1) (sigmaPE q2 1) = true := by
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
            have hS2_gt22 : 22 < S1 * sigmaPE q2 e2 := by
              have := sigmaPE_pos q2 e2; nlinarith
            exact checkQ3_all_sound hΔ_mem h2 h137 hq23 hq3p hq3o he3 hS2_gt22 hdef2 hsz hdef3 heq hcq
          exact checkExpMod_sound (p := q2) (rp := q2 + 2) (by omega) hBad hce e2 he2
            hsz_e2 hdef2 h2nd ⟨rfl, rfl⟩
        · have hlo2 : S1 < (2 * M1 - S1) * (qStart + 64) := by
            have := Nat.mul_le_mul_left (2 * M1 - S1) (by omega : qStart ≤ qStart + 64)
            omega
          exact ih (by omega) hlo2 hnext q2 e2 q3 e3 (by omega) h137 hq23 hq2p hq3p hq2o hq3o
            he2 he3 hsz hdef2 hdef3 h2nd h2 heq

private def checkTailQ2 (q1 M1 S1 : ℕ) : Bool :=
  if LIMIT ≤ M1 * (q1 + 2) * (q1 + 4) then true
  else if 2 * M1 ≤ S1 then true
  else
    let D1 := 2 * M1 - S1
    let q0 := max (q1 + 2) (S1 / D1 + 1)
    let qStart := if q0 % 2 == 0 then q0 + 1 else q0
    checkQ2Blocks M1 S1 160 qStart

private lemma checkTailQ2_sound {Δ q1 M1 S1 q2 e2 q3 e3 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 22)
    (hS_gt : 22 < S1) (hS_lt : S1 < 2 * M1)
    (hq1_lo : 137 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq2p : q2.Prime) (hq3p : q3.Prime) (hq2o : Odd q2) (hq3o : Odd q3)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hsz : M1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hdef_q2 : S1 * (q2 + 1) < 2 * (M1 * q2))
    (hdef2 : S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2))
    (hdef3 : 2 ≤ e3 → S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3))
    (h2nd : badSE (sigmaPE q2 e2) = false)
    (h2 : 2 ∣ S1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 22)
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
      hdef2 hdef3 h2nd h2 heq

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
    (hΔ_mem : Δ = 2 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 22)
    (hS_gt : 22 < S) (hqS_odd : qStart % 2 = 1) (hqS_ge : 2 ≤ qStart)
    (hchk : checkQ1Blocks P S b qStart = true) :
    ∀ q1 e1 q2 e2 q3 e3, qStart ≤ q1 → 137 ≤ q1 → q1 + 2 ≤ q2 → q2 + 2 ≤ q3 →
      q1.Prime → q2.Prime → q3.Prime → Odd q1 → Odd q2 → Odd q3 →
      1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 →
      P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT →
      S * sigmaPE q1 e1 < 2 * (P * q1 ^ e1) →
      S * sigmaPE q1 e1 * (q2 + 1) < 2 * (P * q1 ^ e1 * q2) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 < 2 * (P * q1 ^ e1 * q2 ^ e2) →
      (2 ≤ e3 → S * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3)) →
      badSE (sigmaPE q1 e1) = false → badSE (sigmaPE q2 e2) = false →
      (2 ∣ S * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 22) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
        2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + Δ →
      False := by
  induction b generalizing qStart with
  | zero =>
    intro q1 e1 q2 e2 q3 e3 hle _ hq12 hq23 _ _ _ _ _ _ he1 he2 he3 hsz _ _ _ _ _ _ _ heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl <;> omega
    simp only [checkQ1Blocks, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | hab
    · have h1 : qStart ≤ q1 ^ e1 := le_trans hle (le_pow_of_pos q1 he1)
      have h2 : qStart + 2 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      have h3 : qStart + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have hp3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P h1) h2) h3
      omega
    · have hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) <
          S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by omega
      exact q1_stop_3_contra (by omega) hqS_ge hle hq12 hq23 hab hAb
  | succ b ih =>
    intro q1 e1 q2 e2 q3 e3 hle h137 hq12 hq23 hq1p hq2p hq3p hq1o hq2o hq3o
      he1 he2 he3 hsz hdef1 hdef_q2 hdef2 hdef3 h1nd h2nd h2 heq
    have hΔ_pos : 0 < Δ := by rcases hΔ_mem with rfl | rfl | rfl | rfl <;> omega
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
            have hS1_gt : 22 < S * sigmaPE q1 e1 := by
              have := sigmaPE_pos q1 e1; nlinarith
            exact checkTailQ2_sound hΔ_mem hS1_gt hdef1 h137 hq12 hq23 hq2p hq3p hq2o hq3o he2 he3
              hsz hdef_q2 hdef2 hdef3 h2nd h2 heq hct
          exact checkExpMod_sound (p := q1) (rp := (q1 + 2) * (q1 + 4)) (by omega) hBad hce e1 he1
            hsz_e1 hdef1 h1nd ⟨rfl, rfl⟩
        · exact ih (by omega) (by omega) hnext q1 e1 q2 e2 q3 e3 (by omega) h137 hq12 hq23
            hq1p hq2p hq3p hq1o hq2o hq3o he1 he2 he3 hsz hdef1 hdef_q2 hdef2 hdef3
            h1nd h2nd h2 heq


/- ### 5. Four compact `decide +kernel` shards and assembly -/

private abbrev TAIL_MIN : ℕ := 2685063
private abbrev RP_C : ℕ := 2685063
private abbrev RP_B : ℕ := 37 * RP_C
private abbrev RP_A : ℕ := 23 * RP_B

private def chkC (P S : ℕ) : Bool :=
  checkExpMod 37 RP_C (fun P1 S1 => checkQ1Blocks P1 S1 32 137) 8 P S 37 38

private def chkB (P S : ℕ) : Bool :=
  checkExpMod 23 RP_B chkC 10 P S 23 24

private lemma cert_a2_b2_c1 :
    checkQ1Blocks (81 * 5 ^ 2 * 23 ^ 2 * 37 ^ 1) (121 * sigmaPE 5 2 * sigmaPE 23 2 * sigmaPE 37 1) 32 137 = true := by
  decide +kernel
private lemma cert_a2_b2_c2p :
    checkExpMod 37 RP_C (fun P1 S1 => checkQ1Blocks P1 S1 32 137) 7
      (81 * 5 ^ 2 * 23 ^ 2) (121 * sigmaPE 5 2 * sigmaPE 23 2) (37 ^ 2) (sigmaPE 37 2) = true := by
  decide +kernel
private lemma cert_a2_b3p :
    checkExpMod 23 RP_B chkC 9 (81 * 5 ^ 2) (121 * sigmaPE 5 2) (23 ^ 3) (sigmaPE 23 3) = true := by
  decide +kernel
private lemma cert_a3p :
    checkExpMod 5 RP_A chkB 13 81 121 (5 ^ 3) (sigmaPE 5 3) = true := by
  decide +kernel

private lemma sigma3_gt22 {a b c : ℕ} :
    22 < 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c := by
  have ha1 := sigmaPE_pos 5 a
  have hb1 := sigmaPE_pos 23 b
  have hc1 := sigmaPE_pos 37 c
  have h1 : 0 < sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c := by positivity
  calc 22 < 121 := by norm_num
    _ ≤ 121 * (sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c) := Nat.le_mul_of_pos_right _ h1
    _ = 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c := by ring

private lemma dispatch_certs {Δ a b c q1 e1 q2 e2 q3 e3 : ℕ}
    (hΔ_mem : Δ = 2 ∨ Δ = 7 ∨ Δ = 11 ∨ Δ = 22)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 137 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3)
    (hn_lt : 81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hsz_a : 81 * 5 ^ a * RP_A < LIMIT)
    (hsz_b : 81 * 5 ^ a * 23 ^ b * RP_B < LIMIT)
    (hsz_c : 81 * 5 ^ a * 23 ^ b * 37 ^ c * RP_C < LIMIT)
    (hdef_a : 121 * sigmaPE 5 a < 2 * (81 * 5 ^ a))
    (hdef_b : 121 * sigmaPE 5 a * sigmaPE 23 b < 2 * (81 * 5 ^ a * 23 ^ b))
    (hdef_c : 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c < 2 * (81 * 5 ^ a * 23 ^ b * 37 ^ c))
    (hdef_M1 : 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 <
      2 * (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1))
    (hdef_M1q2 : 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 * (q2 + 1) <
      2 * (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2))
    (hdef_M2 : 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2))
    (hdef_M2q3 : 2 ≤ e3 →
      121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) <
      2 * (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3))
    (hnd_a : badSE (sigmaPE 5 a) = false)
    (hnd_b : badSE (sigmaPE 23 b) = false)
    (hnd_c : badSE (sigmaPE 37 c) = false)
    (hnd_1 : badSE (sigmaPE q1 e1) = false)
    (hnd_2 : badSE (sigmaPE q2 e2) = false)
    (h2 : 2 ∣ 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 22)
    (hdelta : 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 =
      2 * (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) + Δ) :
    False := by
  have hBad_c : ∀ Pc Sc, checkQ1Blocks Pc Sc 32 137 = true →
      (Pc = 81 * 5 ^ a * 23 ^ b * 37 ^ c ∧
       Sc = 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c → False) := by
    intro Pc Sc hq ⟨hP, hS⟩
    subst hP; subst hS
    exact checkQ1Blocks_sound hΔ_mem sigma3_gt22 (by norm_num) (by norm_num) hq
      q1 e1 q2 e2 q3 e3 hq1_lo hq1_lo hq12 hq23 hq1p hq2p hq3p hq1o hq2o hq3o
      he1 he2 he3 hn_lt hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3 hnd_1 hnd_2 h2 hdelta
  have hBad_b : ∀ Pb Sb, chkC Pb Sb = true →
      (Pb = 81 * 5 ^ a * 23 ^ b ∧
       Sb = 121 * sigmaPE 5 a * sigmaPE 23 b → False) := by
    intro Pb Sb hcc ⟨hP, hS⟩
    have hcc' : checkExpMod 37 RP_C (fun P1 S1 => checkQ1Blocks P1 S1 32 137) 8 Pb Sb (37 ^ 1) (sigmaPE 37 1) = true := by
      simpa [chkC, pow_one, sigmaPE_one] using hcc
    subst hP; subst hS
    exact checkExpMod_sound (p := 37) (rp := RP_C) (by norm_num) hBad_c hcc' c hc hsz_c hdef_c hnd_c ⟨rfl, rfl⟩
  have hBad_a : ∀ Pa Sa, chkB Pa Sa = true →
      (Pa = 81 * 5 ^ a ∧ Sa = 121 * sigmaPE 5 a → False) := by
    intro Pa Sa hcb ⟨hP, hS⟩
    have hcb' : checkExpMod 23 RP_B chkC 10 Pa Sa (23 ^ 1) (sigmaPE 23 1) = true := by
      simpa [chkB, pow_one, sigmaPE_one] using hcb
    subst hP; subst hS
    exact checkExpMod_sound (p := 23) (rp := RP_B) (by norm_num) hBad_b hcb' b hb hsz_b hdef_b hnd_b ⟨rfl, rfl⟩
  by_cases ha2 : a = 2
  · subst ha2
    by_cases hb1 : b = 1
    · subst hb1
      have hbad23 : badSE (sigmaPE 23 1) = true := by decide
      exact Bool.false_ne_true (hnd_b.symm.trans hbad23)
    · by_cases hb2 : b = 2
      · subst hb2
        by_cases hc1 : c = 1
        · subst hc1; exact hBad_c _ _ cert_a2_b2_c1 ⟨rfl, rfl⟩
        · exact checkExpMod_sound (p := 37) (rp := RP_C) (by norm_num) hBad_c cert_a2_b2_c2p c (by omega) hsz_c hdef_c hnd_c ⟨rfl, rfl⟩
      · exact checkExpMod_sound (p := 23) (rp := RP_B) (by norm_num) hBad_b cert_a2_b3p b (by omega) hsz_b hdef_b hnd_b ⟨rfl, rfl⟩
  · exact checkExpMod_sound (p := 5) (rp := RP_A) (by norm_num) hBad_a cert_a3p a (by omega) hsz_a hdef_a hnd_a ⟨rfl, rfl⟩

private lemma mul_rp_lt {M p e r L : ℕ} (he : 1 ≤ e) (h : M * p ^ e * r < L) :
    M * (p * r) < L :=
  lt_of_le_of_lt
    (calc M * (p * r) ≤ M * (p ^ e * r) :=
            Nat.mul_le_mul_left M (Nat.mul_le_mul_right r (le_pow_of_pos p he))
      _ = M * p ^ e * r := (mul_assoc M (p ^ e) r).symm)
    h

private lemma close_box {a b c q1 e1 q2 e2 q3 e3 : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime)
    (hq1_lo : 41 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3)
    (hn_lt : 81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 < LIMIT)
    (hw : (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).Weird)
    (hdef : ∀ x ∈ (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).properDivisors,
      x.Deficient) : False := by
  have hq1_137 : 137 ≤ q1 := q1_ge_137_of_box ha hb hc he1 he2 he3 hq1p hq1o hq1_lo hq12 hq23 hdef
  rcases delta_in_four_of_box ha hb hc he1 he2 he3 hq1p hq2p hq3p hq1o hq2o hq1_137 hq12 hq23
    hn_lt hw hdef with ⟨Δ, hΔ_mem, hdelta⟩
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hnd5 : ¬ 5 ∣ 81 := ndvd_81_of_ne3 prime_5 (by omega)
  have hnd23 : ¬ 23 ∣ 81 * 5 ^ a :=
    ndvd_mul2 prime_23 (ndvd_81_of_ne3 prime_23 (by omega)) (ndvd_pow prime_23 prime_5 (by omega) a)
  have hndq1 : ¬ q1 ∣ 81 * 5 ^ a * 23 ^ b * 37 ^ c := ndvd_prefix3_of_gt37 hq1p (by omega)
  have hndq2 : ¬ q2 ∣ 81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix3_of_gt37 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hndq3 : ¬ q3 ∣ 81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix3_of_gt37 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hsig_a : ∑ x ∈ (81 * 5 ^ a).divisors, x = 121 * sigmaPE 5 a := by
    rw [sig_mul_pow prime_5 hnd5 a, sig_81]
  have hsig_b : ∑ x ∈ (81 * 5 ^ a * 23 ^ b).divisors, x = 121 * sigmaPE 5 a * sigmaPE 23 b := by
    rw [sig_mul_pow prime_23 hnd23 b, hsig_a]
  have hsig_c : ∑ x ∈ (81 * 5 ^ a * 23 ^ b * 37 ^ c).divisors, x =
      121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c := sig_prefix3
  have hsig_M1 : ∑ x ∈ (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1).divisors, x =
      121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 := by
    rw [sig_mul_pow hq1p hndq1 e1, hsig_c]
  have hsig_M2 : ∑ x ∈ (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2).divisors, x =
      121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 * sigmaPE q2 e2 := by
    rw [sig_mul_pow hq2p hndq2 e2, hsig_M1]
  have hsig_n : ∑ x ∈ (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors, x =
      121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    rw [sig_mul_pow hq3p hndq3 e3, hsig_M2]
  rw [hsig_n] at hdelta
  let SIG := 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c *
    sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3
  let N := 81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3
  have ha_eq : 5 ^ a = 5 * 5 ^ (a - 1) := by conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a), pow_succ']
  have hb_eq : 23 ^ b = 23 * 23 ^ (b - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  have hc_eq : 37 ^ c = 37 * 37 ^ (c - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hc, pow_succ']
  have hnd_div : ∀ m, m ∣ N → ¬ m ∣ Δ → ¬ m ∣ SIG := by
    intro m hmN hmΔ hmS
    exact hmΔ ((Nat.dvd_add_right (dvd_mul_of_dvd_right hmN 2)).mp (hdelta ▸ hmS))
  have hnd_3 : ¬ 3 ∣ SIG := hnd_div 3
    ⟨27 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3, by dsimp only [N]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl <;> omega)
  have hnd_5 : ¬ 5 ∣ SIG := hnd_div 5
    ⟨81 * 5 ^ (a - 1) * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3, by dsimp only [N]; rw [ha_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl <;> omega)
  have hnd_23 : ¬ 23 ∣ SIG := hnd_div 23
    ⟨81 * 5 ^ a * 23 ^ (b - 1) * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3, by dsimp only [N]; rw [hb_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl <;> omega)
  have hnd_37 : ¬ 37 ∣ SIG := hnd_div 37
    ⟨81 * 5 ^ a * 23 ^ b * 37 ^ (c - 1) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3, by dsimp only [N]; rw [hc_eq]; ring⟩
    (by rcases hΔ_mem with rfl | rfl | rfl | rfl <;> omega)
  have hbad_factor : ∀ x, x ∣ SIG → badSE x = false := fun x hx =>
    badSE_false_of_ndvd (fun h => hnd_3 (dvd_trans h hx)) (fun h => hnd_5 (dvd_trans h hx))
      (fun h => hnd_23 (dvd_trans h hx)) (fun h => hnd_37 (dvd_trans h hx))
  have hnd_a : badSE (sigmaPE 5 a) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _)
  have hnd_b : badSE (sigmaPE 23 b) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
  have hnd_c : badSE (sigmaPE 37 c) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have hnd_1 : badSE (sigmaPE q1 e1) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hnd_2 : badSE (sigmaPE q2 e2) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h2_S2 : 2 ∣ 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 * sigmaPE q2 e2 → Δ = 2 ∨ Δ = 22 := by
    intro h2s
    have h2S : 2 ∣ SIG := dvd_mul_of_dvd_left h2s _
    have h2Δ : 2 ∣ Δ := (Nat.dvd_add_right (dvd_mul_right 2 N)).mp (hdelta ▸ h2S)
    rcases hΔ_mem with rfl | rfl | rfl | rfl <;> omega
  -- Proper-divisor deficiencies at every prefix level
  have h23g : 2 ≤ 23 ^ b := le_trans (by norm_num) (le_pow_of_pos 23 hb)
  have h37g : 2 ≤ 37 ^ c := le_trans (by norm_num) (le_pow_of_pos 37 hc)
  have hq3g : 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
  have hdef_a : 121 * sigmaPE 5 a < 2 * (81 * 5 ^ a) := by
    rw [← hsig_a]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h23g (by positivity : 0 < 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_b : 121 * sigmaPE 5 a * sigmaPE 23 b < 2 * (81 * 5 ^ a * 23 ^ b) := by
    rw [← hsig_b]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h37g (by positivity : 0 < q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_c : 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c < 2 * (81 * 5 ^ a * 23 ^ b * 37 ^ c) := by
    rw [← hsig_c]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq3g (by positivity : 0 < q1 ^ e1 * q2 ^ e2)) (by ring)
  have hdef_M1 : 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 <
      2 * (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1) := by
    rw [← hsig_M1]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq3g (by positivity : 0 < q2 ^ e2)) (by ring)
  have hdef_M1q2 : 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 * (q2 + 1) <
      2 * (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2) := by
    have hsig_M1q2 : ∑ x ∈ (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2).divisors, x =
        121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 * (q2 + 1) := by
      have := sig_mul_pow hq2p hndq2 1
      rw [hsig_M1, show q2 ^ 1 = q2 from pow_one q2, sigmaPE_one] at this; exact this
    rw [← hsig_M1q2]
    have hp2 : q2 ^ e2 = q2 * q2 ^ (e2 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he2, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq3g (by positivity : 0 < q2 ^ (e2 - 1)))
      (by rw [hp2]; ring)
  have hdef_M2 : 121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2) := by
    rw [← hsig_M2]
    exact def_of_mul_factor hdef (by positivity) (by omega : 1 < q3 ^ e3) rfl
  have hdef_M2q3 : 2 ≤ e3 →
      121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) <
      2 * (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3) := by
    intro he3_ge2
    have hsig_M2q3 : ∑ x ∈ (81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3).divisors, x =
        121 * sigmaPE 5 a * sigmaPE 23 b * sigmaPE 37 c *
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
    have h1 : 137 ≤ q1 ^ e1 := le_trans hq1_137 (le_pow_of_pos q1 he1)
    have h2 : 139 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
    have h3 : 141 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have hp2 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    dsimp only [TAIL_MIN]; omega
  have hsz_c : 81 * 5 ^ a * 23 ^ b * 37 ^ c * RP_C < LIMIT := by
    have hmul := Nat.mul_le_mul_left (81 * 5 ^ a * 23 ^ b * 37 ^ c) htail_ge
    have hassoc : 81 * 5 ^ a * 23 ^ b * 37 ^ c * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3) =
        81 * 5 ^ a * 23 ^ b * 37 ^ c * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by ring
    exact lt_of_le_of_lt (hassoc ▸ hmul) hn_lt
  have hsz_b : 81 * 5 ^ a * 23 ^ b * RP_B < LIMIT := mul_rp_lt hc hsz_c
  have hsz_a : 81 * 5 ^ a * RP_A < LIMIT := mul_rp_lt hb hsz_b
  exact dispatch_certs hΔ_mem ha hb hc he1 he2 he3 hq1p hq2p hq3p hq1_137 hq12 hq23 hq1o hq2o hq3o
    hn_lt hsz_a hsz_b hsz_c hdef_a hdef_b hdef_c hdef_M1 hdef_M1q2 hdef_M2 hdef_M2q3
    hnd_a hnd_b hnd_c hnd_1 hnd_2 h2_S2 hdelta

private lemma h1_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro xs ys ⟨hxs, hys, hylen⟩ _
  dsimp only
  intro hn_lt hw hdef
  rcases xs with _ | ⟨x3, _ | ⟨x5, _ | ⟨x23, _ | ⟨x37, _ | _⟩⟩⟩⟩
  all_goals try (simp at hxs; done)
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  rcases hxs with ⟨⟨_, h3eq, _, h3fix⟩, ⟨_, h5eq, ha, _⟩, ⟨_, h23eq, hb, _⟩, ⟨_, h37eq, hc, _⟩⟩
  rcases ys with _ | ⟨y1, ys1⟩; · simp at hylen
  rcases ys1 with _ | ⟨y2, ys2⟩; · simp at hylen
  rcases ys2 with _ | ⟨y3, ys3⟩; · simp at hylen
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hylen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1p, hq1o, he1, hq12, _, hq2p, hq2o, he2, hq23, _, hq3p, hq3o, he3, _⟩
  have hq1_41 : 41 ≤ y1.1 := by
    have h39 : y1.1 ≠ 39 := by intro h; rw [h] at hq1p; exact absurd hq1p (by norm_num)
    rcases hq1o with ⟨k, hk⟩
    omega
  have h3e : x3.2 = 4 := (h3fix trivial).symm
  have hn_eq :
      (([x3, x5, x23, x37] ++ [y1, y2, y3]).map fun (p, e) => p ^ e).prod =
        81 * 5 ^ x5.2 * 23 ^ x23.2 * 37 ^ x37.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← h3eq, ← h5eq, ← h23eq, ← h37eq, h3e]
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]
    ring
  rw [hn_eq] at hn_lt hw hdef
  exact close_box ha hb hc he1 he2 he3 hq1p hq2p hq3p hq1_41 hq12 hq23 hq1o hq2o hq3o hn_lt hw hdef

end Erdos470Cutoff39H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H3_R1.H1 :=
  Erdos470Cutoff39H1.h1_proof
