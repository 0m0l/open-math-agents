import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H4:
-- hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- adapts the audited base-3705 GoodCov interval-lifting framework and certified prime-list
-- exact-excess sieve from @bdolan02's accepted base-3705 and 4-tail sibling proofs
-- (R1.H3.R1.H2.R1.H2.R1.H2.R1.H4, R1.H3.R1.H3.R1.H2.R1.H4, R1.H3.R1.H3.R1.H1.R1.H4)
-- to [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(31,1,false)], cutoff 169, 4 tails.

/-!
# Closure of `[(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(31,1,false)]`, Cutoff 169, 4 Tails (`n < 10^21`)

Proves `H4`: no primitive abundant odd weird number `n < 10^21` has prime factorization
`3 · 5 · 13^a · 19^b · 23^c · 31^d · q₁^e₁ · q₂^e₂ · q₃^e₃ · q₄^e₄` with
`a, b, c, d, e₁, e₂, e₃, e₄ ≥ 1` and odd primes `169 ≤ q₁ < q₂ < q₃ < q₄`
(so `173 ≤ q₁`, since `169 = 13²` and `171 = 9 · 19`).

1. **`GoodCov` lifting from `3705 = 3 · 5 · 13 · 19` and unique excess `Δ = 30`:**
   - Certifies `GoodCov (3705).divisors 2965` with gap set `{2, 7, 10, 11, 12, 26, 30, 46, 49}`.
   - Lifts `13^(a-1)` (`res13_cover` on `285`, `B = 25`), `19^(b-1)` (`res19_cover` on `195`, `B = 68`),
     and coprime prime powers `23^c, 31^d, q₁^e₁, q₂^e₂, q₃^e₃, q₄^e₄` (`51 · p + 48 ≤ U`) to
     `GoodCov n.divisors U` with `3705 · U = 2965 · n`.
   - Deficiency of `n / q₄^e₄` and `179 ≤ q₄` give `89 · Δ < n`, so `Δ ≤ U` and `isGap Δ = true`.
   - Together with `24 ∣ σ(n)`, `3 ∣ n`, and `Odd n`, this uniquely forces `Δ = 30`.
2. **Modular exclusions and certified prime-list 4-tail sieve:**
   - Since `13, 19, 23, 31 ∣ n` and none divides `30`, none can divide any `sigmaPE p k` factor.
   - Certifies the 123-prime list `qCands173` covering all primes in `[173, 961)` via `checkPrimeCover`.
   - Refutes `σ(n) = 2n + 30` in `O(1)` per `(M₃, S₃)` using `checkQ4_30` (exact pinning for `e₄ = 1`
     and `sigmaPE_excess_mono` for all `e₄ ≥ 2`) across 9 balanced `decide +kernel` shards
     (`33,119` calls total).
-/

namespace Erdos470Cutoff169H4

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

private lemma sigmaPE_two (q : ℕ) : sigmaPE q 2 = 1 + q + q * q := by
  simp only [sigmaPE]; ring

private lemma sigmaPE_excess_mono {M S q k e Δ : ℕ} (hq : 1 ≤ q) (hke : k ≤ e)
    (h : 2 * (M * q ^ k) + Δ < S * sigmaPE q k) :
    2 * (M * q ^ e) + Δ < S * sigmaPE q e := by
  induction e with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact h
  | succ e ih =>
    rcases eq_or_lt_of_le hke with rfl | hlt
    · exact h
    · have h1 := ih (by omega)
      have hmul : q * (2 * (M * q ^ e) + Δ) < q * (S * sigmaPE q e) :=
        Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have hΔ : Δ ≤ q * Δ := Nat.le_mul_of_pos_left Δ (by omega)
      rw [sigmaPE_succ_eq, pow_succ']
      have hstep : 2 * (M * (q * q ^ e)) + q * Δ < S * (q * sigmaPE q e) := by
        calc 2 * (M * (q * q ^ e)) + q * Δ
            = q * (2 * (M * q ^ e) + Δ) := by ring
          _ < q * (S * sigmaPE q e) := hmul
          _ = S * (q * sigmaPE q e) := by ring
      have hstep2 : S * (q * sigmaPE q e) ≤ S * (1 + q * sigmaPE q e) :=
        Nat.mul_le_mul_left S (Nat.le_add_left _ 1)
      omega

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

private def seed10List : List ℕ := [95, 65, 57, 39, 19, 15, 13, 5, 3, 1]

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

/- ### 3. Prime facts, divisor-sum formula, and reduction to `σ(n) = 2 * n + 30` -/

private lemma prime_3 : (3 : ℕ).Prime := by norm_num
private lemma prime_5 : (5 : ℕ).Prime := by norm_num
private lemma prime_13 : (13 : ℕ).Prime := by norm_num
private lemma prime_19 : (19 : ℕ).Prime := by norm_num
private lemma prime_23 : (23 : ℕ).Prime := by norm_num
private lemma prime_31 : (31 : ℕ).Prime := by norm_num

private lemma sig_15 : ∑ d ∈ (15 : ℕ).divisors, d = 24 := by decide

private lemma ndvd_15_of_gt5 {p : ℕ} (hp : p.Prime) (hgt : 5 < p) : ¬ p ∣ 15 := by
  have h15 : (15 : ℕ) = 3 * 5 := by norm_num
  rw [h15]
  have h3 : ¬ p ∣ 3 := by simpa using ndvd_pow hp prime_3 (by omega) 1
  have h5 : ¬ p ∣ 5 := by simpa using ndvd_pow hp prime_5 (by omega) 1
  exact ndvd_mul2 hp h3 h5

private lemma sig_prefix4 {a b c d : ℕ} :
    ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d).divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d := by
  have h13 : ¬ 13 ∣ 15 := ndvd_15_of_gt5 prime_13 (by omega)
  have h19 : ¬ 19 ∣ 15 * 13 ^ a :=
    ndvd_mul2 prime_19 (ndvd_15_of_gt5 prime_19 (by omega)) (ndvd_pow prime_19 prime_13 (by omega) a)
  have h23 : ¬ 23 ∣ 15 * 13 ^ a * 19 ^ b :=
    ndvd_mul2 prime_23
      (ndvd_mul2 prime_23 (ndvd_15_of_gt5 prime_23 (by omega)) (ndvd_pow prime_23 prime_13 (by omega) a))
      (ndvd_pow prime_23 prime_19 (by omega) b)
  have h31 : ¬ 31 ∣ 15 * 13 ^ a * 19 ^ b * 23 ^ c :=
    ndvd_mul2 prime_31
      (ndvd_mul2 prime_31
        (ndvd_mul2 prime_31 (ndvd_15_of_gt5 prime_31 (by omega)) (ndvd_pow prime_31 prime_13 (by omega) a))
        (ndvd_pow prime_31 prime_19 (by omega) b))
      (ndvd_pow prime_31 prime_23 (by omega) c)
  rw [sig_mul_pow prime_31 h31 d, sig_mul_pow prime_23 h23 c,
      sig_mul_pow prime_19 h19 b, sig_mul_pow prime_13 h13 a, sig_15]

private lemma ndvd_prefix4_of_gt31 {a b c d q : ℕ} (hq : q.Prime) (hgt : 31 < q) :
    ¬ q ∣ 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d :=
  ndvd_mul2 hq
    (ndvd_mul2 hq
      (ndvd_mul2 hq
        (ndvd_mul2 hq (ndvd_15_of_gt5 hq (by omega)) (ndvd_pow hq prime_13 (by omega) a))
        (ndvd_pow hq prime_19 (by omega) b))
      (ndvd_pow hq prime_23 (by omega) c))
    (ndvd_pow hq prime_31 (by omega) d)

private lemma mod4_sub_two_mul_odd {s n : ℕ} (hs : s % 4 = 0) (hn : Odd n) (hlt : 2 * n < s) :
    (s - 2 * n) % 4 = 2 := by
  rcases hn with ⟨k, rfl⟩
  omega

private lemma gap_eq_30 {Δ : ℕ} (hgap : isGap Δ = true) (h3 : 3 ∣ Δ) (h4 : Δ % 4 = 2) :
    Δ = 30 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;> omega

private lemma goodCov_n_of_box {a b c d q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1_lo : 173 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hn_lt : 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT) :
    ∃ U, 3705 * U = 2965 * (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) ∧
      GoodCov (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).divisors U := by
  have ha_eq : 13 ^ a = 13 * 13 ^ (a - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
  have hb_eq : 19 ^ b = 19 * 19 ^ (b - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  have hM2_eq : 15 * 13 ^ a * 19 ^ b = 3705 * 13 ^ (a - 1) * 19 ^ (b - 1) := by
    rw [ha_eq, hb_eq]; ring
  have h13p : 1 ≤ 13 ^ (a - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h19p : 1 ≤ 19 ^ (b - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h23p : 23 ≤ 23 ^ c := le_pow_of_pos 23 hc
  have h31p : 31 ≤ 31 ^ d := le_pow_of_pos 31 hd
  have hq1_pow : q1 ≤ q1 ^ e1 := le_pow_of_pos q1 he1
  have hq2_pow : q2 ≤ q2 ^ e2 := le_pow_of_pos q2 he2
  have hq3_pow : q3 ≤ q3 ^ e3 := le_pow_of_pos q3 he3
  have hq4_pow : q4 ≤ q4 ^ e4 := le_pow_of_pos q4 he4
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  -- Lift 13^(a-1)
  have hcov1 : GoodCov (3705 * 13 ^ (a - 1)).divisors (2965 * 13 ^ (a - 1)) :=
    goodCov_mul_res_pow (by norm_num) prime_13 (by norm_num : 285 ∣ 3705)
      (by norm_num : ¬ 13 ∣ 285) res13_cover base3705_goodCov (by norm_num) (a - 1)
  -- Lift 19^(b-1)
  have hU1_ge : 2965 ≤ 2965 * 13 ^ (a - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hcov2 : GoodCov (3705 * 13 ^ (a - 1) * 19 ^ (b - 1)).divisors
      (2965 * 13 ^ (a - 1) * 19 ^ (b - 1)) :=
    goodCov_mul_res_pow (by positivity) prime_19
      (dvd_mul_of_dvd_left (by norm_num : 195 ∣ 3705) _)
      (by norm_num : ¬ 19 ∣ 195) res19_cover hcov1 (by omega) (b - 1)
  rw [← hM2_eq] at hcov2
  set M2 := 15 * 13 ^ a * 19 ^ b
  set U2 := 2965 * 13 ^ (a - 1) * 19 ^ (b - 1)
  have hU2_ge : 2965 ≤ U2 := by
    have : 2965 * 1 ≤ 2965 * 13 ^ (a - 1) * 19 ^ (b - 1) := by nlinarith
    omega
  have hM2_pos : 0 < M2 := by positivity
  -- Lift 23^c
  have hnd23 : ¬ 23 ∣ M2 :=
    ndvd_mul2 prime_23
      (ndvd_mul2 prime_23 (ndvd_15_of_gt5 prime_23 (by omega)) (ndvd_pow prime_23 prime_13 (by omega) a))
      (ndvd_pow prime_23 prime_19 (by omega) b)
  have hcov3 : GoodCov (M2 * 23 ^ c).divisors (U2 * 23 ^ c) :=
    goodCov_mul_prime_pow hM2_pos prime_23 hnd23 hcov2 (by omega) c
  have hU3_ge : 68195 ≤ U2 * 23 ^ c := by
    have := Nat.mul_le_mul hU2_ge h23p; omega
  -- Lift 31^d
  have hnd31 : ¬ 31 ∣ M2 * 23 ^ c :=
    ndvd_mul2 prime_31
      (ndvd_mul2 prime_31
        (ndvd_mul2 prime_31 (ndvd_15_of_gt5 prime_31 (by omega)) (ndvd_pow prime_31 prime_13 (by omega) a))
        (ndvd_pow prime_31 prime_19 (by omega) b))
      (ndvd_pow prime_31 prime_23 (by omega) c)
  have hcov4 : GoodCov (M2 * 23 ^ c * 31 ^ d).divisors (U2 * 23 ^ c * 31 ^ d) :=
    goodCov_mul_prime_pow (by positivity) prime_31 hnd31 hcov3 (by omega) d
  set P := M2 * 23 ^ c * 31 ^ d
  set U4 := U2 * 23 ^ c * 31 ^ d
  have hU4_ge : 2114045 ≤ U4 := by
    dsimp only [U4]
    have := Nat.mul_le_mul hU3_ge h31p; omega
  have hP_ge : 2641665 ≤ P := by
    have h1 : 15 * 13 ≤ 15 * 13 ^ a := Nat.mul_le_mul_left 15 (le_pow_of_pos 13 ha)
    have h2 : 15 * 13 * 19 ≤ M2 := Nat.mul_le_mul h1 (le_pow_of_pos 19 hb)
    have h3 : 15 * 13 * 19 * 23 ≤ M2 * 23 ^ c := Nat.mul_le_mul h2 h23p
    have h4 : 15 * 13 * 19 * 23 * 31 ≤ P := Nat.mul_le_mul h3 h31p
    omega
  -- Size bound on q1
  have hq1_le : q1 ≤ 4407 := by
    by_contra h
    have h1 : 4408 ≤ q1 ^ e1 := le_trans (by omega) hq1_pow
    have h2 : 4410 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 4412 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have h4 : 4414 ≤ q4 ^ e4 := le_trans (by omega) hq4_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hp4 := Nat.mul_le_mul hp3 h4
    have hbig : LIMIT ≤ 2641665 * 4408 * 4410 * 4412 * 4414 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT := hn_lt
    omega
  -- Lift q1^e1
  have hndq1 : ¬ q1 ∣ P := ndvd_prefix4_of_gt31 hq1p (by omega)
  have hcov5 : GoodCov (P * q1 ^ e1).divisors (U4 * q1 ^ e1) :=
    goodCov_mul_prime_pow (by positivity) hq1p hndq1 hcov4 (by omega) e1
  have hU5_ge : 365729785 ≤ U4 * q1 ^ e1 := by
    have := Nat.mul_le_mul hU4_ge (le_trans hq1_lo hq1_pow); omega
  -- Size bound on q2
  have hq2_le : q2 ≤ 12980 := by
    by_contra h
    have h1 : 173 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 12981 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 12983 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have h4 : 12985 ≤ q4 ^ e4 := le_trans (by omega) hq4_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hp4 := Nat.mul_le_mul hp3 h4
    have hbig : LIMIT ≤ 2641665 * 173 * 12981 * 12983 * 12985 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT := hn_lt
    omega
  -- Lift q2^e2
  have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix4_of_gt31 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hcov6 : GoodCov (P * q1 ^ e1 * q2 ^ e2).divisors (U4 * q1 ^ e1 * q2 ^ e2) :=
    goodCov_mul_prime_pow (by positivity) hq2p hndq2 hcov5 (by omega) e2
  have hU6_ge : 64002712375 ≤ U4 * q1 ^ e1 * q2 ^ e2 := by
    have := Nat.mul_le_mul hU5_ge (le_trans (by omega : 175 ≤ q2) hq2_pow); omega
  -- Size bound on q3
  have hq3_le : q3 ≤ 111818 := by
    by_contra h
    have h1 : 173 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 175 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 111819 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have h4 : 111821 ≤ q4 ^ e4 := le_trans (by omega) hq4_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hp4 := Nat.mul_le_mul hp3 h4
    have hbig : LIMIT ≤ 2641665 * 173 * 175 * 111819 * 111821 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT := hn_lt
    omega
  -- Lift q3^e3
  have hndq3 : ¬ q3 ∣ P * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix4_of_gt31 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hcov7 : GoodCov (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors (U4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    goodCov_mul_prime_pow (by positivity) hq3p hndq3 hcov6 (by omega) e3
  have hU7_ge : 11328480090375 ≤ U4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
    have := Nat.mul_le_mul hU6_ge (le_trans (by omega : 177 ≤ q3) hq3_pow); omega
  -- Size bound on q4
  have hq4_le : q4 ≤ 70642301 := by
    by_contra h
    have h1 : 173 ≤ q1 ^ e1 := le_trans hq1_lo hq1_pow
    have h2 : 175 ≤ q2 ^ e2 := le_trans (by omega) hq2_pow
    have h3 : 177 ≤ q3 ^ e3 := le_trans (by omega) hq3_pow
    have h4 : 70642302 ≤ q4 ^ e4 := le_trans (by omega) hq4_pow
    have hp1 := Nat.mul_le_mul hP_ge h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    have hp4 := Nat.mul_le_mul hp3 h4
    have hbig : LIMIT ≤ 2641665 * 173 * 175 * 177 * 70642302 := by norm_num [LIMIT]
    have : P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT := hn_lt
    omega
  -- Lift q4^e4
  have hndq4 : ¬ q4 ∣ P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    ndvd_mul2 hq4p
      (ndvd_mul2 hq4p
        (ndvd_mul2 hq4p (ndvd_prefix4_of_gt31 hq4p (by omega)) (ndvd_pow hq4p hq1p (by omega) e1))
        (ndvd_pow hq4p hq2p (by omega) e2))
      (ndvd_pow hq4p hq3p (by omega) e3)
  have hcov8 : GoodCov (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).divisors
      (U4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    goodCov_mul_prime_pow (by positivity) hq4p hndq4 hcov7 (by omega) e4
  refine ⟨U4 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, ?_, hcov8⟩
  have hM2U2 : 3705 * U2 = 2965 * M2 := by
    dsimp only [U2, M2]; rw [ha_eq, hb_eq]; ring
  dsimp only [U4, P]
  calc 3705 * (U2 * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)
      = (3705 * U2) * (23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
    _ = (2965 * M2) * (23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by rw [hM2U2]
    _ = 2965 * (M2 * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring

private lemma delta_eq_30_of_box {a b c d q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1_lo : 173 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq1_odd : Odd q1) (hq2_odd : Odd q2) (hq3_odd : Odd q3) (hq4_odd : Odd q4)
    (hn_lt : 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hw : (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors,
      x.Deficient) :
    let n := 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4
    ∑ x ∈ n.divisors, x = 2 * n + 30 := by
  set P := 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d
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
        (ndvd_mul2 hq4p (ndvd_prefix4_of_gt31 hq4p (by omega)) (ndvd_pow hq4p hq1p (by omega) e1))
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
  have hΔ_lt : 89 * Δ < n := by
    have hq4_179 : 179 ≤ q4 := by omega
    have h1 : Δ * (q4 - 1) < 2 * n := by
      have hsub : (∑ x ∈ n.divisors, x) = 2 * n + Δ := by omega
      rw [hsub] at hsig_bound
      have hmul : (2 * n + Δ) * (q4 - 1) + 2 * n = 2 * n * q4 + Δ * (q4 - 1) := by
        zify [show 1 ≤ q4 by omega]; ring
      omega
    have h2 : 178 * Δ ≤ Δ * (q4 - 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Δ (by omega)
    omega
  rcases goodCov_n_of_box ha hb hc hd he1 he2 he3 he4
      hq1p hq2p hq3p hq4p hq1_lo hq12 hq23 hq34 hn_lt with ⟨U, hUeq, hcov⟩
  have hUeq' : 3705 * U = 2965 * n := hUeq
  have hΔ_le_U : Δ ≤ U := by
    have : 3705 * Δ < 3705 * U := by omega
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
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
    have hndq2 : ¬ q2 ∣ P * q1 ^ e1 :=
      ndvd_mul2 hq2p (ndvd_prefix4_of_gt31 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
    have hndq3 : ¬ q3 ∣ P * q1 ^ e1 * q2 ^ e2 :=
      ndvd_mul2 hq3p
        (ndvd_mul2 hq3p (ndvd_prefix4_of_gt31 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
        (ndvd_pow hq3p hq2p (by omega) e2)
    rw [hsig_n, sig_mul_pow hq3p hndq3 e3, sig_mul_pow hq2p hndq2 e2,
      sig_mul_pow hq1p (ndvd_prefix4_of_gt31 hq1p (by omega)) e1, sig_prefix4]
  have h3_sig : 3 ∣ ∑ x ∈ n.divisors, x := by
    rw [hsig_full]
    refine ⟨8 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4, by ring⟩
  have h3_n : 3 ∣ n := by
    dsimp only [n, M3, P]
    refine ⟨5 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have h3_Δ : 3 ∣ Δ := Nat.dvd_sub h3_sig (dvd_mul_of_dvd_right h3_n 2)
  have h4_sig : (∑ x ∈ n.divisors, x) % 4 = 0 := by
    have h4 : 4 ∣ ∑ x ∈ n.divisors, x := by
      rw [hsig_full]
      refine ⟨6 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4, by ring⟩
    exact Nat.mod_eq_zero_of_dvd h4
  have hn_odd : Odd n := by
    dsimp only [n, M3, P]
    have o15 : Odd (15 : ℕ) := by decide
    have o13 : Odd (13 ^ a) := Odd.pow (by decide)
    have o19 : Odd (19 ^ b) := Odd.pow (by decide)
    have o23 : Odd (23 ^ c) := Odd.pow (by decide)
    have o31 : Odd (31 ^ d) := Odd.pow (by decide)
    exact (((((((o15.mul o13).mul o19).mul o23).mul o31).mul (Odd.pow hq1_odd)).mul
      (Odd.pow hq2_odd)).mul (Odd.pow hq3_odd)).mul (Odd.pow hq4_odd)
  have h4_Δ : Δ % 4 = 2 := mod4_sub_two_mul_odd h4_sig hn_odd hAb
  have hΔ30 : Δ = 30 := gap_eq_30 hgap h3_Δ h4_Δ
  have h := (Nat.sub_eq_iff_eq_add (le_of_lt hAb)).mp hΔ30
  rw [Nat.add_comm] at h; exact h

/- ### 4. Certified prime list on `[173, 961)` and 4-tail sound nested refutation -/

private def isNoSmallDiv (q : ℕ) : Bool :=
  q % 2 == 1 && q % 3 != 0 && q % 5 != 0 && q % 7 != 0 && q % 11 != 0 &&
  q % 13 != 0 && q % 17 != 0 && q % 19 != 0 && q % 23 != 0 && q % 29 != 0

private lemma isNoSmallDiv_of_prime {q : ℕ} (hq : q.Prime) (hgt : 29 < q) :
    isNoSmallDiv q = true := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have nd : ∀ p, 1 < p → p ≤ 29 → q % p ≠ 0 := by
    intro p hp1 hp2 h0
    rcases hq.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  simp only [isNoSmallDiv, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hodd, nd 3 (by omega) (by omega)⟩, nd 5 (by omega) (by omega)⟩,
    nd 7 (by omega) (by omega)⟩, nd 11 (by omega) (by omega)⟩,
    nd 13 (by omega) (by omega)⟩, nd 17 (by omega) (by omega)⟩,
    nd 19 (by omega) (by omega)⟩, nd 23 (by omega) (by omega)⟩, nd 29 (by omega) (by omega)⟩

private def checkPrimeCover : ℕ → ℕ → List ℕ → Bool
  | 0, _, [] => true
  | 0, _, _ :: _ => false
  | fuel + 1, cur, [] =>
      !isNoSmallDiv cur && checkPrimeCover fuel (cur + 2) []
  | fuel + 1, cur, p :: ps =>
      if cur < p then !isNoSmallDiv cur && checkPrimeCover fuel (cur + 2) (p :: ps)
      else cur == p && checkPrimeCover fuel (cur + 2) ps

private lemma checkPrimeCover_sound {fuel cur : ℕ} {ps : List ℕ}
    (hodd : cur % 2 = 1) (hchk : checkPrimeCover fuel cur ps = true) :
    (∀ q, cur ≤ q → q < cur + 2 * fuel → q % 2 = 1 → isNoSmallDiv q = true → q ∈ ps) ∧
    ps.Pairwise (· < ·) ∧
    (∀ x ∈ ps, cur ≤ x ∧ x < cur + 2 * fuel) := by
  induction fuel generalizing cur ps with
  | zero =>
    cases ps with
    | nil =>
      refine ⟨fun q h1 h2 => by omega, List.Pairwise.nil, fun x hx => by cases hx⟩
    | cons p rest => simp [checkPrimeCover] at hchk
  | succ fuel ih =>
    cases ps with
    | nil =>
      simp only [checkPrimeCover, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      rcases ih (by omega) hchk.2 with ⟨hmem, _, _⟩
      refine ⟨?_, List.Pairwise.nil, fun x hx => by cases hx⟩
      intro q hlo hhi hqodd hnsd
      by_cases hqeq : q = cur
      · subst hqeq; exact absurd (hchk.1.symm.trans hnsd) Bool.false_ne_true
      · exact hmem q (by omega) (by omega) hqodd hnsd
    | cons p rest =>
      simp only [checkPrimeCover] at hchk
      split_ifs at hchk with hlt
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
        rcases ih (by omega) hchk.2 with ⟨hmem, hpw, hbnd⟩
        refine ⟨?_, hpw, fun x hx => by rcases hbnd x hx with ⟨h1, h2⟩; exact ⟨by omega, by omega⟩⟩
        intro q hlo hhi hqodd hnsd
        by_cases hqeq : q = cur
        · subst hqeq; exact absurd (hchk.1.symm.trans hnsd) Bool.false_ne_true
        · exact hmem q (by omega) (by omega) hqodd hnsd
      · simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨heq, hrest⟩
        rcases ih (by omega) hrest with ⟨hmem, hpw, hbnd⟩
        refine ⟨?_, ?_, ?_⟩
        · intro q hlo hhi hqodd hnsd
          by_cases hqeq : q = cur
          · subst hqeq; rw [heq]; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem p (hmem q (by omega) (by omega) hqodd hnsd)
        · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hpw⟩
          have := (hbnd x hx).1; omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · rcases hbnd x hx' with ⟨h1, h2⟩; exact ⟨by omega, by omega⟩

private def qCands173 : List ℕ := [
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
  457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
  569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
  659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
  769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
  881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953
]

private lemma qCands173_cover : checkPrimeCover 394 173 qCands173 = true := by
  decide +kernel

private lemma qCands173_props :
    (∀ q, 173 ≤ q → q < 961 → q.Prime → q ∈ qCands173) ∧
    qCands173.Pairwise (· < ·) ∧
    (∀ x ∈ qCands173, 173 ≤ x ∧ x < 961) := by
  rcases checkPrimeCover_sound (by norm_num : 173 % 2 = 1) qCands173_cover with ⟨hmem, hpw, hbnd⟩
  refine ⟨?_, hpw, fun x hx => by rcases hbnd x hx with ⟨h1, h2⟩; exact ⟨h1, by omega⟩⟩
  intro q hlo hhi hqp
  have hodd : q % 2 = 1 := by rcases hqp.eq_two_or_odd with rfl | h <;> omega
  exact hmem q hlo (by omega) hodd (isNoSmallDiv_of_prime hqp (by omega))

private def badSE (se : ℕ) : Bool :=
  se % 13 == 0 || se % 19 == 0 || se % 23 == 0 || se % 31 == 0

private lemma badSE_false_of_ndvd {se : ℕ}
    (h13 : ¬ 13 ∣ se) (h19 : ¬ 19 ∣ se) (h23 : ¬ 23 ∣ se) (h31 : ¬ 31 ∣ se) :
    badSE se = false := by
  simp only [badSE, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨fun h => h13 (Nat.dvd_of_mod_eq_zero h), fun h => h19 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h23 (Nat.dvd_of_mod_eq_zero h)⟩, fun h => h31 (Nat.dvd_of_mod_eq_zero h)⟩

private def checkQ4_30 (q3 M3 S3 : ℕ) : Bool :=
  let D3 := 2 * M3 - S3
  let bad1 :=
    30 < S3 && (S3 - 30) % D3 == 0 &&
    (let q4 := (S3 - 30) / D3
     q3 + 2 ≤ q4 && q4 % 2 == 1 && q4 % 3 != 0 && q4 % 5 != 0 && q4 % 7 != 0 && M3 * q4 < LIMIT)
  let q4b := S3 / D3 + 1
  let bad2 :=
    q3 + 2 ≤ q4b && q4b % 2 == 1 && q4b % 3 != 0 && q4b % 5 != 0 && q4b % 7 != 0 &&
    M3 * q4b * q4b < LIMIT && 30 < S3 && (S3 - 30) % q4b == 0 &&
    !(2 * (M3 * q4b * q4b) + 30 < S3 * (1 + q4b + q4b * q4b))
  !bad1 && !bad2

private lemma checkQ4_30_sound {q3 M3 S3 q4 e4 : ℕ}
    (hq3_lo : 173 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq4p : q4.Prime) (hq4_odd : Odd q4) (he4 : 1 ≤ e4)
    (hS3_gt : 30 < S3) (hM3_def : S3 < 2 * M3)
    (hsize : M3 * q4 ^ e4 < LIMIT)
    (hM3q4_def : 2 ≤ e4 → S3 * (q4 + 1) < 2 * (M3 * q4))
    (heq : S3 * sigmaPE q4 e4 = 2 * (M3 * q4 ^ e4) + 30)
    (hchk : checkQ4_30 q3 M3 S3 = true) : False := by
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
  simp only [checkQ4_30, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨hnot1, hnot2⟩
  by_cases he4_1 : e4 = 1
  · subst he4_1
    rw [sigmaPE_one, pow_one] at heq
    have hD3q4 : D3 * q4 = S3 - 30 := by
      have hsum : D3 * q4 + 30 = S3 := by
        have : 2 * M3 = S3 + D3 := by omega
        nlinarith
      omega
    have hmod : (S3 - 30) % D3 = 0 := by rw [← hD3q4, Nat.mul_mod_right]
    have hdiv : (S3 - 30) / D3 = q4 := by rw [← hD3q4, Nat.mul_div_right q4 hD3_pos]
    have hsize1 : M3 * q4 < LIMIT := by simpa [pow_one] using hsize
    have hbad1_true :
        (30 < S3 && (S3 - 30) % D3 == 0 &&
          (let q4' := (S3 - 30) / D3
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
            < (2 * (M3 * q4 ^ e4) + 30) * (q4 - 1) :=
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
    have hq4_dvd : (S3 - 30) % q4 = 0 := by
      have he4_sub : e4 = (e4 - 1) + 1 := by omega
      rw [he4_sub, sigmaPE_succ_eq, pow_succ'] at heq
      have hmul : S3 - 30 = q4 * (2 * M3 * q4 ^ (e4 - 1) - S3 * sigmaPE q4 (e4 - 1)) := by
        zify [show 30 ≤ S3 by omega]
        have h1 : (S3 : ℤ) * (1 + (q4 : ℤ) * (sigmaPE q4 (e4 - 1) : ℤ)) =
            2 * ((M3 : ℤ) * ((q4 : ℤ) * (q4 ^ (e4 - 1) : ℤ))) + (30 : ℤ) := by exact_mod_cast heq
        have h2 : (S3 : ℤ) - (30 : ℤ) =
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
    have hnot_gt : ¬ (2 * (M3 * q4 * q4) + 30 < S3 * (1 + q4 + q4 * q4)) := by
      intro hgt
      have hgt' : 2 * (M3 * q4 ^ 2) + 30 < S3 * sigmaPE q4 2 := by
        rw [sigmaPE_two, pow_two]; simpa [mul_assoc] using hgt
      have hcontra := sigmaPE_excess_mono (by omega : 1 ≤ q4) he4_ge2 hgt'
      omega
    have hbad2_true :
        (let q4b := S3 / D3 + 1
         q3 + 2 ≤ q4b && q4b % 2 == 1 && q4b % 3 != 0 && q4b % 5 != 0 && q4b % 7 != 0 &&
         M3 * q4b * q4b < LIMIT && 30 < S3 && (S3 - 30) % q4b == 0 &&
         !(2 * (M3 * q4b * q4b) + 30 < S3 * (1 + q4b + q4b * q4b))) = true := by
      simp only [← hq4_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        beq_iff_eq, bne_iff_ne]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨hq34, hq4_odd_mod⟩, hq4_mod3⟩, hq4_mod5⟩, hq4_mod7⟩, hsz2⟩, hS3_gt⟩, hq4_dvd⟩, hnot_gt⟩
    exact Bool.false_ne_true (hnot2.symm.trans hbad2_true)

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
          rcases hhere with hbad | hc
          · exact absurd (hnd.symm.trans hbad) Bool.false_ne_true
          · exact hcont _ _ hc
        · have hpe : p ^ k * p = p ^ (k + 1) := by rw [pow_succ]
          rw [hpe] at hnext
          have hnext' : checkExpMod p rp cont fuel P S (p ^ (k + 1)) (sigmaPE p (k + 1)) = true := by
            simpa [sigmaPE] using hnext
          exact ih hnext' e (by omega) hsz hdef hnd

private lemma q3_abund_ineq {M2 S2 q3 e3 q4 e4 : ℕ}
    (hS_lt : S2 < 2 * M2) (hq3 : 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hab : 2 * (M2 * q3 ^ e3 * q4 ^ e4) < S2 * sigmaPE q3 e3 * sigmaPE q4 e4) :
    (2 * M2 - S2) * q3 * q3 < 2 * S2 * q3 + 2 * M2 := by
  have h1 := sigmaPE_mul_sub_lt (p := q3) hq3 e3
  have h2 := sigmaPE_mul_sub_lt (p := q4) (by omega) e4
  have h3 : 2 * M2 * (q3 - 1) * (q4 - 1) < S2 * q3 * q4 := by
    apply Nat.lt_of_mul_lt_mul_right (a := q3 ^ e3 * q4 ^ e4)
    have hprod : sigmaPE q3 e3 * (q3 - 1) * (sigmaPE q4 e4 * (q4 - 1)) <
        (q3 * q3 ^ e3) * (q4 * q4 ^ e4) := Nat.mul_lt_mul'' h1 h2
    have hmul : 2 * (M2 * q3 ^ e3 * q4 ^ e4) * ((q3 - 1) * (q4 - 1)) <
        S2 * sigmaPE q3 e3 * sigmaPE q4 e4 * ((q3 - 1) * (q4 - 1)) :=
      Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega) (by omega))
    have hSpos : 0 < S2 := by
      by_contra h0; have : S2 = 0 := by omega
      subst this; simp at hab
    have hmul2 : S2 * (sigmaPE q3 e3 * (q3 - 1) * (sigmaPE q4 e4 * (q4 - 1))) <
        S2 * ((q3 * q3 ^ e3) * (q4 * q4 ^ e4)) := Nat.mul_lt_mul_of_pos_left hprod hSpos
    calc 2 * M2 * (q3 - 1) * (q4 - 1) * (q3 ^ e3 * q4 ^ e4)
        = 2 * (M2 * q3 ^ e3 * q4 ^ e4) * ((q3 - 1) * (q4 - 1)) := by ring
      _ < S2 * sigmaPE q3 e3 * sigmaPE q4 e4 * ((q3 - 1) * (q4 - 1)) := hmul
      _ = S2 * (sigmaPE q3 e3 * (q3 - 1) * (sigmaPE q4 e4 * (q4 - 1))) := by ring
      _ < S2 * ((q3 * q3 ^ e3) * (q4 * q4 ^ e4)) := hmul2
      _ = S2 * q3 * q4 * (q3 ^ e3 * q4 ^ e4) := by ring
  have hq4_ratio : q4 * (q3 + 1) ≤ (q4 - 1) * (q3 + 2) := by
    zify [show 1 ≤ q4 by omega]; nlinarith
  have h4 : 2 * M2 * (q3 - 1) * (q3 + 1) * (q4 - 1) < S2 * q3 * (q3 + 2) * (q4 - 1) := by
    calc 2 * M2 * (q3 - 1) * (q3 + 1) * (q4 - 1)
        = (2 * M2 * (q3 - 1) * (q4 - 1)) * (q3 + 1) := by ring
      _ < (S2 * q3 * q4) * (q3 + 1) := Nat.mul_lt_mul_of_pos_right h3 (by omega)
      _ = S2 * q3 * (q4 * (q3 + 1)) := by ring
      _ ≤ S2 * q3 * ((q4 - 1) * (q3 + 2)) := Nat.mul_le_mul_left _ hq4_ratio
      _ = S2 * q3 * (q3 + 2) * (q4 - 1) := by ring
  have h5 : 2 * M2 * (q3 - 1) * (q3 + 1) < S2 * q3 * (q3 + 2) :=
    Nat.lt_of_mul_lt_mul_right h4
  set D2 := 2 * M2 - S2
  have h2M2 : 2 * M2 = S2 + D2 := by omega
  zify [show 1 ≤ q3 by omega] at h5
  have h6 : (2 * (M2 : ℤ)) * ((q3 : ℤ) - 1) * ((q3 : ℤ) + 1) < (S2 : ℤ) * (q3 : ℤ) * ((q3 : ℤ) + 2) := h5
  have h2M2z : (2 * (M2 : ℤ)) = (S2 : ℤ) + (D2 : ℤ) := by exact_mod_cast h2M2
  have h7 : (D2 : ℤ) * (q3 : ℤ) * (q3 : ℤ) < 2 * (S2 : ℤ) * (q3 : ℤ) + 2 * (M2 : ℤ) := by
    have hlhs : ((S2 : ℤ) + (D2 : ℤ)) * ((q3 : ℤ) - 1) * ((q3 : ℤ) + 1) =
        (S2 : ℤ) * (q3 : ℤ) * (q3 : ℤ) + (D2 : ℤ) * (q3 : ℤ) * (q3 : ℤ) - ((S2 : ℤ) + (D2 : ℤ)) := by ring
    have hrhs : (S2 : ℤ) * (q3 : ℤ) * ((q3 : ℤ) + 2) =
        (S2 : ℤ) * (q3 : ℤ) * (q3 : ℤ) + 2 * (S2 : ℤ) * (q3 : ℤ) := by ring
    rw [h2M2z, hlhs, hrhs] at h6
    linarith
  exact_mod_cast h7

private lemma q3_stop_mono {M2 S2 q0 q : ℕ}
    (hlo : S2 < (2 * M2 - S2) * q0) (hle : q0 ≤ q)
    (hstop : 2 * S2 * q0 + 2 * M2 ≤ (2 * M2 - S2) * q0 * q0) :
    2 * S2 * q + 2 * M2 ≤ (2 * M2 - S2) * q * q := by
  set D2 := 2 * M2 - S2
  have hdz : (S2 : ℤ) < (D2 : ℤ) * (q0 : ℤ) := by exact_mod_cast hlo
  have hlez : (q0 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hle
  have hsz : 2 * (S2 : ℤ) * (q0 : ℤ) + 2 * (M2 : ℤ) ≤ (D2 : ℤ) * (q0 : ℤ) * (q0 : ℤ) := by
    exact_mod_cast hstop
  have hdiff : (0 : ℤ) ≤ ((q : ℤ) - (q0 : ℤ)) *
      ((D2 : ℤ) * ((q : ℤ) + (q0 : ℤ)) - 2 * (S2 : ℤ)) := by
    have h1 : (0 : ℤ) ≤ (q : ℤ) - (q0 : ℤ) := by linarith
    have h2 : (0 : ℤ) ≤ (D2 : ℤ) * ((q : ℤ) + (q0 : ℤ)) - 2 * (S2 : ℤ) := by
      have : (D2 : ℤ) * (q0 : ℤ) ≤ (D2 : ℤ) * (q : ℤ) :=
        mul_le_mul_of_nonneg_left hlez (by omega)
      linarith
    exact mul_nonneg h1 h2
  have hres : 2 * (S2 : ℤ) * (q : ℤ) + 2 * (M2 : ℤ) ≤ (D2 : ℤ) * (q : ℤ) * (q : ℤ) := by nlinarith
  exact_mod_cast hres

private def checkQ3List (M2 S2 qStart : ℕ) : List ℕ → Bool
  | [] =>
      let D2 := 2 * M2 - S2
      decide (LIMIT ≤ M2 * 961 * 963) ||
      (decide (S2 < D2 * 961) && decide (2 * S2 * 961 + 2 * M2 ≤ D2 * 961 * 961))
  | p :: qs =>
      if p < qStart then checkQ3List M2 S2 qStart qs
      else if LIMIT ≤ M2 * p * (p + 2) then true
      else if 2 * S2 * p + 2 * M2 ≤ (2 * M2 - S2) * p * p then true
      else
        checkExpMod p (p + 2) (checkQ4_30 p) 4 M2 S2 p (1 + p) &&
        checkQ3List M2 S2 qStart qs

private lemma checkQ3List_sound {M2 S2 qStart : ℕ} {qs : List ℕ}
    (hS_gt : 30 < S2) (hS_lt : S2 < 2 * M2)
    (hqS_lo : S2 < (2 * M2 - S2) * qStart)
    (hsort : qs.Pairwise (· < ·))
    (hbnd : ∀ x ∈ qs, 173 ≤ x ∧ x < 961)
    (hchk : checkQ3List M2 S2 qStart qs = true) :
    ∀ q3 e3 q4 e4, qStart ≤ q3 → 173 ≤ q3 → q3 + 2 ≤ q4 →
      (q3 ∈ qs ∨ 961 ≤ q3) →
      q4.Prime → Odd q4 → 1 ≤ e3 → 1 ≤ e4 →
      M2 * q3 ^ e3 * q4 ^ e4 < LIMIT →
      S2 * sigmaPE q3 e3 < 2 * (M2 * q3 ^ e3) →
      (2 ≤ e4 → S2 * sigmaPE q3 e3 * (q4 + 1) < 2 * (M2 * q3 ^ e3 * q4)) →
      badSE (sigmaPE q3 e3) = false →
      S2 * sigmaPE q3 e3 * sigmaPE q4 e4 = 2 * (M2 * q3 ^ e3 * q4 ^ e4) + 30 →
      False := by
  induction qs with
  | nil =>
    intro q3 e3 q4 e4 _ _ hq34 hin _ _ he3 he4 hsz _ _ _ heq
    have hq3_ge : 961 ≤ q3 := hin.resolve_left (by simp)
    simp only [checkQ3List, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlim | ⟨hlo961, hab⟩
    · have h1 : 961 ≤ q3 ^ e3 := le_trans hq3_ge (le_pow_of_pos q3 he3)
      have h2 : 963 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have : M2 * 961 * 963 ≤ M2 * q3 ^ e3 * q4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M2 h1) h2
      omega
    · have hab_n : 2 * (M2 * q3 ^ e3 * q4 ^ e4) < S2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
      have hab_q3 : (2 * M2 - S2) * q3 * q3 < 2 * S2 * q3 + 2 * M2 :=
        q3_abund_ineq hS_lt (by omega) hq34 hab_n
      have hmono := q3_stop_mono hlo961 hq3_ge hab
      omega
  | cons p rest ih =>
    intro q3 e3 q4 e4 hqS_le h173 hq34 hin hq4p hq4o he3 he4 hsz hdef3 hdef4 h3nd heq
    rcases List.pairwise_cons.mp hsort with ⟨hp_lt_rest, hrest_sort⟩
    have hp_bnd := hbnd p (List.mem_cons_self ..)
    have hrest_bnd : ∀ x ∈ rest, 173 ≤ x ∧ x < 961 := fun x hx => hbnd x (List.mem_cons_of_mem p hx)
    simp only [checkQ3List] at hchk
    by_cases hltS : p < qStart
    · rw [if_pos hltS] at hchk
      have hin' : q3 ∈ rest ∨ 961 ≤ q3 := by
        rcases hin with hmem | hge
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · exact Or.inl hrest
        · exact Or.inr hge
      exact ih hrest_sort hrest_bnd hchk q3 e3 q4 e4 hqS_le h173 hq34 hin' hq4p hq4o he3 he4 hsz hdef3 hdef4 h3nd heq
    · rw [if_neg hltS] at hchk
      have hp_le_q3 : p ≤ q3 := by
        rcases hin with hmem | hge
        · rcases List.mem_cons.mp hmem with rfl | hrest
          · exact le_refl _
          · exact le_of_lt (hp_lt_rest q3 hrest)
        · omega
      by_cases hlim : LIMIT ≤ M2 * p * (p + 2)
      · have h1 : p ≤ q3 ^ e3 := le_trans hp_le_q3 (le_pow_of_pos q3 he3)
        have h2 : p + 2 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
        have : M2 * p * (p + 2) ≤ M2 * q3 ^ e3 * q4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left M2 h1) h2
        omega
      · rw [if_neg hlim] at hchk
        by_cases hab : 2 * S2 * p + 2 * M2 ≤ (2 * M2 - S2) * p * p
        · have hab_n : 2 * (M2 * q3 ^ e3 * q4 ^ e4) < S2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
          have hab_q3 : (2 * M2 - S2) * q3 * q3 < 2 * S2 * q3 + 2 * M2 :=
            q3_abund_ineq hS_lt (by omega) hq34 hab_n
          have hp_lo : S2 < (2 * M2 - S2) * p := by
            have := Nat.mul_le_mul_left (2 * M2 - S2) (by omega : qStart ≤ p)
            omega
          have hmono := q3_stop_mono hp_lo hp_le_q3 hab
          omega
        · rw [if_neg hab, Bool.and_eq_true] at hchk
          rcases hchk with ⟨hhere, hnext⟩
          by_cases hq3_eq : q3 = p
          · subst hq3_eq
            have hce : checkExpMod q3 (q3 + 2) (checkQ4_30 q3) 4 M2 S2 (q3 ^ 1) (sigmaPE q3 1) = true := by
              simpa [pow_one, sigmaPE_one, Nat.add_comm] using hhere
            have hsz_e3 : M2 * q3 ^ e3 * (q3 + 2) < LIMIT := by
              have h2 : q3 + 2 ≤ q4 ^ e4 := le_trans hq34 (le_pow_of_pos q4 he4)
              have : M2 * q3 ^ e3 * (q3 + 2) ≤ M2 * q3 ^ e3 * q4 ^ e4 := Nat.mul_le_mul_left _ h2
              omega
            have hBad : ∀ M3 S3, checkQ4_30 q3 M3 S3 = true →
                (M3 = M2 * q3 ^ e3 ∧ S3 = S2 * sigmaPE q3 e3 → False) := by
              intro M3 S3 hcq ⟨hM, hS⟩
              subst hM; subst hS
              have hS3_gt30 : 30 < S2 * sigmaPE q3 e3 :=
                lt_of_lt_of_le hS_gt (Nat.le_mul_of_pos_right _ (sigmaPE_pos q3 e3))
              exact checkQ4_30_sound h173 hq34 hq4p hq4o he4 hS3_gt30 hdef3 hsz hdef4 heq hcq
            exact checkExpMod_sound (p := q3) (rp := q3 + 2) (by omega) hBad hce e3 he3
              hsz_e3 hdef3 h3nd ⟨rfl, rfl⟩
          · have hin' : q3 ∈ rest ∨ 961 ≤ q3 := by
              rcases hin with hmem | hge
              · rcases List.mem_cons.mp hmem with rfl | hrest
                · exact absurd rfl hq3_eq
                · exact Or.inl hrest
              · exact Or.inr hge
            exact ih hrest_sort hrest_bnd hnext q3 e3 q4 e4 hqS_le h173 hq34 hin' hq4p hq4o he3 he4 hsz hdef3 hdef4 h3nd heq

private def checkTailQ3 (q2 : ℕ) (rest : List ℕ) (M2 S2 : ℕ) : Bool :=
  if LIMIT ≤ M2 * (q2 + 2) * (q2 + 4) then true
  else if 2 * M2 ≤ S2 then true
  else
    let D2 := 2 * M2 - S2
    let qStart := max (q2 + 2) (S2 / D2 + 1)
    if LIMIT ≤ M2 * qStart * (qStart + 2) then true
    else checkQ3List M2 S2 qStart rest

private lemma checkTailQ3_sound {q2 M2 S2 q3 e3 q4 e4 : ℕ} {rest : List ℕ}
    (hS_gt : 30 < S2) (hS_lt : S2 < 2 * M2)
    (hq2_lo : 173 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hsort : rest.Pairwise (· < ·))
    (hbnd : ∀ x ∈ rest, 173 ≤ x ∧ x < 961)
    (hq3_in : q3 ∈ rest ∨ 961 ≤ q3)
    (hq4p : q4.Prime) (hq4o : Odd q4)
    (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hsz : M2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hdef_q3 : S2 * (q3 + 1) < 2 * (M2 * q3))
    (hdef3 : S2 * sigmaPE q3 e3 < 2 * (M2 * q3 ^ e3))
    (hdef4 : 2 ≤ e4 → S2 * sigmaPE q3 e3 * (q4 + 1) < 2 * (M2 * q3 ^ e3 * q4))
    (h3nd : badSE (sigmaPE q3 e3) = false)
    (heq : S2 * sigmaPE q3 e3 * sigmaPE q4 e4 = 2 * (M2 * q3 ^ e3 * q4 ^ e4) + 30)
    (hchk : checkTailQ3 q2 rest M2 S2 = true) : False := by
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
    set qStart := max (q2 + 2) (S2 / D2 + 1)
    have hq3_gt_SD : S2 / D2 + 1 ≤ q3 := by
      have hSq3 : S2 < D2 * q3 := by
        have : 2 * M2 = S2 + D2 := by omega
        nlinarith
      have hdm := Nat.div_add_mod S2 D2
      have h1 : D2 * (S2 / D2) < D2 * q3 := by omega
      have h2 : S2 / D2 < q3 := Nat.lt_of_mul_lt_mul_left h1
      omega
    have hqStart_le : qStart ≤ q3 := max_le hq23 hq3_gt_SD
    by_cases hlimS : LIMIT ≤ M2 * qStart * (qStart + 2)
    · have h1 : qStart ≤ q3 ^ e3 := le_trans hqStart_le (le_pow_of_pos q3 he3)
      have h2 : qStart + 2 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have : M2 * qStart * (qStart + 2) ≤ M2 * q3 ^ e3 * q4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M2 h1) h2
      omega
    · rw [if_neg hlimS] at hchk
      have hqStart_lo : S2 < D2 * qStart := by
        have h1 : S2 / D2 + 1 ≤ qStart := le_max_right _ _
        have hdm := Nat.div_add_mod S2 D2
        have hmlt := Nat.mod_lt S2 hD2_pos
        have h2 := Nat.mul_le_mul_left D2 h1
        rw [Nat.mul_add, mul_one] at h2
        omega
      exact checkQ3List_sound hS_gt hS_lt hqStart_lo hsort hbnd hchk
        q3 e3 q4 e4 hqStart_le (by omega) hq34 hq3_in hq4p hq4o he3 he4 hsz hdef3 hdef4 h3nd heq

private lemma q2_stop_3_contra {M1 S1 qCap q2 e2 q3 e3 q4 e4 : ℕ}
    (hS_pos : 0 < S1) (hqCap_lo : 2 ≤ qCap)
    (hq2_ge : qCap ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hcap : S1 * qCap * (qCap + 2) * (qCap + 4) ≤ 2 * M1 * (qCap - 1) * (qCap + 1) * (qCap + 3))
    (hAb : 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
      S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) : False := by
  have hb1 := sigmaPE_bound_step (p := qCap) (q := q2) (e := e2) hqCap_lo hq2_ge
  have hb2 := sigmaPE_bound_step (p := qCap + 2) (q := q3) (e := e3) (by omega) (by omega)
  have hb3 := sigmaPE_bound_step (p := qCap + 4) (q := q4) (e := e4) (by omega) (by omega)
  have hsub2 : qCap + 2 - 1 = qCap + 1 := by omega
  have hsub3 : qCap + 4 - 1 = qCap + 3 := by omega
  rw [hsub2] at hb2
  rw [hsub3] at hb3
  have hprod12 := Nat.mul_lt_mul'' hb1 hb2
  have hprod123 := Nat.mul_lt_mul'' hprod12 hb3
  have hmul : S1 * ((sigmaPE q2 e2 * (qCap - 1)) * (sigmaPE q3 e3 * (qCap + 1)) * (sigmaPE q4 e4 * (qCap + 3))) <
      S1 * ((qCap * q2 ^ e2) * ((qCap + 2) * q3 ^ e3) * ((qCap + 4) * q4 ^ e4)) :=
    Nat.mul_lt_mul_of_pos_left hprod123 hS_pos
  have hpos_den : 0 < (qCap - 1) * (qCap + 1) * (qCap + 3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hlt_rhs : 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) * ((qCap - 1) * (qCap + 1) * (qCap + 3)) <
      (S1 * qCap * (qCap + 2) * (qCap + 4)) * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    calc 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) * ((qCap - 1) * (qCap + 1) * (qCap + 3))
        < (S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * ((qCap - 1) * (qCap + 1) * (qCap + 3)) :=
          Nat.mul_lt_mul_of_pos_right hAb hpos_den
      _ = S1 * ((sigmaPE q2 e2 * (qCap - 1)) * (sigmaPE q3 e3 * (qCap + 1)) * (sigmaPE q4 e4 * (qCap + 3))) := by ring
      _ < S1 * ((qCap * q2 ^ e2) * ((qCap + 2) * q3 ^ e3) * ((qCap + 4) * q4 ^ e4)) := hmul
      _ = (S1 * qCap * (qCap + 2) * (qCap + 4)) * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
  have hle_rhs : (S1 * qCap * (qCap + 2) * (qCap + 4)) * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4) ≤
      2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) * ((qCap - 1) * (qCap + 1) * (qCap + 3)) := by
    have := Nat.mul_le_mul_right (q2 ^ e2 * q3 ^ e3 * q4 ^ e4) hcap
    calc (S1 * qCap * (qCap + 2) * (qCap + 4)) * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4)
        ≤ (2 * M1 * (qCap - 1) * (qCap + 1) * (qCap + 3)) * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := this
      _ = 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) * ((qCap - 1) * (qCap + 1) * (qCap + 3)) := by ring
  exact absurd (lt_of_lt_of_le hlt_rhs hle_rhs) (lt_irrefl _)

private def checkQ2List (M1 S1 : ℕ) : List ℕ → Bool
  | [] => false
  | p :: qs =>
      if LIMIT ≤ M1 * p * (p + 2) * (p + 4) then true
      else if S1 * p * (p + 2) * (p + 4) ≤ 2 * M1 * (p - 1) * (p + 1) * (p + 3) then true
      else
        checkExpMod p ((p + 2) * (p + 4)) (checkTailQ3 p qs) 4 M1 S1 p (1 + p) &&
        checkQ2List M1 S1 qs

private lemma checkQ2List_sound {M1 S1 : ℕ} {ql : List ℕ}
    (hS_gt : 30 < S1)
    (hsort : ql.Pairwise (· < ·))
    (hbnd : ∀ x ∈ ql, 173 ≤ x ∧ x < 961)
    (hchk : checkQ2List M1 S1 ql = true) :
    ∀ q2 e2 q3 e3 q4 e4, 173 ≤ q2 → q2 + 2 ≤ q3 → q3 + 2 ≤ q4 →
      (q2 ∈ ql ∨ 961 ≤ q2) → (q3 ∈ ql ∨ 961 ≤ q3) →
      q4.Prime → Odd q4 → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 →
      M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT →
      S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2) →
      S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3) →
      S1 * sigmaPE q2 e2 * sigmaPE q3 e3 < 2 * (M1 * q2 ^ e2 * q3 ^ e3) →
      (2 ≤ e4 → S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) < 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4)) →
      badSE (sigmaPE q2 e2) = false → badSE (sigmaPE q3 e3) = false →
      S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 =
        2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) + 30 →
      False := by
  induction ql with
  | nil => simp [checkQ2List] at hchk
  | cons p rest ih =>
    intro q2 e2 q3 e3 q4 e4 h173 hq23 hq34 hin2 hin3 hq4p hq4o he2 he3 he4
      hsz hdef2 hdef_q3 hdef3 hdef4 h2nd h3nd heq
    rcases List.pairwise_cons.mp hsort with ⟨hp_lt_rest, hrest_sort⟩
    have hp_bnd := hbnd p (List.mem_cons_self ..)
    have hrest_bnd : ∀ x ∈ rest, 173 ≤ x ∧ x < 961 := fun x hx => hbnd x (List.mem_cons_of_mem p hx)
    have hp_le_q2 : p ≤ q2 := by
      rcases hin2 with hmem | hge
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_refl _
        · exact le_of_lt (hp_lt_rest q2 hrest)
      · omega
    simp only [checkQ2List] at hchk
    by_cases hlim : LIMIT ≤ M1 * p * (p + 2) * (p + 4)
    · have h1 : p ≤ q2 ^ e2 := le_trans hp_le_q2 (le_pow_of_pos q2 he2)
      have h2 : p + 2 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have h3 : p + 4 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have hp1 := Nat.mul_le_mul_left M1 h1
      have hp2 := Nat.mul_le_mul hp1 h2
      have hp3 := Nat.mul_le_mul hp2 h3
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : S1 * p * (p + 2) * (p + 4) ≤ 2 * M1 * (p - 1) * (p + 1) * (p + 3)
      · have hAb : 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
            S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
        exact q2_stop_3_contra (by omega) (by omega) hp_le_q2 hq23 hq34 hab hAb
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hhere, hnext⟩
        have hin3' : q3 ∈ rest ∨ 961 ≤ q3 := by
          rcases hin3 with hmem | hge
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · omega
            · exact Or.inl hrest
          · exact Or.inr hge
        by_cases hq2_eq : q2 = p
        · subst hq2_eq
          have hce : checkExpMod q2 ((q2 + 2) * (q2 + 4)) (checkTailQ3 q2 rest) 4 M1 S1 (q2 ^ 1) (sigmaPE q2 1) = true := by
            simpa [pow_one, sigmaPE_one, Nat.add_comm] using hhere
          have hsz_e2 : M1 * q2 ^ e2 * ((q2 + 2) * (q2 + 4)) < LIMIT := by
            have h2 : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (le_pow_of_pos q3 he3)
            have h3 : q2 + 4 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
            have h23 : (q2 + 2) * (q2 + 4) ≤ q3 ^ e3 * q4 ^ e4 := Nat.mul_le_mul h2 h3
            have hmul := Nat.mul_le_mul_left (M1 * q2 ^ e2) h23
            have hassoc : M1 * q2 ^ e2 * (q3 ^ e3 * q4 ^ e4) = M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
            exact lt_of_le_of_lt (hassoc ▸ hmul) hsz
          have hBad : ∀ M2 S2, checkTailQ3 q2 rest M2 S2 = true →
              (M2 = M1 * q2 ^ e2 ∧ S2 = S1 * sigmaPE q2 e2 → False) := by
            intro M2 S2 hct ⟨hM, hS⟩
            subst hM; subst hS
            have hS2_gt : 30 < S1 * sigmaPE q2 e2 :=
              lt_of_lt_of_le hS_gt (Nat.le_mul_of_pos_right _ (sigmaPE_pos q2 e2))
            exact checkTailQ3_sound hS2_gt hdef2 h173 hq23 hq34 hrest_sort hrest_bnd hin3'
              hq4p hq4o he3 he4 hsz hdef_q3 hdef3 hdef4 h3nd heq hct
          exact checkExpMod_sound (p := q2) (rp := (q2 + 2) * (q2 + 4)) (by omega) hBad hce e2 he2
            hsz_e2 hdef2 h2nd ⟨rfl, rfl⟩
        · have hin2' : q2 ∈ rest ∨ 961 ≤ q2 := by
            rcases hin2 with hmem | hge
            · rcases List.mem_cons.mp hmem with rfl | hrest
              · exact absurd rfl hq2_eq
              · exact Or.inl hrest
            · exact Or.inr hge
          exact ih hrest_sort hrest_bnd hnext q2 e2 q3 e3 q4 e4 h173 hq23 hq34 hin2' hin3'
            hq4p hq4o he2 he3 he4 hsz hdef2 hdef_q3 hdef3 hdef4 h2nd h3nd heq

private def checkTailQ2 (q1 : ℕ) (rest : List ℕ) (M1 S1 : ℕ) : Bool :=
  if LIMIT ≤ M1 * (q1 + 2) * (q1 + 4) * (q1 + 6) then true
  else if 2 * M1 ≤ S1 then true
  else checkQ2List M1 S1 rest

private lemma checkTailQ2_sound {q1 M1 S1 q2 e2 q3 e3 q4 e4 : ℕ} {rest : List ℕ}
    (hS_gt : 30 < S1) (hS_lt : S1 < 2 * M1)
    (hq1_lo : 173 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hsort : rest.Pairwise (· < ·))
    (hbnd : ∀ x ∈ rest, 173 ≤ x ∧ x < 961)
    (hq2_in : q2 ∈ rest ∨ 961 ≤ q2) (hq3_in : q3 ∈ rest ∨ 961 ≤ q3)
    (hq4p : q4.Prime) (hq4o : Odd q4)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hsz : M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hdef2 : S1 * sigmaPE q2 e2 < 2 * (M1 * q2 ^ e2))
    (hdef_q3 : S1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (M1 * q2 ^ e2 * q3))
    (hdef3 : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 < 2 * (M1 * q2 ^ e2 * q3 ^ e3))
    (hdef4 : 2 ≤ e4 → S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) < 2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4))
    (h2nd : badSE (sigmaPE q2 e2) = false) (h3nd : badSE (sigmaPE q3 e3) = false)
    (heq : S1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 =
      2 * (M1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) + 30)
    (hchk : checkTailQ2 q1 rest M1 S1 = true) : False := by
  simp only [checkTailQ2] at hchk
  by_cases hlim : LIMIT ≤ M1 * (q1 + 2) * (q1 + 4) * (q1 + 6)
  · have h1 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (le_pow_of_pos q2 he2)
    have h2 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have h3 : q1 + 6 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
    have hp1 := Nat.mul_le_mul_left M1 h1
    have hp2 := Nat.mul_le_mul hp1 h2
    have hp3 := Nat.mul_le_mul hp2 h3
    omega
  · rw [if_neg hlim, if_neg (by omega : ¬ 2 * M1 ≤ S1)] at hchk
    exact checkQ2List_sound hS_gt hsort hbnd hchk q2 e2 q3 e3 q4 e4 (by omega) hq23 hq34
      hq2_in hq3_in hq4p hq4o he2 he3 he4 hsz hdef2 hdef_q3 hdef3 hdef4 h2nd h3nd heq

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
  have hsub2 : qCap + 2 - 1 = qCap + 1 := by omega
  have hsub3 : qCap + 4 - 1 = qCap + 3 := by omega
  have hsub4 : qCap + 6 - 1 = qCap + 5 := by omega
  rw [hsub2] at hb2
  rw [hsub3] at hb3
  rw [hsub4] at hb4
  have hprod12 := Nat.mul_lt_mul'' hb1 hb2
  have hprod123 := Nat.mul_lt_mul'' hprod12 hb3
  have hprod1234 := Nat.mul_lt_mul'' hprod123 hb4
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
  exact absurd (lt_of_lt_of_le hlt_rhs hle_rhs) (lt_irrefl _)

private def checkQ1List (P S : ℕ) : List ℕ → Bool
  | [] => false
  | p :: qs =>
      if LIMIT ≤ P * p * (p + 2) * (p + 4) * (p + 6) then true
      else if S * p * (p + 2) * (p + 4) * (p + 6) ≤ 2 * P * (p - 1) * (p + 1) * (p + 3) * (p + 5) then true
      else
        checkExpMod p ((p + 2) * (p + 4) * (p + 6)) (checkTailQ2 p qs) 4 P S p (1 + p) &&
        checkQ1List P S qs

private lemma checkQ1List_sound {P S : ℕ} {ql : List ℕ}
    (hS_gt : 30 < S)
    (hsort : ql.Pairwise (· < ·))
    (hbnd : ∀ x ∈ ql, 173 ≤ x ∧ x < 961)
    (hchk : checkQ1List P S ql = true) :
    ∀ q1 e1 q2 e2 q3 e3 q4 e4, 173 ≤ q1 → q1 + 2 ≤ q2 → q2 + 2 ≤ q3 → q3 + 2 ≤ q4 →
      (q1 ∈ ql ∨ 961 ≤ q1) → (q2 ∈ ql ∨ 961 ≤ q2) → (q3 ∈ ql ∨ 961 ≤ q3) →
      q4.Prime → Odd q4 → 1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 →
      P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT →
      S * sigmaPE q1 e1 < 2 * (P * q1 ^ e1) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 < 2 * (P * q1 ^ e1 * q2 ^ e2) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3) →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 < 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) →
      (2 ≤ e4 → S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) <
        2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4)) →
      badSE (sigmaPE q1 e1) = false → badSE (sigmaPE q2 e2) = false → badSE (sigmaPE q3 e3) = false →
      S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 =
        2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) + 30 →
      False := by
  induction ql with
  | nil => simp [checkQ1List] at hchk
  | cons p rest ih =>
    intro q1 e1 q2 e2 q3 e3 q4 e4 h173 hq12 hq23 hq34 hin1 hin2 hin3 hq4p hq4o
      he1 he2 he3 he4 hsz hdef1 hdef2 hdef_q3 hdef3 hdef4 h1nd h2nd h3nd heq
    rcases List.pairwise_cons.mp hsort with ⟨hp_lt_rest, hrest_sort⟩
    have hp_bnd := hbnd p (List.mem_cons_self ..)
    have hrest_bnd : ∀ x ∈ rest, 173 ≤ x ∧ x < 961 := fun x hx => hbnd x (List.mem_cons_of_mem p hx)
    have hp_le_q1 : p ≤ q1 := by
      rcases hin1 with hmem | hge
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_refl _
        · exact le_of_lt (hp_lt_rest q1 hrest)
      · omega
    simp only [checkQ1List] at hchk
    by_cases hlim : LIMIT ≤ P * p * (p + 2) * (p + 4) * (p + 6)
    · have h1 : p ≤ q1 ^ e1 := le_trans hp_le_q1 (le_pow_of_pos q1 he1)
      have h2 : p + 2 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
      have h3 : p + 4 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
      have h4 : p + 6 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
      have hp1 := Nat.mul_le_mul_left P h1
      have hp2 := Nat.mul_le_mul hp1 h2
      have hp3 := Nat.mul_le_mul hp2 h3
      have hp4 := Nat.mul_le_mul hp3 h4
      omega
    · rw [if_neg hlim] at hchk
      by_cases hab : S * p * (p + 2) * (p + 4) * (p + 6) ≤ 2 * P * (p - 1) * (p + 1) * (p + 3) * (p + 5)
      · have hAb : 2 * (P * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) <
            S * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
        exact q1_stop_4_contra (by omega) (by omega) hp_le_q1 hq12 hq23 hq34 hab hAb
      · rw [if_neg hab, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hhere, hnext⟩
        have hin2' : q2 ∈ rest ∨ 961 ≤ q2 := by
          rcases hin2 with hmem | hge
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · omega
            · exact Or.inl hrest
          · exact Or.inr hge
        have hin3' : q3 ∈ rest ∨ 961 ≤ q3 := by
          rcases hin3 with hmem | hge
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · omega
            · exact Or.inl hrest
          · exact Or.inr hge
        by_cases hq1_eq : q1 = p
        · subst hq1_eq
          have hce : checkExpMod q1 ((q1 + 2) * (q1 + 4) * (q1 + 6)) (checkTailQ2 q1 rest) 4 P S (q1 ^ 1) (sigmaPE q1 1) = true := by
            simpa [pow_one, sigmaPE_one, Nat.add_comm] using hhere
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
          have hBad : ∀ M1 S1, checkTailQ2 q1 rest M1 S1 = true →
              (M1 = P * q1 ^ e1 ∧ S1 = S * sigmaPE q1 e1 → False) := by
            intro M1 S1 hct ⟨hM, hS⟩
            subst hM; subst hS
            have hS1_gt : 30 < S * sigmaPE q1 e1 :=
              lt_of_lt_of_le hS_gt (Nat.le_mul_of_pos_right _ (sigmaPE_pos q1 e1))
            exact checkTailQ2_sound hS1_gt hdef1 h173 hq12 hq23 hq34 hrest_sort hrest_bnd hin2' hin3'
              hq4p hq4o he2 he3 he4 hsz hdef2 hdef_q3 hdef3 hdef4 h2nd h3nd heq hct
          exact checkExpMod_sound (p := q1) (rp := (q1 + 2) * (q1 + 4) * (q1 + 6)) (by omega) hBad hce e1 he1
            hsz_e1 hdef1 h1nd ⟨rfl, rfl⟩
        · have hin1' : q1 ∈ rest ∨ 961 ≤ q1 := by
            rcases hin1 with hmem | hge
            · rcases List.mem_cons.mp hmem with rfl | hrest
              · exact absurd rfl hq1_eq
              · exact Or.inl hrest
            · exact Or.inr hge
          exact ih hrest_sort hrest_bnd hnext q1 e1 q2 e2 q3 e3 q4 e4 h173 hq12 hq23 hq34 hin1' hin2' hin3'
            hq4p hq4o he1 he2 he3 he4 hsz hdef1 hdef2 hdef_q3 hdef3 hdef4 h1nd h2nd h3nd heq

/- ### 5. Nine balanced `decide +kernel` shards and assembly -/

private abbrev RP_D : ℕ := 959202825
private abbrev RP_C : ℕ := 31 * RP_D
private abbrev RP_B : ℕ := 23 * RP_C
private abbrev RP_A : ℕ := 19 * RP_B

private def chkD (P S : ℕ) : Bool :=
  checkExpMod 31 RP_D (fun P1 S1 => checkQ1List P1 S1 qCands173) 5 P S 31 32

private def chkC (P S : ℕ) : Bool :=
  checkExpMod 23 RP_C chkD 5 P S 23 24

private def chkB (P S : ℕ) : Bool :=
  checkExpMod 19 RP_B chkC 6 P S 19 20

private lemma cert_a1 :
    chkB (15 * 13 ^ 1) (24 * sigmaPE 13 1) = true := by decide +kernel
private lemma cert_a2_b1 :
    chkC (15 * 13 ^ 2 * 19 ^ 1) (24 * sigmaPE 13 2 * sigmaPE 19 1) = true := by decide +kernel
private lemma cert_a2_b2_c1 :
    chkD (15 * 13 ^ 2 * 19 ^ 2 * 23 ^ 1) (24 * sigmaPE 13 2 * sigmaPE 19 2 * sigmaPE 23 1) = true := by decide +kernel
private lemma cert_a2_b2_c2p :
    checkExpMod 23 RP_C chkD 5 (15 * 13 ^ 2 * 19 ^ 2) (24 * sigmaPE 13 2 * sigmaPE 19 2) (23 ^ 2) (sigmaPE 23 2) = true := by decide +kernel
private lemma cert_a2_b3p :
    checkExpMod 19 RP_B chkC 6 (15 * 13 ^ 2) (24 * sigmaPE 13 2) (19 ^ 3) (sigmaPE 19 3) = true := by decide +kernel
private lemma cert_a3_b1 :
    chkC (15 * 13 ^ 3 * 19 ^ 1) (24 * sigmaPE 13 3 * sigmaPE 19 1) = true := by decide +kernel
private lemma cert_a3_b2 :
    chkC (15 * 13 ^ 3 * 19 ^ 2) (24 * sigmaPE 13 3 * sigmaPE 19 2) = true := by decide +kernel
private lemma cert_a3_b3p :
    checkExpMod 19 RP_B chkC 6 (15 * 13 ^ 3) (24 * sigmaPE 13 3) (19 ^ 3) (sigmaPE 19 3) = true := by decide +kernel
private lemma cert_a4p :
    checkExpMod 13 RP_A chkB 8 15 24 (13 ^ 4) (sigmaPE 13 4) = true := by decide +kernel

private lemma sigma4_gt30 {a b c d : ℕ} (ha : 1 ≤ a) :
    30 < 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d := by
  have ha1 : 14 ≤ sigmaPE 13 a := by
    have := sigmaPE_ratio_mono (p := 13) (by norm_num) ha
    have h1 : 13 ≤ 13 ^ a := le_pow_of_pos 13 ha
    rw [pow_one, sigmaPE_one] at this; nlinarith
  have hb1 := sigmaPE_pos 19 b
  have hc1 := sigmaPE_pos 23 c
  have hd1 := sigmaPE_pos 31 d
  have h1 : 0 < sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d := by positivity
  calc 30 < 24 * 14 := by norm_num
    _ ≤ 24 * sigmaPE 13 a := Nat.mul_le_mul_left 24 ha1
    _ ≤ (24 * sigmaPE 13 a) * (sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d) :=
      Nat.le_mul_of_pos_right _ h1
    _ = 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d := by ring

private lemma mul_rp_lt {M p e r L : ℕ} (he : 1 ≤ e) (h : M * p ^ e * r < L) :
    M * (p * r) < L :=
  lt_of_le_of_lt
    (calc M * (p * r) ≤ M * (p ^ e * r) :=
            Nat.mul_le_mul_left M (Nat.mul_le_mul_right r (le_pow_of_pos p he))
      _ = M * p ^ e * r := (mul_assoc M (p ^ e) r).symm)
    h

private lemma dispatch_certs {a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hsz_a : 15 * 13 ^ a * RP_A < LIMIT)
    (hsz_b : 15 * 13 ^ a * 19 ^ b * RP_B < LIMIT)
    (hsz_c : 15 * 13 ^ a * 19 ^ b * 23 ^ c * RP_C < LIMIT)
    (hsz_d : 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * RP_D < LIMIT)
    (hdef_a : 24 * sigmaPE 13 a < 2 * (15 * 13 ^ a))
    (hdef_b : 24 * sigmaPE 13 a * sigmaPE 19 b < 2 * (15 * 13 ^ a * 19 ^ b))
    (hdef_c : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c < 2 * (15 * 13 ^ a * 19 ^ b * 23 ^ c))
    (hdef_d : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d <
      2 * (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d))
    (hnd_a : badSE (sigmaPE 13 a) = false)
    (hnd_b : badSE (sigmaPE 19 b) = false)
    (hnd_c : badSE (sigmaPE 23 c) = false)
    (hnd_d : badSE (sigmaPE 31 d) = false)
    (hBad_d : ∀ Pd Sd, checkQ1List Pd Sd qCands173 = true →
      (Pd = 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d ∧
       Sd = 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d → False)) :
    False := by
  have hBad_c : ∀ Pc Sc, chkD Pc Sc = true →
      (Pc = 15 * 13 ^ a * 19 ^ b * 23 ^ c ∧
       Sc = 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c → False) := by
    intro Pc Sc hcd ⟨hP, hS⟩
    have hcd' : checkExpMod 31 RP_D (fun P1 S1 => checkQ1List P1 S1 qCands173) 5 Pc Sc (31 ^ 1) (sigmaPE 31 1) = true := by
      simpa [chkD, pow_one, sigmaPE_one] using hcd
    subst hP; subst hS
    exact checkExpMod_sound (p := 31) (rp := RP_D) (by norm_num) hBad_d hcd' d hd hsz_d hdef_d hnd_d ⟨rfl, rfl⟩
  have hBad_b : ∀ Pb Sb, chkC Pb Sb = true →
      (Pb = 15 * 13 ^ a * 19 ^ b ∧
       Sb = 24 * sigmaPE 13 a * sigmaPE 19 b → False) := by
    intro Pb Sb hcc ⟨hP, hS⟩
    have hcc' : checkExpMod 23 RP_C chkD 5 Pb Sb (23 ^ 1) (sigmaPE 23 1) = true := by
      simpa [chkC, pow_one, sigmaPE_one] using hcc
    subst hP; subst hS
    exact checkExpMod_sound (p := 23) (rp := RP_C) (by norm_num) hBad_c hcc' c hc hsz_c hdef_c hnd_c ⟨rfl, rfl⟩
  have hBad_a : ∀ Pa Sa, chkB Pa Sa = true →
      (Pa = 15 * 13 ^ a ∧ Sa = 24 * sigmaPE 13 a → False) := by
    intro Pa Sa hcb ⟨hP, hS⟩
    have hcb' : checkExpMod 19 RP_B chkC 6 Pa Sa (19 ^ 1) (sigmaPE 19 1) = true := by
      simpa [chkB, pow_one, sigmaPE_one] using hcb
    subst hP; subst hS
    exact checkExpMod_sound (p := 19) (rp := RP_B) (by norm_num) hBad_b hcb' b hb hsz_b hdef_b hnd_b ⟨rfl, rfl⟩
  by_cases ha1 : a = 1
  · subst ha1; exact hBad_a _ _ cert_a1 ⟨rfl, rfl⟩
  · by_cases ha2 : a = 2
    · subst ha2
      by_cases hb1 : b = 1
      · subst hb1; exact hBad_b _ _ cert_a2_b1 ⟨rfl, rfl⟩
      · by_cases hb2 : b = 2
        · subst hb2
          by_cases hc1 : c = 1
          · subst hc1; exact hBad_c _ _ cert_a2_b2_c1 ⟨rfl, rfl⟩
          · exact checkExpMod_sound (p := 23) (rp := RP_C) (by norm_num) hBad_c
              cert_a2_b2_c2p c (by omega) hsz_c hdef_c hnd_c ⟨rfl, rfl⟩
        · exact checkExpMod_sound (p := 19) (rp := RP_B) (by norm_num) hBad_b
            cert_a2_b3p b (by omega) hsz_b hdef_b hnd_b ⟨rfl, rfl⟩
    · by_cases ha3 : a = 3
      · subst ha3
        by_cases hb1 : b = 1
        · subst hb1; exact hBad_b _ _ cert_a3_b1 ⟨rfl, rfl⟩
        · by_cases hb2 : b = 2
          · subst hb2; exact hBad_b _ _ cert_a3_b2 ⟨rfl, rfl⟩
          · exact checkExpMod_sound (p := 19) (rp := RP_B) (by norm_num) hBad_b
              cert_a3_b3p b (by omega) hsz_b hdef_b hnd_b ⟨rfl, rfl⟩
      · exact checkExpMod_sound (p := 13) (rp := RP_A) (by norm_num) hBad_a
          cert_a4p a (by omega) hsz_a hdef_a hnd_a ⟨rfl, rfl⟩

private lemma close_box {a b c d q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1_lo : 173 ≤ q1) (hq12 : q1 + 2 ≤ q2) (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3) (hq4o : Odd q4)
    (hn_lt : 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < LIMIT)
    (hw : (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors,
      x.Deficient) : False := by
  have hdelta := delta_eq_30_of_box ha hb hc hd he1 he2 he3 he4
    hq1p hq2p hq3p hq4p hq1_lo hq12 hq23 hq34 hq1o hq2o hq3o hq4o hn_lt hw hdef
  have hq1_pos : 0 < q1 := by omega
  have hq2_pos : 0 < q2 := by omega
  have hq3_pos : 0 < q3 := by omega
  have hq4_pos : 0 < q4 := by omega
  have hnd13 : ¬ 13 ∣ 15 := ndvd_15_of_gt5 prime_13 (by omega)
  have hnd19 : ¬ 19 ∣ 15 * 13 ^ a :=
    ndvd_mul2 prime_19 (ndvd_15_of_gt5 prime_19 (by omega)) (ndvd_pow prime_19 prime_13 (by omega) a)
  have hnd23 : ¬ 23 ∣ 15 * 13 ^ a * 19 ^ b :=
    ndvd_mul2 prime_23
      (ndvd_mul2 prime_23 (ndvd_15_of_gt5 prime_23 (by omega)) (ndvd_pow prime_23 prime_13 (by omega) a))
      (ndvd_pow prime_23 prime_19 (by omega) b)
  have hndq1 : ¬ q1 ∣ 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d :=
    ndvd_prefix4_of_gt31 hq1p (by omega)
  have hndq2 : ¬ q2 ∣ 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 :=
    ndvd_mul2 hq2p (ndvd_prefix4_of_gt31 hq2p (by omega)) (ndvd_pow hq2p hq1p (by omega) e1)
  have hndq3 : ¬ q3 ∣ 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 :=
    ndvd_mul2 hq3p
      (ndvd_mul2 hq3p (ndvd_prefix4_of_gt31 hq3p (by omega)) (ndvd_pow hq3p hq1p (by omega) e1))
      (ndvd_pow hq3p hq2p (by omega) e2)
  have hndq4 : ¬ q4 ∣ 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    ndvd_mul2 hq4p
      (ndvd_mul2 hq4p
        (ndvd_mul2 hq4p (ndvd_prefix4_of_gt31 hq4p (by omega)) (ndvd_pow hq4p hq1p (by omega) e1))
        (ndvd_pow hq4p hq2p (by omega) e2))
      (ndvd_pow hq4p hq3p (by omega) e3)
  have hsig_a : ∑ x ∈ (15 * 13 ^ a).divisors, x = 24 * sigmaPE 13 a := by
    rw [sig_mul_pow prime_13 hnd13 a, sig_15]
  have hsig_b : ∑ x ∈ (15 * 13 ^ a * 19 ^ b).divisors, x = 24 * sigmaPE 13 a * sigmaPE 19 b := by
    rw [sig_mul_pow prime_19 hnd19 b, hsig_a]
  have hsig_c : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 23 ^ c).divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c := by
    rw [sig_mul_pow prime_23 hnd23 c, hsig_b]
  have hsig_d : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d).divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d := sig_prefix4
  have hsig_M1 : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1).divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d * sigmaPE q1 e1 := by
    rw [sig_mul_pow hq1p hndq1 e1, hsig_d]
  have hsig_M2 : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2).divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d * sigmaPE q1 e1 * sigmaPE q2 e2 := by
    rw [sig_mul_pow hq2p hndq2 e2, hsig_M1]
  have hsig_M3 : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3).divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 := by
    rw [sig_mul_pow hq3p hndq3 e3, hsig_M2]
  have hsig_n : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
    rw [sig_mul_pow hq4p hndq4 e4, hsig_M3]
  dsimp only at hdelta
  rw [hsig_n] at hdelta
  have ha_eq : 13 ^ a = 13 * 13 ^ (a - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
  have hb_eq : 19 ^ b = 19 * 19 ^ (b - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  have hc_eq : 23 ^ c = 23 * 23 ^ (c - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hc, pow_succ']
  have hd_eq : 31 ^ d = 31 * 31 ^ (d - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hnd13_sig : ¬ 13 ∣ 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
    intro hdiv
    have hpn : 13 ∣ 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
      ⟨15 * 13 ^ (a - 1) * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by rw [ha_eq]; ring⟩
    have : 13 ∣ 30 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpn 2)).mp (hdelta ▸ hdiv)
    omega
  have hnd19_sig : ¬ 19 ∣ 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
    intro hdiv
    have hpn : 19 ∣ 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
      ⟨15 * 13 ^ a * 19 ^ (b - 1) * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by rw [hb_eq]; ring⟩
    have : 19 ∣ 30 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpn 2)).mp (hdelta ▸ hdiv)
    omega
  have hnd23_sig : ¬ 23 ∣ 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
    intro hdiv
    have hpn : 23 ∣ 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
      ⟨15 * 13 ^ a * 19 ^ b * 23 ^ (c - 1) * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by rw [hc_eq]; ring⟩
    have : 23 ∣ 30 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpn 2)).mp (hdelta ▸ hdiv)
    omega
  have hnd31_sig : ¬ 31 ∣ 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by
    intro hdiv
    have hpn : 31 ∣ 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
      ⟨15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ (d - 1) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by rw [hd_eq]; ring⟩
    have : 31 ∣ 30 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpn 2)).mp (hdelta ▸ hdiv)
    omega
  have hbad_factor : ∀ x, x ∣ 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
      sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 → badSE x = false := by
    intro x hx
    exact badSE_false_of_ndvd
      (fun h => hnd13_sig (dvd_trans h hx))
      (fun h => hnd19_sig (dvd_trans h hx))
      (fun h => hnd23_sig (dvd_trans h hx))
      (fun h => hnd31_sig (dvd_trans h hx))
  have hnd_a : badSE (sigmaPE 13 a) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _) _)
  have hnd_b : badSE (sigmaPE 19 b) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _)
  have hnd_c : badSE (sigmaPE 23 c) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _)
  have hnd_d : badSE (sigmaPE 31 d) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
  have hnd_1 : badSE (sigmaPE q1 e1) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have hnd_2 : badSE (sigmaPE q2 e2) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hnd_3 : badSE (sigmaPE q3 e3) = false := hbad_factor _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h19g : 2 ≤ 19 ^ b := le_trans (by norm_num) (le_pow_of_pos 19 hb)
  have h23g : 2 ≤ 23 ^ c := le_trans (by norm_num) (le_pow_of_pos 23 hc)
  have h31g : 2 ≤ 31 ^ d := le_trans (by norm_num) (le_pow_of_pos 31 hd)
  have hq4g : 2 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
  have hdef_a : 24 * sigmaPE 13 a < 2 * (15 * 13 ^ a) := by
    rw [← hsig_a]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h19g (by positivity : 0 < 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by ring)
  have hdef_b : 24 * sigmaPE 13 a * sigmaPE 19 b < 2 * (15 * 13 ^ a * 19 ^ b) := by
    rw [← hsig_b]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h23g (by positivity : 0 < 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by ring)
  have hdef_c : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c < 2 * (15 * 13 ^ a * 19 ^ b * 23 ^ c) := by
    rw [← hsig_c]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge h31g (by positivity : 0 < q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by ring)
  have hdef_d : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d <
      2 * (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d) := by
    rw [← hsig_d]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_M1 : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d * sigmaPE q1 e1 <
      2 * (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1) := by
    rw [← hsig_M1]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q2 ^ e2 * q3 ^ e3)) (by ring)
  have hdef_M2 : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
        sigmaPE q1 e1 * sigmaPE q2 e2 <
      2 * (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2) := by
    rw [← hsig_M2]
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q3 ^ e3)) (by ring)
  have hdef_M2q3 : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
        sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) <
      2 * (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3) := by
    have hsig_M2q3 : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3).divisors, x =
        24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
          sigmaPE q1 e1 * sigmaPE q2 e2 * (q3 + 1) := by
      have := sig_mul_pow hq3p hndq3 1
      rw [hsig_M2, show q3 ^ 1 = q3 from pow_one q3, sigmaPE_one] at this; exact this
    rw [← hsig_M2q3]
    have hp3 : q3 ^ e3 = q3 * q3 ^ (e3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he3, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (one_lt_mul_of_ge hq4g (by positivity : 0 < q3 ^ (e3 - 1))) (by rw [hp3]; ring)
  have hdef_M3 : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 <
      2 * (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) := by
    rw [← hsig_M3]
    exact def_of_mul_factor hdef (by positivity) (by omega : 1 < q4 ^ e4) rfl
  have hdef_M3q4 : 2 ≤ e4 →
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
        sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) <
      2 * (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4) := by
    intro he4_ge2
    have hsig_M3q4 : ∑ x ∈ (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4).divisors, x =
        24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d *
          sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * (q4 + 1) := by
      have := sig_mul_pow hq4p hndq4 1
      rw [hsig_M3, show q4 ^ 1 = q4 from pow_one q4, sigmaPE_one] at this; exact this
    rw [← hsig_M3q4]
    have hp4 : q4 ^ e4 = q4 * q4 ^ (e4 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he4, pow_succ']
    exact def_of_mul_factor hdef (by positivity)
      (lt_of_lt_of_le (by omega) (le_pow_of_pos q4 (show 1 ≤ e4 - 1 by omega))) (by rw [hp4]; ring)
  have htail_ge : RP_D ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
    have h1 : 173 ≤ q1 ^ e1 := le_trans hq1_lo (le_pow_of_pos q1 he1)
    have h2 : 175 ≤ q2 ^ e2 := le_trans (by omega) (le_pow_of_pos q2 he2)
    have h3 : 177 ≤ q3 ^ e3 := le_trans (by omega) (le_pow_of_pos q3 he3)
    have h4 : 179 ≤ q4 ^ e4 := le_trans (by omega) (le_pow_of_pos q4 he4)
    have hp1 := Nat.mul_le_mul h1 h2
    have hp2 := Nat.mul_le_mul hp1 h3
    have hp3 := Nat.mul_le_mul hp2 h4
    dsimp only [RP_D]; omega
  have hsz_d : 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * RP_D < LIMIT := by
    have hmul := Nat.mul_le_mul_left (15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d) htail_ge
    have hassoc : 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
        15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
    exact lt_of_le_of_lt (hassoc ▸ hmul) hn_lt
  have hsz_c : 15 * 13 ^ a * 19 ^ b * 23 ^ c * RP_C < LIMIT := mul_rp_lt hd hsz_d
  have hsz_b : 15 * 13 ^ a * 19 ^ b * RP_B < LIMIT := mul_rp_lt hc hsz_c
  have hsz_a : 15 * 13 ^ a * RP_A < LIMIT := mul_rp_lt hb hsz_b
  rcases qCands173_props with ⟨hmem, hsort, hbnd⟩
  have hin1 : q1 ∈ qCands173 ∨ 961 ≤ q1 := by
    by_cases hlt : q1 < 961
    · exact Or.inl (hmem q1 hq1_lo hlt hq1p)
    · exact Or.inr (by omega)
  have hin2 : q2 ∈ qCands173 ∨ 961 ≤ q2 := by
    by_cases hlt : q2 < 961
    · exact Or.inl (hmem q2 (by omega) hlt hq2p)
    · exact Or.inr (by omega)
  have hin3 : q3 ∈ qCands173 ∨ 961 ≤ q3 := by
    by_cases hlt : q3 < 961
    · exact Or.inl (hmem q3 (by omega) hlt hq3p)
    · exact Or.inr (by omega)
  have hBad_d : ∀ Pd Sd, checkQ1List Pd Sd qCands173 = true →
      (Pd = 15 * 13 ^ a * 19 ^ b * 23 ^ c * 31 ^ d ∧
       Sd = 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 23 c * sigmaPE 31 d → False) := by
    intro Pd Sd hq ⟨hP, hS⟩
    subst hP; subst hS
    exact checkQ1List_sound (sigma4_gt30 ha) hsort hbnd hq
      q1 e1 q2 e2 q3 e3 q4 e4 hq1_lo hq12 hq23 hq34 hin1 hin2 hin3 hq4p hq4o
      he1 he2 he3 he4 hn_lt hdef_M1 hdef_M2 hdef_M2q3 hdef_M3 hdef_M3q4 hnd_1 hnd_2 hnd_3 hdelta
  exact dispatch_certs ha hb hc hd hsz_a hsz_b hsz_c hsz_d
    hdef_a hdef_b hdef_c hdef_d hnd_a hnd_b hnd_c hnd_d hBad_d

private lemma h4_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro xs ys ⟨hxs, hys, hylen⟩ _
  dsimp only
  intro hn_lt hw hdef
  rcases xs with _ | ⟨x3, _ | ⟨x5, _ | ⟨x13, _ | ⟨x19, _ | ⟨x23, _ | ⟨x31, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hxs; done)
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  rcases hxs with ⟨⟨_, h3eq, _, h3fix⟩, ⟨_, h5eq, _, h5fix⟩, ⟨_, h13eq, ha, _⟩,
    ⟨_, h19eq, hb, _⟩, ⟨_, h23eq, hc, _⟩, ⟨_, h31eq, hd, _⟩⟩
  rcases ys with _ | ⟨y1, ys1⟩; · simp at hylen
  rcases ys1 with _ | ⟨y2, ys2⟩; · simp at hylen
  rcases ys2 with _ | ⟨y3, ys3⟩; · simp at hylen
  rcases ys3 with _ | ⟨y4, ys4⟩; · simp at hylen
  rcases ys4 with _ | ⟨_, _⟩; swap; · simp at hylen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1p, hq1o, he1, hq12, _, hq2p, hq2o, he2,
    hq23, _, hq3p, hq3o, he3, hq34, _, hq4p, hq4o, he4, _⟩
  have hq1_173 : 173 ≤ y1.1 := by
    have h169 : y1.1 ≠ 169 := by intro h; rw [h] at hq1p; exact absurd hq1p (by norm_num)
    have h171 : y1.1 ≠ 171 := by intro h; rw [h] at hq1p; exact absurd hq1p (by norm_num)
    rcases hq1o with ⟨k, hk⟩
    omega
  have h3e : x3.2 = 1 := (h3fix trivial).symm
  have h5e : x5.2 = 1 := (h5fix trivial).symm
  have hn_eq :
      (([x3, x5, x13, x19, x23, x31] ++ [y1, y2, y3, y4]).map fun (p, e) => p ^ e).prod =
        15 * 13 ^ x13.2 * 19 ^ x19.2 * 23 ^ x23.2 * 31 ^ x31.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← h3eq, ← h5eq, ← h13eq, ← h19eq,
      ← h23eq, ← h31eq, h3e, h5e]
    ring
  rw [hn_eq] at hn_lt hw hdef
  exact close_box ha hb hc hd he1 he2 he3 he4 hq1p hq2p hq3p hq4p hq1_173 hq12 hq23 hq34
    hq1o hq2o hq3o hq4o hn_lt hw hdef

end Erdos470Cutoff169H4

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 :=
  Erdos470Cutoff169H4.h4_proof
