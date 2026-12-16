import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

/-!
# Cutoff-75 Closure for `[(3,1,true),(5,2,true),(7,1,true),(61,1,false),(67,1,false),(73,1,false)]` + 3 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2`:
`closes [(3, 1, true), (5, 2, true), (7, 1, true), (61, 1, false), (67, 1, false), (73, 1, false)] 75 3 (10 ^ 21)`.

## Proof structure
1. **Part A (`83 ≤ p1 ≤ 259`, `Δ = σ(n) - 2n ∈ {2, 14}`, `(a, b, c) ∈ {(1,1,1),(1,1,4),(1,4,1),(3,1,1)}`, 100% symbolic):**
   - Proper-divisor deficiency of `525 * 61 * 67 * 73 * p1 = 156634275 * p1` (`σ(156634275) = 309488128`)
     forces `82 ≤ p1`, and oddness gives `83 ≤ p1`, `85 ≤ p2`, `87 ≤ p3`;
     multiplicative abundancy and oddness give `p1 ≤ 259`.
   - The 11 proper divisors of `525 = 3 * 5^2 * 7` cover `[0, 449] \ {2, 14, 17}` (`base525_goodCov`),
     and 12 greedy divisor insertions yield `GoodCov (32025).divisors 29461` (`32025 = 525 * 61`).
   - Lifting uniformly across `61^(a - 1)` (via `goodCov_mul_div_prime_pow` using `[18, 78]` in `525`),
     `67^b`, `73^c`, `p1^a1`, `p2^a2` (`p2 ≤ 280000`), and `p3^a3` (`p3 ≤ 910000000`) yields
     `GoodCov n.divisors U` with `32025 * U = 29461 * n`.
   - Deficiency of `n / p3^a3` with `87 ≤ p3` gives `43 * Δ < n`, hence `Δ ≤ U` and `Δ < n`, so
     `n.Weird` forces `isGap Δ = true`, i.e., `Δ ∈ {2, 14, 17}`.
   - `4 ∣ 992 = σ(525) ∣ σ(n)` and `Odd n` force `Δ % 4 = 2`, eliminating `17` and leaving `Δ ∈ {2, 14}`.
   - Hence `3, 5 ∤ σ(n)`. Size `< 10^21` caps `a, b, c ≤ 4` and excludes two raised exponents simultaneously,
     while `3 ∣ σ(61^2), 5 ∣ σ(61^4), 3 ∣ σ(67^2), 5 ∣ σ(67^3), 3 ∣ σ(73^2), 5 ∣ σ(73^3)` restrict
     `(a, b, c) ∈ {(1,1,1), (1,1,4), (1,4,1), (3,1,1)}`.
2. **Part B (`(a, b, c) ∈ {(1,1,1), (1,1,4), (1,4,1), (3,1,1)}` → `False`):**
   - For each deficient prefix `A1 = M * p1^a1` with `D1 = 2*A1 - S1 > 0`, deficiency forces
     `S1 / D1 + 1 ≤ p2` and abundance forces `p2 ≤ 2 * S1 / D1 + 1`.
   - Two-level blocked odd iteration `checkP2Blocks` (`12 × 64` odd steps, filtered by `notDiv23`)
     paired with `checkA3Loop` (`D2 ∣ (S2 - Δ)` for `a3 = 1`, `p3 = S2 / D2 + 1` for `a3 ≥ 2`,
     `Δ ∈ {2, 14}`) closes all four tuples across 4 compact pure `decide +kernel` shards (`5,333` odd `p2` steps).

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining reduction `parent 7716ba747241d676e2a79a7ed7e891366a032e02` (revision `0e291a49eb914a1ddc5607a1f17182d431a767b6`).
- Adapts the `525` `GoodCov` divisor-sum coverage from `@bdolan02`'s accepted Neon 4 cutoff-153 `H3`
  closure and the lifting / `checkP2Blocks` / `checkA3Loop` framework from `@bdolan02`'s
  accepted cutoff-75 `H2` (`43, 67, 73`), cutoff-75 `H1` (`43, 61, 73`), and cutoff-99 `H2` closures.
- Proof formalization of `H2`: `@bdolan02`.
-/

namespace Erdos470Cutoff75H2_61_67_73

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE`, multiplicative divisor sum, and pseudoperfect helpers -/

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

private lemma add_one_mul_pow_le_sigmaPE {p e : ℕ} (he : 1 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp [sigmaPE, add_comm]
    | succ m =>
      have h1 : sigmaPE p (m + 2) = sigmaPE p m + p ^ (m + 1) + p ^ (m + 2) := by
        simp only [sigmaPE]
      have h2 : (p + 1) * p ^ (m + 1) = p ^ (m + 1) + p ^ (m + 2) := by
        rw [pow_succ']; ring
      have h3 : 0 < sigmaPE p m := sigmaPE_pos p m
      change (p + 1) * p ^ (m + 1) ≤ sigmaPE p (m + 2)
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

private lemma coprime_of_prime_gt {p m : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    Nat.Coprime m p :=
  (hp.coprime_iff_not_dvd.mpr hnd).symm

/- ### Part 2: `GoodCov` over `[0, U] \ {2, 14, 17}` from `525` and `22575 = 525 * 43`, plus lifting -/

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

private def seed11List : List ℕ := [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 175]
private def extra12List : List ℕ := [61, 183, 305, 427, 525, 915, 1281, 1525, 2135, 4575, 6405, 10675]

private lemma seed11_goodCov : GoodCov seed11List.toFinset 449 := by
  have hchk : (List.range 450).all (fun s => isGap s || canMake seed11List s) = true := by
    decide +kernel
  have hnd : seed11List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 450 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

private lemma base525_goodCov : GoodCov (525 : ℕ).divisors 449 := by
  have hsub : seed11List.toFinset ⊆ (525 : ℕ).divisors := by
    have hall : seed11List.all (fun d => decide (525 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hs hgap
  rcases seed11_goodCov s hs hgap with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma goodCov_insert {D : Finset ℕ} {U d : ℕ}
    (hcov : GoodCov D U) (hd_not : d ∉ D) (hd_le : d ≤ U - 17) :
    GoodCov (insert d D) (U + d) := by
  intro s hs hgap
  by_cases hsU : s ≤ U
  · rcases hcov s hsU hgap with ⟨S, hSsub, hSsum⟩
    exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
  · rcases hcov (s - d) (by omega) (isGap_false_of_ge18 (by omega)) with ⟨S, hSsub, hSsum⟩
    have hd_notS : d ∉ S := fun hm => hd_not (hSsub hm)
    refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
    rw [Finset.sum_insert hd_notS, hSsum]; omega

private def checkInsertChain : ℕ → List ℕ → Bool
  | _, [] => true
  | u, d :: ds => decide (d ≤ u - 17) && checkInsertChain (u + d) ds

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
    have hd_notD : d ∉ D := hdisj d (List.mem_cons_self ..)
    have hcov1 : GoodCov (insert d D) (U + d) := goodCov_insert hcov hd_notD hd_le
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

private lemma base32025_goodCov : GoodCov (32025 : ℕ).divisors 29461 := by
  have hchk : checkInsertChain 449 extra12List = true := by decide
  have hnd : extra12List.Nodup := by decide
  have hdisj : ∀ d ∈ extra12List, d ∉ seed11List.toFinset := by decide
  have hsum : 449 + extra12List.sum = 29461 := by decide
  have hcov := goodCov_chain seed11_goodCov hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed11List.toFinset ∪ extra12List.toFinset ⊆ (32025 : ℕ).divisors := by
    have hall : (seed11List ++ extra12List).all (fun d => decide (32025 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed11List ++ extra12List := by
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

private lemma goodCov_mul_div_prime_pow {m m_cop U p : ℕ}
    (hm : 0 < m) (hp : p.Prime)
    (hsub : m_cop ∣ m) (hnd : ¬ p ∣ m_cop)
    (hcov : GoodCov m.divisors U)
    (hwin : ∀ t, 18 ≤ t → t < 18 + p → HasSum m_cop.divisors t)
    (hstep : 19 * p + 17 ≤ U)
    (k : ℕ) :
    GoodCov (m * p ^ k).divisors (U * p ^ k) := by
  have hppos : 0 < p := hp.pos
  induction k with
  | zero => simpa using hcov
  | succ k ih =>
    have hpk_pos : 0 < p ^ k := Nat.pow_pos hppos
    have hUk_ge : U ≤ U * p ^ k := Nat.le_mul_of_pos_right U hpk_pos
    have hmp_pos : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (Nat.pow_pos hppos)
    have hcop_sub : m_cop.divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      have hxd := Nat.dvd_of_mem_divisors hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_trans hxd hsub) _, hmp_pos.ne'⟩
    have hprev_sub : (m * p ^ k).divisors ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      have hxd := Nat.dvd_of_mem_divisors hx
      refine Nat.mem_divisors.mpr ⟨?_, hmp_pos.ne'⟩
      rw [show m * p ^ (k + 1) = (m * p ^ k) * p by rw [pow_succ]; ring]
      exact dvd_mul_of_dvd_left hxd p
    have himg_sub : (m * p ^ k).divisors.image (p * ·) ⊆ (m * p ^ (k + 1)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hdvd := Nat.dvd_of_mem_divisors hd
      refine Nat.mem_divisors.mpr ⟨?_, hmp_pos.ne'⟩
      rw [show m * p ^ (k + 1) = p * (m * p ^ k) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left p hdvd
    have hdisj : Disjoint m_cop.divisors ((m * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      exact hnd (dvd_trans (dvd_mul_right p d) (Nat.dvd_of_mem_divisors hx1))
    intro s hs hgap
    by_cases hsU : s ≤ U * p ^ k
    · rcases ih s hsU hgap with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hprev_sub, hSsum⟩
    · set r := (s - 18) % p
      set q := (s - 18) / p
      set t := 18 + r
      have hr_lt : r < p := Nat.mod_lt _ hppos
      have hdm : p * q + r = s - 18 := Nat.div_add_mod (s - 18) p
      have hs_eq : t + p * q = s := by omega
      have hq_lo : 18 ≤ q := by
        have h1 : p * 18 ≤ p * q := by omega
        exact Nat.le_of_mul_le_mul_left h1 hppos
      have hq_hi : q ≤ U * p ^ k := by
        have h1 : p * q ≤ p * (U * p ^ k) := by
          have : p * (U * p ^ k) = U * p ^ (k + 1) := by rw [pow_succ]; ring
          omega
        exact Nat.le_of_mul_le_mul_left h1 hppos
      have h1 : HasSum m_cop.divisors t := hwin t (by omega) (by omega)
      have h2 : HasSum ((m * p ^ k).divisors.image (p * ·)) (p * q) :=
        hasSum_image_mul hppos (ih q hq_hi (isGap_false_of_ge18 hq_lo))
      rcases hasSum_disjoint_union hdisj h1 h2 with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hcop_sub himg_sub), by omega⟩

private lemma goodCov_mul_prime_pow {m U p : ℕ}
    (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (hcov : GoodCov m.divisors U)
    (hstep : 19 * p + 17 ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) :=
  goodCov_mul_div_prime_pow hm hp dvd_rfl hnd hcov
    (fun t ht1 ht2 => hcov t (by omega) (isGap_false_of_ge18 ht1)) hstep e

/- ### Part 3: Part A — Symbolic reduction to `83 ≤ p1 ≤ 259`, `Δ ∈ {2, 14}`, and 4 `(a, b, c)` triples -/

private lemma p1_ge_83
    {a b c a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (_ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hodd1 : Odd p1) (hp1_75 : 75 ≤ p1)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    83 ≤ p1 := by
  set d : ℕ := 156634275 * p1
  have h1566_eq : (156634275 : ℕ) = 3 ^ 1 * 5 ^ 2 * 7 ^ 1 * 61 ^ 1 * 67 ^ 1 * 73 ^ 1 := by norm_num
  have hd_dvd : d ∣ n := by
    have had : 61 ^ 1 ∣ 61 ^ a := Nat.pow_dvd_pow 61 ha
    have hbd : 67 ^ 1 ∣ 67 ^ b := Nat.pow_dvd_pow 67 hb
    have hcd : 73 ^ 1 ∣ 73 ^ c := Nat.pow_dvd_pow 73 hc
    have hp1d : p1 ^ 1 ∣ p1 ^ a1 := Nat.pow_dvd_pow p1 ha1
    rcases had with ⟨qa, hqa⟩
    rcases hbd with ⟨qb, hqb⟩
    rcases hcd with ⟨qc, hqc⟩
    rcases hp1d with ⟨qp1, hqp1⟩
    refine ⟨qa * qb * qc * qp1 * p2 ^ a2 * p3 ^ a3, ?_⟩
    rw [hn_eq, hqa, hqb, hqc, hqp1]
    dsimp only [d]; ring
  have hd_lt : d < n := by
    have hale : 61 ≤ 61 ^ a := base_le_pow (by norm_num) ha
    have hble : 67 ≤ 67 ^ b := base_le_pow (by norm_num) hb
    have hcle : 73 ≤ 73 ^ c := base_le_pow (by norm_num) hc
    have hp1le : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
    have hp2le : 77 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
    have hp3le : 1 ≤ p3 ^ a3 := Nat.one_le_pow a3 p3 (by omega)
    have hmul : 525 * 61 * 67 * 73 * p1 * 77 * 1 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 525 hale) hble) hcle) hp1le) hp2le) hp3le
    have hrew : 525 * 61 * 67 * 73 * p1 * 77 * 1 = d * 77 := by dsimp only [d]; ring
    have hd_pos : 0 < d := by dsimp only [d]; omega
    omega
  have hd_prop : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩
  have hcop : Nat.Coprime 156634275 p1 := by
    refine (hp1.coprime_iff_not_dvd.mpr ?_).symm
    intro hdv
    rw [h1566_eq] at hdv
    rcases hp1.dvd_mul.mp hdv with h1 | h73
    · rcases hp1.dvd_mul.mp h1 with h2 | h67
      · rcases hp1.dvd_mul.mp h2 with h3 | h61
        · rcases hp1.dvd_mul.mp h3 with h4 | h7
          · rcases hp1.dvd_mul.mp h4 with h3' | h5
            · have := hp1.dvd_of_dvd_pow h3'; have := Nat.le_of_dvd (by norm_num) this; omega
            · have := hp1.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := hp1.dvd_of_dvd_pow h7; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hp1.dvd_of_dvd_pow h61; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hp1.dvd_of_dvd_pow h67; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp1.dvd_of_dvd_pow h73; have := Nat.le_of_dvd (by norm_num) this; omega
  have hsig_1566 : ∑ x ∈ (156634275 : ℕ).divisors, x = 309488128 := by
    rw [h1566_eq,
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 1 * 5 ^ 2 * 7 ^ 1 * 61 ^ 1 * 67 ^ 1) (73 ^ 1)),
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 1 * 5 ^ 2 * 7 ^ 1 * 61 ^ 1) (67 ^ 1)),
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 1 * 5 ^ 2 * 7 ^ 1) (61 ^ 1)),
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 1 * 5 ^ 2) (7 ^ 1)),
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 1) (5 ^ 2)),
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 1,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 1,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 1,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 1,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 1]
    decide
  have hsig_p1 : ∑ x ∈ p1.divisors, x = p1 + 1 := by
    simpa [pow_one, sigmaPE_one] using sum_divisors_prime_pow_eq_sigmaPE hp1 1
  have hsig_d : ∑ x ∈ d.divisors, x = 309488128 * (p1 + 1) := by
    dsimp only [d]
    rw [sum_divisors_mul_coprime hcop, hsig_1566, hsig_p1]
  have h1 : ∑ x ∈ d.properDivisors, x < d := hdef d hd_prop
  have h2 : ∑ x ∈ d.properDivisors, x + d = ∑ x ∈ d.divisors, x :=
    (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)).symm
  rw [hsig_d] at h2
  dsimp only [d] at h1 h2
  rcases hodd1 with ⟨k, hk⟩
  omega

private lemma p1_le_259
    {a b c a1 a2 a3 p1 p2 p3 n : ℕ}
    (hodd1 : Odd p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 61 a * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hab : 2 * n < ∑ d ∈ n.divisors, d) :
    p1 ≤ 259 := by
  by_contra hgt
  have hp1_ge : 261 ≤ p1 := by rcases hodd1 with ⟨k, hk⟩; omega
  have hr61 := sigmaPE_ratio_lt_of_ge (p := 61) (c := 61) (by omega) (le_refl 61) a
  have hr67 := sigmaPE_ratio_lt_of_ge (p := 67) (c := 67) (by omega) (le_refl 67) b
  have hr73 := sigmaPE_ratio_lt_of_ge (p := 73) (c := 73) (by omega) (le_refl 73) c
  have hrp1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := 261) (by omega) hp1_ge a1
  have hrp2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := 263) (by omega) (by omega) a2
  have hrp3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 265) (by omega) (by omega) a3
  have hm1 := Nat.mul_lt_mul'' hr61 hr67
  have hm2 := Nat.mul_lt_mul'' hm1 hr73
  have hm3 := Nat.mul_lt_mul'' hm2 hrp1
  have hm4 := Nat.mul_lt_mul'' hm3 hrp2
  have hm5 := Nat.mul_lt_mul'' hm4 hrp3
  have hconst : 992 * (61 * 67 * 73 * 261 * 263 * 265) ≤
      2 * 525 * (60 * 66 * 72 * 260 * 262 * 264) := by norm_num
  set Q := 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hscale : (∑ d ∈ n.divisors, d) * (60 * 66 * 72 * 260 * 262 * 264) <
      2 * n * (60 * 66 * 72 * 260 * 262 * 264) := by
    have hlhs : (∑ d ∈ n.divisors, d) * (60 * 66 * 72 * 260 * 262 * 264) =
        992 * (sigmaPE 61 a * 60 * (sigmaPE 67 b * 66) * (sigmaPE 73 c * 72) *
          (sigmaPE p1 a1 * 260) * (sigmaPE p2 a2 * 262) * (sigmaPE p3 a3 * 264)) := by
      rw [hsig_eq]; ring
    have hrhs_prod : 61 * 61 ^ a * (67 * 67 ^ b) * (73 * 73 ^ c) * (261 * p1 ^ a1) *
        (263 * p2 ^ a2) * (265 * p3 ^ a3) =
        (61 * 67 * 73 * 261 * 263 * 265) * Q := by
      dsimp only [Q]; ring
    have hlt1 : 992 * (sigmaPE 61 a * 60 * (sigmaPE 67 b * 66) * (sigmaPE 73 c * 72) *
        (sigmaPE p1 a1 * 260) * (sigmaPE p2 a2 * 262) * (sigmaPE p3 a3 * 264)) <
        992 * ((61 * 67 * 73 * 261 * 263 * 265) * Q) := by
      rw [← hrhs_prod]
      exact Nat.mul_lt_mul_of_pos_left hm5 (by omega)
    have hle2 : 992 * ((61 * 67 * 73 * 261 * 263 * 265) * Q) ≤
        2 * n * (60 * 66 * 72 * 260 * 262 * 264) := by
      have hne : 2 * n * (60 * 66 * 72 * 260 * 262 * 264) =
          (2 * 525 * (60 * 66 * 72 * 260 * 262 * 264)) * Q := by
        rw [hn_eq]; dsimp only [Q]; ring
      rw [hne, ← mul_assoc]
      exact Nat.mul_le_mul_right Q hconst
    rw [hlhs]
    exact lt_of_lt_of_le hlt1 hle2
  have hcontr := Nat.mul_lt_mul_of_pos_right hab (show 0 < 60 * 66 * 72 * 260 * 262 * 264 by norm_num)
  omega

private lemma not_dvd_prefix_525 {p a b c : ℕ} (hp : p.Prime) (hlo : 75 ≤ p) :
    ¬ p ∣ 525 * 61 ^ a * 67 ^ b * 73 ^ c := by
  intro hd
  rcases hp.dvd_mul.mp hd with h1 | h73
  · rcases hp.dvd_mul.mp h1 with h2 | h67
    · rcases hp.dvd_mul.mp h2 with h525 | h61
      · have h525' : p ∣ 3 * 5 ^ 2 * 7 := by simpa [show (525 : ℕ) = 3 * 5 ^ 2 * 7 by norm_num] using h525
        rcases hp.dvd_mul.mp h525' with h35 | h7
        · rcases hp.dvd_mul.mp h35 with h3 | h5
          · have := Nat.le_of_dvd (by norm_num) h3; omega
          · have := hp.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := Nat.le_of_dvd (by norm_num) h7; omega
      · have := hp.dvd_of_dvd_pow h61; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp.dvd_of_dvd_pow h67; have := Nat.le_of_dvd (by norm_num) this; omega
  · have := hp.dvd_of_dvd_pow h73; have := Nat.le_of_dvd (by norm_num) this; omega

private lemma partA_goodCov
    {a b c a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_lo : 83 ≤ p1) (hp1_hi : p1 ≤ 259)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) :
    ∃ U, GoodCov n.divisors U ∧ 32025 * U = 29461 * n := by
  set ka := a - 1
  have hka_eq : 525 * 61 ^ a = 32025 * 61 ^ ka := by
    have : a = 1 + ka := by omega
    rw [this, pow_add, pow_one]; ring
  have h61p : Nat.Prime 61 := by norm_num
  have h67p : Nat.Prime 67 := by norm_num
  have h73p : Nat.Prime 73 := by norm_num
  have hpowa : 1 ≤ 61 ^ ka := Nat.one_le_pow ka 61 (by norm_num)
  have hpowb : 67 ≤ 67 ^ b := base_le_pow (by omega) hb
  have hpowc : 73 ≤ 73 ^ c := base_le_pow (by omega) hc
  have hpow1 : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
  have hpow2 : p2 ≤ p2 ^ a2 := base_le_pow (by omega) ha2
  have hpow3 : p3 ≤ p3 ^ a3 := base_le_pow (by omega) ha3
  have hn_eq' : n = 32025 * 61 ^ ka * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_eq, hka_eq]
  have hp2_hi : p2 ≤ 280000 := by
    by_contra hgt
    have h1 : 280001 ≤ p2 := by omega
    have h2 : 280001 ≤ p3 := by omega
    have hmul : 32025 * 1 * 67 * 73 * 83 * 280001 * 280001 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpowa) hpowb) hpowc) (le_trans hp1_lo hpow1))
        (le_trans h1 hpow2)) (le_trans h2 hpow3)
    have hbig : LIMIT ≤ 32025 * 1 * 67 * 73 * 83 * 280001 * 280001 := by norm_num [LIMIT]
    omega
  have hp3_hi : p3 ≤ 910000000 := by
    by_contra hgt
    have h1 : 910000001 ≤ p3 := by omega
    have hmul : 32025 * 1 * 67 * 73 * 83 * 85 * 910000001 ≤ n := by
      rw [hn_eq']
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpowa) hpowb) hpowc) (le_trans hp1_lo hpow1))
        (le_trans (by omega) hpow2)) (le_trans h1 hpow3)
    have hbig : LIMIT ≤ 32025 * 1 * 67 * 73 * 83 * 85 * 910000001 := by norm_num [LIMIT]
    omega
  have hc1 := goodCov_mul_div_prime_pow (by norm_num) h61p (by norm_num : 525 ∣ 32025)
    (by norm_num : ¬ 61 ∣ 525) base32025_goodCov
    (fun t ht1 ht2 => base525_goodCov t (by omega) (isGap_false_of_ge18 ht1))
    (by norm_num) ka
  have hU1_ge : 29461 ≤ 29461 * 61 ^ ka := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
  have hm1_pos : 0 < 32025 * 61 ^ ka := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  have hnd67 : ¬ 67 ∣ 32025 * 61 ^ ka := by
    intro hd
    rcases h67p.dvd_mul.mp hd with h1 | h2
    · have : 32025 % 67 ≠ 0 := by norm_num
      exact this (Nat.mod_eq_zero_of_dvd h1)
    · have := h67p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc2 := goodCov_mul_prime_pow hm1_pos h67p hnd67 hc1 (by omega) b
  have hU2_ge : 29461 * 67 ≤ 29461 * 61 ^ ka * 67 ^ b := Nat.mul_le_mul hU1_ge hpowb
  have hm2_pos : 0 < 32025 * 61 ^ ka * 67 ^ b := Nat.mul_pos hm1_pos (Nat.pow_pos (by norm_num))
  have hnd73 : ¬ 73 ∣ 32025 * 61 ^ ka * 67 ^ b := by
    intro hd
    rcases h73p.dvd_mul.mp hd with h1 | h2
    · rcases h73p.dvd_mul.mp h1 with h22 | h61
      · have : 32025 % 73 ≠ 0 := by norm_num
        exact this (Nat.mod_eq_zero_of_dvd h22)
      · have := h73p.dvd_of_dvd_pow h61; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h73p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc3 := goodCov_mul_prime_pow hm2_pos h73p hnd73 hc2 (by omega) c
  have hU3_ge : 29461 * 67 * 73 ≤ 29461 * 61 ^ ka * 67 ^ b * 73 ^ c := Nat.mul_le_mul hU2_ge hpowc
  have hm3_pos : 0 < 32025 * 61 ^ ka * 67 ^ b * 73 ^ c := Nat.mul_pos hm2_pos (Nat.pow_pos (by norm_num))
  have hnd_p1 : ¬ p1 ∣ 32025 * 61 ^ ka * 67 ^ b * 73 ^ c := by
    rw [← hka_eq]; exact not_dvd_prefix_525 hp1 (by omega)
  have hc4 := goodCov_mul_prime_pow hm3_pos hp1 hnd_p1 hc3 (by omega) a1
  have hU4_ge : 29461 * 67 * 73 * 83 ≤ 29461 * 61 ^ ka * 67 ^ b * 73 ^ c * p1 ^ a1 :=
    Nat.mul_le_mul hU3_ge (le_trans hp1_lo hpow1)
  have hm4_pos : 0 < 32025 * 61 ^ ka * 67 ^ b * 73 ^ c * p1 ^ a1 :=
    Nat.mul_pos hm3_pos (Nat.pow_pos hp1.pos)
  have hnd_p2 : ¬ p2 ∣ 32025 * 61 ^ ka * 67 ^ b * 73 ^ c * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | h2
    · rw [← hka_eq] at h1; exact not_dvd_prefix_525 hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hc5 := goodCov_mul_prime_pow hm4_pos hp2 hnd_p2 hc4 (by omega) a2
  have hU5_ge : 29461 * 67 * 73 * 83 * 85 ≤
      29461 * 61 ^ ka * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_le_mul hU4_ge (le_trans (by omega) hpow2)
  have hm5_pos : 0 < 32025 * 61 ^ ka * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_pos hm4_pos (Nat.pow_pos hp2.pos)
  have hnd_p3 : ¬ p3 ∣ 32025 * 61 ^ ka * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · rw [← hka_eq] at h1'; exact not_dvd_prefix_525 hp3 (by omega) h1'
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hc6 := goodCov_mul_prime_pow hm5_pos hp3 hnd_p3 hc5 (by omega) a3
  refine ⟨29461 * 61 ^ ka * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, ?_, ?_⟩
  · simpa [hn_eq'] using hc6
  · rw [hn_eq']; ring

private lemma delta_le_U_of_bounds {s n U : ℕ}
    (hab : 2 * n < s) (hmul : s * 86 < 2 * 87 * n) (hUeq : 32025 * U = 29461 * n) :
    s - 2 * n ≤ U ∧ s - 2 * n < n := by
  have h1 : 43 * (s - 2 * n) < n := by omega
  have h2 : 32025 * (s - 2 * n) ≤ 29461 * n := by omega
  omega

private lemma mod4_of_sub_two_mul {s n : ℕ} (hab : 2 * n < s) (h4 : 4 ∣ s) (hodd : Odd n) :
    (s - 2 * n) % 4 = 2 := by
  rcases h4 with ⟨q, hq⟩
  rcases hodd with ⟨m, hm⟩
  omega

private lemma gap_mod4_eq_two {Δ : ℕ} (hgap : isGap Δ = true) (hmod4 : Δ % 4 = 2) :
    Δ = 2 ∨ Δ = 14 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with (h | h) | h <;> omega

private lemma partA_delta_2_14
    {a b c a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 83 ≤ p1) (hp1_hi : p1 ≤ 259) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 61 a * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hn_pos : 0 < n) (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (hnp : ¬ n.Pseudoperfect)
    (hdefA : 992 * sigmaPE 61 a * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2)) :
    (∑ d ∈ n.divisors, d) - 2 * n = 2 ∨ (∑ d ∈ n.divisors, d) - 2 * n = 14 := by
  rcases partA_goodCov ha hb hc ha1 ha2 ha3 hp1 hp2 hp3 hp1_lo hp1_hi hp12 hp23 hn_eq hn_lt with
    ⟨U, hUcov, hUeq⟩
  have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 87) (by omega) (by omega) a3
  have hmul : (∑ d ∈ n.divisors, d) * 86 < 2 * 87 * n := by
    have hlhs : (∑ d ∈ n.divisors, d) * 86 =
        (992 * sigmaPE 61 a * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2) *
        (sigmaPE p3 a3 * 86) := by
      rw [hsig_eq]; ring
    have hrhs : 2 * 87 * n =
        (2 * (525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2)) * (87 * p3 ^ a3) := by
      rw [hn_eq]; ring
    rw [hlhs, hrhs]
    exact Nat.mul_lt_mul'' hdefA hr3
  obtain ⟨hDelta_le_U, hDelta_lt_n⟩ := delta_le_U_of_bounds hab hmul hUeq
  have hgap : isGap ((∑ d ∈ n.divisors, d) - 2 * n) = true := by
    by_contra hfalse
    have hgf : isGap ((∑ d ∈ n.divisors, d) - 2 * n) = false := by
      cases h : isGap ((∑ d ∈ n.divisors, d) - 2 * n) <;> simp_all
    rcases hUcov ((∑ d ∈ n.divisors, d) - 2 * n) hDelta_le_U hgf with ⟨S, hSsub, hSsum⟩
    have hSprop : S ⊆ n.properDivisors :=
      subset_properDivisors_of_sum_lt hSsub (hSsum.symm ▸ hDelta_lt_n)
    exact hnp (pseudoperfect_of_sub_eq hn_pos hab hSprop hSsum)
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]
    exact ⟨248 * sigmaPE 61 a * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hn_odd : Odd n := by
    rw [hn_eq]
    have ho525 : Odd 525 := ⟨262, by norm_num⟩
    have ho61 : Odd 61 := ⟨30, by norm_num⟩
    have ho67 : Odd 67 := ⟨33, by norm_num⟩
    have ho73 : Odd 73 := ⟨36, by norm_num⟩
    exact ((((((ho525.mul (Odd.pow ho61)).mul
      (Odd.pow ho67)).mul (Odd.pow ho73)).mul
      (Odd.pow hodd1)).mul (Odd.pow hodd2)).mul (Odd.pow hodd3))
  exact gap_mod4_eq_two hgap (mod4_of_sub_two_mul hab h4_sig hn_odd)

private lemma partA_abc
    {a b c a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1_lo : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 61 a * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hnd3 : ¬ 3 ∣ ∑ d ∈ n.divisors, d) (hnd5 : ¬ 5 ∣ ∑ d ∈ n.divisors, d) :
    (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 4) ∨
    (a = 1 ∧ b = 4 ∧ c = 1) ∨ (a = 3 ∧ b = 1 ∧ c = 1) := by
  have hpowa : 61 ≤ 61 ^ a := base_le_pow (by omega) ha
  have hpowb : 67 ≤ 67 ^ b := base_le_pow (by omega) hb
  have hpowc : 73 ≤ 73 ^ c := base_le_pow (by omega) hc
  have hpow1 : 83 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have hpow2 : 85 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
  have hpow3 : 87 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
  have ha_le : a ≤ 4 := by
    by_contra hgt
    have h5 : 61 ^ 5 ≤ 61 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 525 * 61 ^ 5 * 67 * 73 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ h5) hpowb) hpowc) hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 525 * 61 ^ 5 * 67 * 73 * 83 * 85 * 87 := by norm_num [LIMIT]
    omega
  have hb_le : b ≤ 4 := by
    by_contra hgt
    have h5 : 67 ^ 5 ≤ 67 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 525 * 61 * 67 ^ 5 * 73 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpowa) h5) hpowc) hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 525 * 61 * 67 ^ 5 * 73 * 83 * 85 * 87 := by norm_num [LIMIT]
    omega
  have hc_le : c ≤ 4 := by
    by_contra hgt
    have h5 : 73 ^ 5 ≤ 73 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 525 * 61 * 67 * 73 ^ 5 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hpowa) hpowb) h5) hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 525 * 61 * 67 * 73 ^ 5 * 83 * 85 * 87 := by norm_num [LIMIT]
    omega
  have ha_cases : a = 1 ∨ a = 3 := by
    have hall : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases hall with h | h | h | h
    · exact Or.inl h
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 61 2 = 3 * 1261 := by decide
      rw [hd]; exact ⟨992 * 1261 * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exact Or.inr h
    · exfalso; apply hnd5; rw [hsig_eq, h]
      have hd : sigmaPE 61 4 = 5 * 2815321 := by decide
      rw [hd]; exact ⟨992 * 2815321 * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hb_cases : b = 1 ∨ b = 4 := by
    have hall : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases hall with h | h | h | h
    · exact Or.inl h
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 67 2 = 3 * 1519 := by decide
      rw [hd]; exact ⟨992 * sigmaPE 61 a * 1519 * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exfalso; apply hnd5; rw [hsig_eq, h]
      have hd : sigmaPE 67 3 = 5 * 61064 := by decide
      rw [hd]; exact ⟨992 * sigmaPE 61 a * 61064 * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exact Or.inr h
  have hc_cases : c = 1 ∨ c = 4 := by
    have hall : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases hall with h | h | h | h
    · exact Or.inl h
    · exfalso; apply hnd3; rw [hsig_eq, h]
      have hd : sigmaPE 73 2 = 3 * 1801 := by decide
      rw [hd]; exact ⟨992 * sigmaPE 61 a * sigmaPE 67 b * 1801 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exfalso; apply hnd5; rw [hsig_eq, h]
      have hd : sigmaPE 73 3 = 5 * 78884 := by decide
      rw [hd]; exact ⟨992 * sigmaPE 61 a * sigmaPE 67 b * 78884 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    · exact Or.inr h
  have hnot_ab : ¬ (a = 3 ∧ b = 4) := by
    rintro ⟨ha3, hb4⟩
    have hmul : 525 * 61 ^ 3 * 67 ^ 4 * 73 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq, ha3, hb4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) hpowc)
        hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 525 * 61 ^ 3 * 67 ^ 4 * 73 * 83 * 85 * 87 := by norm_num [LIMIT]
    omega
  have hnot_ac : ¬ (a = 3 ∧ c = 4) := by
    rintro ⟨ha3, hc4⟩
    have hmul : 525 * 61 ^ 3 * 67 * 73 ^ 4 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq, ha3, hc4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hpowb)) hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 525 * 61 ^ 3 * 67 * 73 ^ 4 * 83 * 85 * 87 := by norm_num [LIMIT]
    omega
  have hnot_bc : ¬ (b = 4 ∧ c = 4) := by
    rintro ⟨hb4, hc4⟩
    have hmul : 525 * 61 * 67 ^ 4 * 73 ^ 4 * 83 * 85 * 87 ≤ n := by
      rw [hn_eq, hb4, hc4]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpowa))) hpow1) hpow2) hpow3
    have hbig : LIMIT ≤ 525 * 61 * 67 ^ 4 * 73 ^ 4 * 83 * 85 * 87 := by norm_num [LIMIT]
    omega
  rcases ha_cases with ha' | ha' <;> rcases hb_cases with hb' | hb' <;> rcases hc_cases with hc' | hc'
  · exact Or.inl ⟨ha', hb', hc'⟩
  · exact Or.inr (Or.inl ⟨ha', hb', hc'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha', hb', hc'⟩))
  · exact absurd ⟨hb', hc'⟩ hnot_bc
  · exact Or.inr (Or.inr (Or.inr ⟨ha', hb', hc'⟩))
  · exact absurd ⟨ha', hc'⟩ hnot_ac
  · exact absurd ⟨ha', hb'⟩ hnot_ab
  · exact absurd ⟨ha', hb'⟩ hnot_ab

/- ### Part 4: Part B — Blocked odd `p2` iteration, general `a3 ≥ 2` solver, and 4 compact `decide +kernel` shards -/

private lemma p2_ge_of_deficient
    {A1 S1 p2 a2 : ℕ}
    (hp2_pos : 0 < p2) (ha2 : 1 ≤ a2) (hdef1 : S1 < 2 * A1)
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2)) :
    S1 / (2 * A1 - S1) + 1 ≤ p2 := by
  set D1 := 2 * A1 - S1
  have hD1_pos : 0 < D1 := by omega
  have hpow_pos : 0 < p2 ^ (a2 - 1) := Nat.pow_pos hp2_pos
  have h1 : S1 * ((p2 + 1) * p2 ^ (a2 - 1)) ≤ S1 * sigmaPE p2 a2 :=
    Nat.mul_le_mul_left S1 (add_one_mul_pow_le_sigmaPE ha2)
  have h2 : p2 ^ a2 = p2 * p2 ^ (a2 - 1) := by
    have : a2 = (a2 - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h3 : (S1 * (p2 + 1)) * p2 ^ (a2 - 1) < (2 * A1 * p2) * p2 ^ (a2 - 1) := by
    have hl : (S1 * (p2 + 1)) * p2 ^ (a2 - 1) = S1 * ((p2 + 1) * p2 ^ (a2 - 1)) := by ring
    have hr : (2 * A1 * p2) * p2 ^ (a2 - 1) = 2 * (A1 * p2 ^ a2) := by rw [h2]; ring
    omega
  have h4 : S1 * (p2 + 1) < 2 * A1 * p2 := Nat.lt_of_mul_lt_mul_right h3
  have h5 : S1 < D1 * p2 := by
    have hsplit : 2 * A1 = D1 + S1 := by omega
    rw [hsplit] at h4
    nlinarith
  have hdm : D1 * (S1 / D1) + S1 % D1 = S1 := Nat.div_add_mod S1 D1
  by_contra hlt
  have hmul : D1 * p2 ≤ D1 * (S1 / D1) := Nat.mul_le_mul_left D1 (by omega)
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
  have hp3_pos : 0 < p3 := by omega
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

private def smallPrimes23 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]

private def notDiv23 (p : ℕ) : Bool :=
  smallPrimes23.all (fun q => p % q != 0)

private lemma notDiv23_of_prime {p : ℕ} (hp : p.Prime) (hlo : 83 ≤ p) :
    notDiv23 p = true := by
  unfold notDiv23
  rw [List.all_eq_true]
  intro q hq
  have hq_bounds : 2 ≤ q ∧ q ≤ 23 := by
    have hall : smallPrimes23.all (fun x => decide (2 ≤ x ∧ x ≤ 23)) = true := by decide
    have h1 := List.all_eq_true.mp hall q hq
    simpa [decide_eq_true_eq] using h1
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2 <;> omega

private def candsStep2 (start : ℕ) (pred : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let p := start + 2 * k
    if pred p then p :: candsStep2 start pred k else candsStep2 start pred k

private lemma mem_candsStep2 {start : ℕ} {pred : ℕ → Bool} {n p : ℕ}
    (hlo : start ≤ p) (hhi : p < start + 2 * n) (hmod : (p - start) % 2 = 0)
    (hpred : pred p = true) :
    p ∈ candsStep2 start pred n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [candsStep2]
    by_cases hlt : p < start + 2 * k
    · split_ifs
      · exact List.mem_cons_of_mem _ (ih hlt)
      · exact ih hlt
    · have heq : p = start + 2 * k := by omega
      subst heq
      simp [hpred]

private def checkDelta1 (A2 S2 D2 p2 delta : ℕ) : Bool :=
  if (S2 - delta) % D2 != 0 then true
  else
    let p3 := (S2 - delta) / D2
    !(p2 < p3 && A2 * p3 < LIMIT)

private def checkA3Loop (A2 S2 D2 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a3 => decide (LIMIT ≤ A2 * (p2 + 2) ^ a3)
  | fuel + 1, a3 =>
    if LIMIT ≤ A2 * (p2 + 2) ^ a3 then true
    else
      let okThis :=
        if a3 == 1 then
          if S2 ≤ D2 * (p2 + 2) then true
          else checkDelta1 A2 S2 D2 p2 2 && checkDelta1 A2 S2 D2 p2 14
        else
          if S2 ≤ D2 * (p2 + 1) then true
          else
            let p3 := S2 / D2 + 1
            let pa := p3 ^ a3
            let rhs := S2 * sigmaPE p3 (a3 - 1)
            !(p2 < p3 && A2 * pa < LIMIT && (D2 * pa + 2 == rhs || D2 * pa + 14 == rhs))
      okThis && checkA3Loop A2 S2 D2 p2 fuel (a3 + 1)

private def checkA2Loop (A1 S1 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a2 => decide (LIMIT ≤ A1 * p2 ^ a2 * (p2 + 2))
  | fuel + 1, a2 =>
    let A2 := A1 * p2 ^ a2
    if LIMIT ≤ A2 * (p2 + 2) then true
    else
      let S2 := S1 * sigmaPE p2 a2
      let okThis :=
        if S2 % 3 == 0 || S2 % 5 == 0 || 2 * A2 ≤ S2 then true
        else
          let D2 := 2 * A2 - S2
          checkA3Loop A2 S2 D2 p2 8 1
      okThis && checkA2Loop A1 S1 p2 fuel (a2 + 1)

private def checkP2Block (A1 S1 p2Cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, p2 =>
    if p2Cap < p2 || LIMIT ≤ A1 * p2 * (p2 + 2) then true
    else
      let okThis := if notDiv23 p2 then checkA2Loop A1 S1 p2 8 1 else true
      okThis && checkP2Block A1 S1 p2Cap fuel (p2 + 2)

private def checkP2Blocks (A1 S1 p2Cap : ℕ) : ℕ → ℕ → Bool
  | 0, p2 => decide (p2Cap < p2 || LIMIT ≤ A1 * p2 * (p2 + 2))
  | blocks + 1, p2 =>
    if p2Cap < p2 || LIMIT ≤ A1 * p2 * (p2 + 2) then true
    else checkP2Block A1 S1 p2Cap 64 p2 && checkP2Blocks A1 S1 p2Cap blocks (p2 + 128)

private def checkA1Loop (M SM p1 : ℕ) : ℕ → ℕ → Bool
  | 0, a1 => decide (LIMIT ≤ M * p1 ^ a1 * (p1 + 2) * (p1 + 4))
  | fuel + 1, a1 =>
    let A1 := M * p1 ^ a1
    if LIMIT ≤ A1 * (p1 + 2) * (p1 + 4) then true
    else
      let S1 := SM * sigmaPE p1 a1
      let okThis :=
        if S1 % 3 == 0 || S1 % 5 == 0 || 2 * A1 ≤ S1 then true
        else
          let D1 := 2 * A1 - S1
          let p2Cap := 2 * S1 / D1 + 1
          let lo0 := max (p1 + 2) (S1 / D1 + 1)
          let p2Lo := if lo0 % 2 == 1 then lo0 else lo0 + 1
          checkP2Blocks A1 S1 p2Cap 12 p2Lo
      okThis && checkA1Loop M SM p1 fuel (a1 + 1)

private def checkP1List (M SM : ℕ) (c1 : List ℕ) : Bool :=
  c1.all (fun p1 => checkA1Loop M SM p1 8 1)

private lemma checkDelta1_sound
    {A2 S2 D2 p2 p3 delta : ℕ}
    (hD2 : 0 < D2) (hp23 : p2 + 2 ≤ p3)
    (hmain : D2 * p3 = S2 - delta) (hlt : A2 * p3 < LIMIT)
    (hchk : checkDelta1 A2 S2 D2 p2 delta = true) :
    False := by
  unfold checkDelta1 at hchk
  have hmod0 : (S2 - delta) % D2 = 0 := by rw [← hmain, mul_comm, Nat.mul_mod_left]
  have hnot_mod : ¬ ((S2 - delta) % D2 != 0) = true := by simp [hmod0]
  rw [if_neg hnot_mod] at hchk
  have hdiv : (S2 - delta) / D2 = p3 := by rw [← hmain, Nat.mul_div_right p3 hD2]
  rw [hdiv] at hchk
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
  rcases hchk with h1 | h2 <;> omega

private lemma checkA3_sound
    {A2 S2 p2 p3 a3 Δ fuel a3_lo : ℕ}
    (ha3_ge : a3_lo ≤ a3) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S2 < 2 * A2)
    (hΔ_2_14 : Δ = 2 ∨ Δ = 14) (hΔ_lt : Δ < S2)
    (hsig_eq : S2 * sigmaPE p3 a3 = 2 * (A2 * p3 ^ a3) + Δ)
    (hn_lt : A2 * p3 ^ a3 < LIMIT)
    (hchk : checkA3Loop A2 S2 (2 * A2 - S2) p2 fuel a3_lo = true) :
    False := by
  set D2 := 2 * A2 - S2
  have hD2 : 0 < D2 := by omega
  have hpow_ge : ∀ k, k ≤ a3 → A2 * (p2 + 2) ^ k ≤ A2 * p3 ^ a3 := by
    intro k hk
    exact Nat.mul_le_mul_left A2
      (le_trans (Nat.pow_le_pow_left hp23 k) (Nat.pow_le_pow_right (by omega) hk))
  induction fuel generalizing a3_lo with
  | zero =>
    simp only [checkA3Loop, decide_eq_true_eq] at hchk
    have := hpow_ge a3_lo ha3_ge
    omega
  | succ fuel ih =>
    unfold checkA3Loop at hchk
    dsimp only at hchk
    have hnot_big : ¬ LIMIT ≤ A2 * (p2 + 2) ^ a3_lo := by have := hpow_ge a3_lo ha3_ge; omega
    rw [if_neg hnot_big] at hchk
    rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
    by_cases heq : a3 = a3_lo
    · subst heq
      by_cases ha3_1 : a3 = 1
      · subst ha3_1
        simp only [beq_self_eq_true, ↓reduceIte] at hok
        have hmain : D2 * p3 = S2 - Δ := by
          have h1 : S2 * (p3 + 1) = 2 * (A2 * p3) + Δ := by
            simpa [sigmaPE_one, pow_one, mul_assoc] using hsig_eq
          have h2 : (D2 + S2) * p3 = 2 * A2 * p3 := by
            rw [show D2 + S2 = 2 * A2 by omega]
          have h3 : D2 * p3 + Δ = S2 := by nlinarith
          omega
        have hnot_small : ¬ S2 ≤ D2 * (p2 + 2) := by
          have h1 : D2 * (p2 + 2) ≤ D2 * p3 := Nat.mul_le_mul_left D2 hp23
          have hΔ_pos : 0 < Δ := by rcases hΔ_2_14 with h | h <;> omega
          omega
        rw [if_neg hnot_small] at hok
        rcases (Bool.and_eq_true _ _).mp hok with ⟨hok1, hok2⟩
        have hlt1 : A2 * p3 < LIMIT := by simpa [pow_one] using hn_lt
        rcases hΔ_2_14 with rfl | rfl
        · exact checkDelta1_sound hD2 hp23 hmain hlt1 hok1
        · exact checkDelta1_sound hD2 hp23 hmain hlt1 hok2
      · have ha3_2 : 2 ≤ a3 := by omega
        have hne1 : (a3 == 1) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; omega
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
          have h5 : (D2 + S2) * (p2 + 1) = 2 * A2 * (p2 + 1) := by
            rw [show D2 + S2 = 2 * A2 by omega]
          nlinarith
        rw [if_neg hnot_small] at hok
        have hmain : D2 * p3 ^ a3 + Δ = S2 * sigmaPE p3 (a3 - 1) := by
          have hsig_split : sigmaPE p3 a3 = sigmaPE p3 (a3 - 1) + p3 ^ a3 := by
            have : a3 = (a3 - 1) + 1 := by omega
            conv_lhs => rw [this, sigmaPE]
            rw [← this]
          rw [hsig_split] at hsig_eq
          have h2 : (D2 + S2) * p3 ^ a3 = 2 * A2 * p3 ^ a3 := by
            rw [show D2 + S2 = 2 * A2 by omega]
          nlinarith
        have hp3_eq : p3 = S2 / D2 + 1 :=
          p3_eq_div_add_one hD2 (by omega) ha3_2 hΔ_lt hmain
        rw [← hp3_eq] at hok
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
          decide_eq_false_iff_not, beq_eq_false_iff_ne] at hok
        rcases hok with (h1 | h2) | ⟨h3, h4⟩
        · omega
        · omega
        · rcases hΔ_2_14 with rfl | rfl
          · exact h3 hmain
          · exact h4 hmain
    · exact ih (by omega) hnext

private lemma checkA2_sound
    {A1 S1 p2 p3 a2 a3 Δ fuel a2_lo : ℕ}
    (ha2_ge : a2_lo ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2))
    (hnd3_2 : ¬ 3 ∣ S1 * sigmaPE p2 a2) (hnd5_2 : ¬ 5 ∣ S1 * sigmaPE p2 a2)
    (hΔ_2_14 : Δ = 2 ∨ Δ = 14) (hΔ_lt : Δ < S1 * sigmaPE p2 a2)
    (hsig_eq : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (A1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : A1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkA2Loop A1 S1 p2 fuel a2_lo = true) :
    False := by
  have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow (by omega) ha3_pos)
  have hpow_ge : ∀ k, k ≤ a2 → A1 * p2 ^ k * (p2 + 2) ≤ A1 * p2 ^ a2 * p3 ^ a3 := by
    intro k hk
    exact Nat.mul_le_mul (Nat.mul_le_mul_left A1 (Nat.pow_le_pow_right (by omega) hk)) hp3_ge
  induction fuel generalizing a2_lo with
  | zero =>
    simp only [checkA2Loop, decide_eq_true_eq] at hchk
    have := hpow_ge a2_lo ha2_ge
    omega
  | succ fuel ih =>
    unfold checkA2Loop at hchk
    dsimp only at hchk
    have hnot_big : ¬ LIMIT ≤ A1 * p2 ^ a2_lo * (p2 + 2) := by have := hpow_ge a2_lo ha2_ge; omega
    rw [if_neg hnot_big] at hchk
    rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
    by_cases heq : a2 = a2_lo
    · subst heq
      have hnot3 : (S1 * sigmaPE p2 a2) % 3 ≠ 0 := fun h => hnd3_2 (Nat.dvd_of_mod_eq_zero h)
      have hnot5 : (S1 * sigmaPE p2 a2) % 5 ≠ 0 := fun h => hnd5_2 (Nat.dvd_of_mod_eq_zero h)
      have hcond : ¬ ((S1 * sigmaPE p2 a2 % 3 == 0 || S1 * sigmaPE p2 a2 % 5 == 0 ||
          decide (2 * (A1 * p2 ^ a2) ≤ S1 * sigmaPE p2 a2)) = true) := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        omega
      rw [if_neg hcond] at hok
      exact checkA3_sound ha3_pos ha3_pos hp2_lo hp23 hdef2 hΔ_2_14 hΔ_lt hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private lemma checkP2Block_sound
    {A1 S1 p2Cap p2 fuel p2_lo : ℕ}
    (hle : p2_lo ≤ p2) (hlt : p2 < p2_lo + 2 * fuel) (hmod : (p2 - p2_lo) % 2 = 0)
    (hcap : p2 ≤ p2Cap) (hlim : A1 * p2 * (p2 + 2) < LIMIT)
    (hnd : notDiv23 p2 = true)
    (hchk : checkP2Block A1 S1 p2Cap fuel p2_lo = true) :
    checkA2Loop A1 S1 p2 8 1 = true := by
  induction fuel generalizing p2_lo with
  | zero => omega
  | succ fuel ih =>
    unfold checkP2Block at hchk
    dsimp only at hchk
    have hnot_stop : ¬ (decide (p2Cap < p2_lo) || decide (LIMIT ≤ A1 * p2_lo * (p2_lo + 2))) = true := by
      have hm : A1 * p2_lo * (p2_lo + 2) ≤ A1 * p2 * (p2 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A1 hle) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    rw [if_neg hnot_stop] at hchk
    rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
    by_cases heq : p2 = p2_lo
    · subst heq
      rw [if_pos hnd] at hok
      exact hok
    · exact ih (by omega) (by omega) (by omega) hnext

private lemma checkP2Blocks_sound
    {A1 S1 p2Cap p2 blocks p2_lo : ℕ}
    (hle : p2_lo ≤ p2) (hmod : (p2 - p2_lo) % 2 = 0)
    (hcap : p2 ≤ p2Cap) (hlim : A1 * p2 * (p2 + 2) < LIMIT)
    (hnd : notDiv23 p2 = true)
    (hchk : checkP2Blocks A1 S1 p2Cap blocks p2_lo = true) :
    checkA2Loop A1 S1 p2 8 1 = true := by
  induction blocks generalizing p2_lo with
  | zero =>
    unfold checkP2Blocks at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hm : A1 * p2_lo * (p2_lo + 2) ≤ A1 * p2 * (p2 + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A1 hle) (by omega)
    omega
  | succ blocks ih =>
    unfold checkP2Blocks at hchk
    have hnot_stop : ¬ (decide (p2Cap < p2_lo) || decide (LIMIT ≤ A1 * p2_lo * (p2_lo + 2))) = true := by
      have hm : A1 * p2_lo * (p2_lo + 2) ≤ A1 * p2 * (p2 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A1 hle) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    rw [if_neg hnot_stop] at hchk
    rcases (Bool.and_eq_true _ _).mp hchk with ⟨hblk, hnext⟩
    by_cases hin : p2 < p2_lo + 128
    · exact checkP2Block_sound hle (by omega) hmod hcap hlim hnd hblk
    · exact ih (by omega) (by omega) hnext

private lemma checkA1_sound
    {M SM p1 p2 p3 a1 a2 a3 Δ fuel a1_lo : ℕ}
    (ha1_ge : a1_lo ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_lo : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hdef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnd3_1 : ¬ 3 ∣ SM * sigmaPE p1 a1) (hnd5_1 : ¬ 5 ∣ SM * sigmaPE p1 a1)
    (hnd3_2 : ¬ 3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hnd5_2 : ¬ 5 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hΔ_2_14 : Δ = 2 ∨ Δ = 14) (hΔ_lt : Δ < SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkA1Loop M SM p1 fuel a1_lo = true) :
    False := by
  have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow (by omega) ha2_pos)
  have hp3_ge : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3_pos)
  have hpow_ge : ∀ k, k ≤ a1 → M * p1 ^ k * (p1 + 2) * (p1 + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    intro k hk
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega) hk)) hp2_ge) hp3_ge
  induction fuel generalizing a1_lo with
  | zero =>
    simp only [checkA1Loop, decide_eq_true_eq] at hchk
    have := hpow_ge a1_lo ha1_ge
    omega
  | succ fuel ih =>
    unfold checkA1Loop at hchk
    dsimp only at hchk
    have hnot_big : ¬ LIMIT ≤ M * p1 ^ a1_lo * (p1 + 2) * (p1 + 4) := by have := hpow_ge a1_lo ha1_ge; omega
    rw [if_neg hnot_big] at hchk
    rcases (Bool.and_eq_true _ _).mp hchk with ⟨hok, hnext⟩
    by_cases heq : a1 = a1_lo
    · subst heq
      have hnot3 : (SM * sigmaPE p1 a1) % 3 ≠ 0 := fun h => hnd3_1 (Nat.dvd_of_mod_eq_zero h)
      have hnot5 : (SM * sigmaPE p1 a1) % 5 ≠ 0 := fun h => hnd5_1 (Nat.dvd_of_mod_eq_zero h)
      have hcond : ¬ ((SM * sigmaPE p1 a1 % 3 == 0 || SM * sigmaPE p1 a1 % 5 == 0 ||
          decide (2 * (M * p1 ^ a1) ≤ SM * sigmaPE p1 a1)) = true) := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        omega
      rw [if_neg hcond] at hok
      have hΔ_pos : 0 < Δ := by rcases hΔ_2_14 with h | h <;> omega
      have hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
          SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
      have hp2_le_cap : p2 ≤ 2 * (SM * sigmaPE p1 a1) / (2 * (M * p1 ^ a1) - SM * sigmaPE p1 a1) + 1 :=
        p2_le_of_abundant (by omega) hp23 hdef1 hab
      have hp2_ge_def : (SM * sigmaPE p1 a1) / (2 * (M * p1 ^ a1) - SM * sigmaPE p1 a1) + 1 ≤ p2 :=
        p2_ge_of_deficient hp2.pos ha2_pos hdef1 hdef2
      have hlim_p2 : M * p1 ^ a1 * p2 * (p2 + 2) < LIMIT := by
        have h1 : M * p1 ^ a1 * p2 * (p2 + 2) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (base_le_pow (by omega) ha2_pos))
            (le_trans hp23 (base_le_pow (by omega) ha3_pos))
        omega
      have hnds2 : notDiv23 p2 = true := notDiv23_of_prime hp2 (by omega)
      have hp2_odd : p2 % 2 = 1 := by rcases hodd2 with ⟨k, hk⟩; omega
      set lo0 := max (p1 + 2) ((SM * sigmaPE p1 a1) / (2 * (M * p1 ^ a1) - SM * sigmaPE p1 a1) + 1)
      set p2Lo := if lo0 % 2 == 1 then lo0 else lo0 + 1
      have hlo0_le : lo0 ≤ p2 := max_le hp12 hp2_ge_def
      have hp2Lo_le : p2Lo ≤ p2 := by
        dsimp only [p2Lo]
        split_ifs with h
        · exact hlo0_le
        · simp only [beq_iff_eq] at h; omega
      have hp2Lo_mod : (p2 - p2Lo) % 2 = 0 := by
        dsimp only [p2Lo]
        split_ifs with h
        · simp only [beq_iff_eq] at h; omega
        · simp only [beq_iff_eq] at h; omega
      have hchk_a2 : checkA2Loop (M * p1 ^ a1) (SM * sigmaPE p1 a1) p2 8 1 = true :=
        checkP2Blocks_sound hp2Lo_le hp2Lo_mod hp2_le_cap hlim_p2 hnds2 hok
      exact checkA2_sound ha2_pos ha3_pos (by omega) hp23 hdef2 hnd3_2 hnd5_2
        hΔ_2_14 hΔ_lt hsig_eq hn_lt hchk_a2
    · exact ih (by omega) hnext

private lemma checkP1List_sound
    {M SM p1 p2 p3 a1 a2 a3 Δ : ℕ} {c1 : List ℕ}
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_mem : p1 ∈ c1) (hp2 : p2.Prime) (hodd2 : Odd p2)
    (hp1_lo : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hdef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnd3_1 : ¬ 3 ∣ SM * sigmaPE p1 a1) (hnd5_1 : ¬ 5 ∣ SM * sigmaPE p1 a1)
    (hnd3_2 : ¬ 3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hnd5_2 : ¬ 5 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hΔ_2_14 : Δ = 2 ∨ Δ = 14) (hΔ_lt : Δ < SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkP1List M SM c1 = true) :
    False := by
  have h1 := List.all_eq_true.mp hchk p1 hp1_mem
  exact checkA1_sound ha1_pos ha2_pos ha3_pos hp2 hodd2 hp1_lo hp12 hp23
    hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_14 hΔ_lt hsig_eq hn_lt h1

private def M_1_1_1 : ℕ := 156634275
private def SM_1_1_1 : ℕ := 309488128
private def M_1_1_4 : ℕ := 60933395757675
private def SM_1_1_4 : ℕ := 120418739905792
private def M_1_4_1 : ℕ := 47109794451825
private def SM_1_4_1 : ℕ := 93103318097536
private def M_3_1_1 : ℕ := 582836137275
private def SM_3_1_1 : ℕ := 1151914812416

private lemma shard_1_1_1 : checkP1List M_1_1_1 SM_1_1_1 (candsStep2 83 notDiv23 89) = true := by
  decide +kernel
private lemma shard_1_1_4 : checkP1List M_1_1_4 SM_1_1_4 (candsStep2 83 notDiv23 89) = true := by
  decide +kernel
private lemma shard_1_4_1 : checkP1List M_1_4_1 SM_1_4_1 (candsStep2 83 notDiv23 89) = true := by
  decide +kernel
private lemma shard_3_1_1 : checkP1List M_3_1_1 SM_3_1_1 (candsStep2 83 notDiv23 89) = true := by
  decide +kernel

private lemma partB_dispatch
    {M SM p1 p2 p3 a1 a2 a3 Δ : ℕ}
    (hSM_gt : 14 < SM)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2)
    (hp1_lo : 83 ≤ p1) (hp1_hi : p1 ≤ 259) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hdef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnd3 : ¬ 3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd5 : ¬ 5 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hΔ_2_14 : Δ = 2 ∨ Δ = 14)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hcase : (M = M_1_1_1 ∧ SM = SM_1_1_1) ∨ (M = M_1_1_4 ∧ SM = SM_1_1_4) ∨
      (M = M_1_4_1 ∧ SM = SM_1_4_1) ∨ (M = M_3_1_1 ∧ SM = SM_3_1_1)) :
    False := by
  have hnd3_1 : ¬ 3 ∣ SM * sigmaPE p1 a1 := fun h =>
    hnd3 (dvd_trans h ⟨sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩)
  have hnd5_1 : ¬ 5 ∣ SM * sigmaPE p1 a1 := fun h =>
    hnd5 (dvd_trans h ⟨sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩)
  have hnd3_2 : ¬ 3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hnd3 (dvd_trans h ⟨sigmaPE p3 a3, by ring⟩)
  have hnd5_2 : ¬ 5 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hnd5 (dvd_trans h ⟨sigmaPE p3 a3, by ring⟩)
  have hΔ_lt : Δ < SM * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    have h1 : 1 ≤ sigmaPE p1 a1 := sigmaPE_pos p1 a1
    have h2 : 1 ≤ sigmaPE p2 a2 := sigmaPE_pos p2 a2
    have h3 : SM ≤ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := by
      calc SM = SM * 1 * 1 := by ring
        _ ≤ SM * sigmaPE p1 a1 * sigmaPE p2 a2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left SM h1) h2
    rcases hΔ_2_14 with h | h <;> omega
  have hnds1 : notDiv23 p1 = true := notDiv23_of_prime hp1 hp1_lo
  have hodd1_mod : p1 % 2 = 1 := by rcases hodd1 with ⟨k, hk⟩; omega
  have hmem : p1 ∈ candsStep2 83 notDiv23 89 :=
    mem_candsStep2 (by omega) (by omega) (by omega) hnds1
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact checkP1List_sound ha1 ha2 ha3 hmem hp2 hodd2
      hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_14 hΔ_lt hsig_eq hn_lt shard_1_1_1
  · exact checkP1List_sound ha1 ha2 ha3 hmem hp2 hodd2
      hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_14 hΔ_lt hsig_eq hn_lt shard_1_1_4
  · exact checkP1List_sound ha1 ha2 ha3 hmem hp2 hodd2
      hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_14 hΔ_lt hsig_eq hn_lt shard_1_4_1
  · exact checkP1List_sound ha1 ha2 ha3 hmem hp2 hodd2
      hp1_lo hp12 hp23 hdef1 hdef2 hnd3_1 hnd5_1 hnd3_2 hnd5_2 hΔ_2_14 hΔ_lt hsig_eq hn_lt shard_3_1_1

/- ### Part 5: Final assembly -/

private lemma main_contra
    {a b c a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_75 : 75 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  have hp1_lo : 83 ≤ p1 := p1_ge_83 ha hb hc ha1 ha2 ha3 hp1 hodd1 hp1_75 hp12 hp23 hn_eq hdef
  have h61p : Nat.Prime 61 := by norm_num
  have h67p : Nat.Prime 67 := by norm_num
  have h73p : Nat.Prime 73 := by norm_num
  have hcop61 : Nat.Coprime 525 (61 ^ a) :=
    (coprime_of_prime_gt h61p (by norm_num)).pow_right a
  have hnd67 : ¬ 67 ∣ 525 * 61 ^ a := by
    intro hd
    rcases h67p.dvd_mul.mp hd with h1 | h2
    · have : 525 % 67 ≠ 0 := by norm_num
      exact this (Nat.mod_eq_zero_of_dvd h1)
    · have := h67p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop67 : Nat.Coprime (525 * 61 ^ a) (67 ^ b) :=
    (coprime_of_prime_gt h67p hnd67).pow_right b
  have hnd73 : ¬ 73 ∣ 525 * 61 ^ a * 67 ^ b := by
    intro hd
    rcases h73p.dvd_mul.mp hd with h1 | h2
    · rcases h73p.dvd_mul.mp h1 with h525 | h61
      · have : 525 % 73 ≠ 0 := by norm_num
        exact this (Nat.mod_eq_zero_of_dvd h525)
      · have := h73p.dvd_of_dvd_pow h61; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h73p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcop73 : Nat.Coprime (525 * 61 ^ a * 67 ^ b) (73 ^ c) :=
    (coprime_of_prime_gt h73p hnd73).pow_right c
  have hcop1 : Nat.Coprime (525 * 61 ^ a * 67 ^ b * 73 ^ c) (p1 ^ a1) :=
    (coprime_of_prime_gt hp1 (not_dvd_prefix_525 hp1 hp1_75)).pow_right a1
  have hnd_p2 : ¬ p2 ∣ 525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with h1 | h2
    · exact not_dvd_prefix_525 hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop2 : Nat.Coprime (525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1) (p2 ^ a2) :=
    (coprime_of_prime_gt hp2 hnd_p2).pow_right a2
  have hnd_p3 : ¬ p3 ∣ 525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · exact not_dvd_prefix_525 hp3 (by omega) h1'
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop3 : Nat.Coprime (525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (coprime_of_prime_gt hp3 hnd_p3).pow_right a3
  have hsig525 : ∑ d ∈ (525 : ℕ).divisors, d = 992 := by
    rw [show (525 : ℕ) = 3 ^ 1 * 5 ^ 2 * 7 ^ 1 by norm_num,
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 1 * 5 ^ 2) (7 ^ 1)),
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 1) (5 ^ 2)),
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 1,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 2,
      sum_divisors_prime_pow_eq_sigmaPE (by norm_num) 1]
    decide
  set A1 := 525 * 61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1
  set A2 := A1 * p2 ^ a2
  have hsigA1 : ∑ d ∈ A1.divisors, d =
      992 * sigmaPE 61 a * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 := by
    dsimp only [A1]
    rw [sum_divisors_mul_coprime hcop1, sum_divisors_mul_coprime hcop73,
      sum_divisors_mul_coprime hcop67, sum_divisors_mul_coprime hcop61, hsig525,
      sum_divisors_prime_pow_eq_sigmaPE h61p a,
      sum_divisors_prime_pow_eq_sigmaPE h67p b,
      sum_divisors_prime_pow_eq_sigmaPE h73p c,
      sum_divisors_prime_pow_eq_sigmaPE hp1 a1]
  have hsigA2 : ∑ d ∈ A2.divisors, d =
      992 * sigmaPE 61 a * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [A2]
    rw [sum_divisors_mul_coprime hcop2, hsigA1,
      sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsig_eq : ∑ d ∈ n.divisors, d =
      992 * sigmaPE 61 a * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hn_eq, sum_divisors_mul_coprime hcop3, hsigA2,
      sum_divisors_prime_pow_eq_sigmaPE hp3 a3]
  have hA1_pos : 0 < A1 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))) (Nat.pow_pos hp1.pos)
  have hA2_pos : 0 < A2 := Nat.mul_pos hA1_pos (Nat.pow_pos hp2.pos)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hA2_pos (Nat.pow_pos hp3.pos)
  have hA1_prop : A1 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; dsimp only [A2, A1]; ring⟩, ?_⟩
    have hp2_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha2)
    have hp3_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
    have hgt1 : 1 < p2 ^ a2 * p3 ^ a3 := by nlinarith
    have hmul_eq : n = A1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; dsimp only [A2, A1]; ring
    rw [hmul_eq]
    exact lt_mul_of_one_lt_right hA1_pos hgt1
  have hA2_prop : A2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p3 ^ a3, hn_eq⟩, ?_⟩
    have hgt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
    rw [hn_eq]
    exact lt_mul_of_one_lt_right hA2_pos hgt1
  have hdef1 : 992 * sigmaPE 61 a * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 < 2 * A1 := by
    have h1 : ∑ d ∈ A1.properDivisors, d < A1 := hdef A1 hA1_prop
    have h2 : ∑ d ∈ A1.properDivisors, d + A1 = ∑ d ∈ A1.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A1)).symm
    rw [hsigA1] at h2; omega
  have hdef2 : 992 * sigmaPE 61 a * sigmaPE 67 b * sigmaPE 73 c * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * A2 := by
    have h1 : ∑ d ∈ A2.properDivisors, d < A2 := hdef A2 hA2_prop
    have h2 : ∑ d ∈ A2.properDivisors, d + A2 = ∑ d ∈ A2.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A2)).symm
    rw [hsigA2] at h2; omega
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 : n < ∑ d ∈ n.properDivisors, d := hw.1
    have h2 : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
    omega
  have hp1_hi : p1 ≤ 259 := p1_le_259 hodd1 hp12 hp23 hn_eq hsig_eq hab
  have hDelta_2_14 : (∑ d ∈ n.divisors, d) - 2 * n = 2 ∨ (∑ d ∈ n.divisors, d) - 2 * n = 14 :=
    partA_delta_2_14 ha hb hc ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3 hp1_lo hp1_hi hp12 hp23
      hn_eq hsig_eq hn_lt hn_pos hab hw.2 hdef2
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hdvd525 : 525 ∣ n := ⟨61 ^ a * 67 ^ b * 73 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; ring⟩
  have h3_dvd_n : 3 ∣ n := dvd_trans (by norm_num : 3 ∣ 525) hdvd525
  have h5_dvd_n : 5 ∣ n := dvd_trans (by norm_num : 5 ∣ 525) hdvd525
  have hnd3 : ¬ 3 ∣ ∑ d ∈ n.divisors, d := by
    rcases h3_dvd_n with ⟨q, hq⟩
    intro ⟨r, hr⟩
    rcases hDelta_2_14 with h | h <;> omega
  have hnd5 : ¬ 5 ∣ ∑ d ∈ n.divisors, d := by
    rcases h5_dvd_n with ⟨q, hq⟩
    intro ⟨r, hr⟩
    rcases hDelta_2_14 with h | h <;> omega
  have habc := partA_abc ha hb hc ha1 ha2 ha3 hp1_lo hp12 hp23 hn_eq hsig_eq hn_lt hnd3 hnd5
  have hsig_eq_2n : ∑ d ∈ n.divisors, d = 2 * n + Δ := by omega
  rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hM : 525 * 61 ^ 1 * 67 ^ 1 * 73 ^ 1 = M_1_1_1 := by decide
    have hSM : 992 * sigmaPE 61 1 * sigmaPE 67 1 * sigmaPE 73 1 = SM_1_1_1 := by decide
    dsimp only [A2, A1] at hn_eq hdef1 hdef2
    rw [hM] at hn_eq hdef1 hdef2; rw [hSM] at hsig_eq hdef1 hdef2
    rw [hsig_eq] at hnd3 hnd5 hsig_eq_2n; rw [hn_eq] at hn_lt hsig_eq_2n
    exact partB_dispatch (by norm_num [SM_1_1_1]) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hp1_lo hp1_hi hp12 hp23
      hdef1 hdef2 hnd3 hnd5 hDelta_2_14 hsig_eq_2n hn_lt (Or.inl ⟨rfl, rfl⟩)
  · have hM : 525 * 61 ^ 1 * 67 ^ 1 * 73 ^ 4 = M_1_1_4 := by decide
    have hSM : 992 * sigmaPE 61 1 * sigmaPE 67 1 * sigmaPE 73 4 = SM_1_1_4 := by decide
    dsimp only [A2, A1] at hn_eq hdef1 hdef2
    rw [hM] at hn_eq hdef1 hdef2; rw [hSM] at hsig_eq hdef1 hdef2
    rw [hsig_eq] at hnd3 hnd5 hsig_eq_2n; rw [hn_eq] at hn_lt hsig_eq_2n
    exact partB_dispatch (by norm_num [SM_1_1_4]) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hp1_lo hp1_hi hp12 hp23
      hdef1 hdef2 hnd3 hnd5 hDelta_2_14 hsig_eq_2n hn_lt (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · have hM : 525 * 61 ^ 1 * 67 ^ 4 * 73 ^ 1 = M_1_4_1 := by decide
    have hSM : 992 * sigmaPE 61 1 * sigmaPE 67 4 * sigmaPE 73 1 = SM_1_4_1 := by decide
    dsimp only [A2, A1] at hn_eq hdef1 hdef2
    rw [hM] at hn_eq hdef1 hdef2; rw [hSM] at hsig_eq hdef1 hdef2
    rw [hsig_eq] at hnd3 hnd5 hsig_eq_2n; rw [hn_eq] at hn_lt hsig_eq_2n
    exact partB_dispatch (by norm_num [SM_1_4_1]) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hp1_lo hp1_hi hp12 hp23
      hdef1 hdef2 hnd3 hnd5 hDelta_2_14 hsig_eq_2n hn_lt (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · have hM : 525 * 61 ^ 3 * 67 ^ 1 * 73 ^ 1 = M_3_1_1 := by decide
    have hSM : 992 * sigmaPE 61 3 * sigmaPE 67 1 * sigmaPE 73 1 = SM_3_1_1 := by decide
    dsimp only [A2, A1] at hn_eq hdef1 hdef2
    rw [hM] at hn_eq hdef1 hdef2; rw [hSM] at hsig_eq hdef1 hdef2
    rw [hsig_eq] at hnd3 hnd5 hsig_eq_2n; rw [hn_eq] at hn_lt hsig_eq_2n
    exact partB_dispatch (by norm_num [SM_3_1_1]) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hp1_lo hp1_hi hp12 hp23
      hdef1 hdef2 hnd3 hnd5 hDelta_2_14 hsig_eq_2n hn_lt (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

end Erdos470Cutoff75H2_61_67_73

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p7, e7⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p61, ea⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p67, eb⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p73, ec⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  cases hxs with | cons hx3 h1 =>
  cases h1 with | cons hx5 h2 =>
  cases h2 with | cons hx7 h3 =>
  cases h3 with | cons hx61 h4 =>
  cases h4 with | cons hx67 h5 =>
  cases h5 with | cons hx73 _ =>
  rcases hx3 with ⟨_, rfl, _, h3e⟩; have h3e' : e3 = 1 := (h3e rfl).symm; subst h3e'
  rcases hx5 with ⟨_, rfl, _, h5e⟩; have h5e' : e5 = 2 := (h5e rfl).symm; subst h5e'
  rcases hx7 with ⟨_, rfl, _, h7e⟩; have h7e' : e7 = 1 := (h7e rfl).symm; subst h7e'
  rcases hx61 with ⟨_, rfl, ha, _⟩
  rcases hx67 with ⟨_, rfl, hb, _⟩
  rcases hx73 with ⟨_, rfl, hc, _⟩
  dsimp only at ha hb hc
  rcases ys with _ | ⟨⟨y1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y3, a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3, hodd3, ha3, _⟩
  have hn_eq : n = 525 * 61 ^ ea * 67 ^ eb * 73 ^ ec * y1 ^ a1 * y2 ^ a2 * y3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  exact Erdos470Cutoff75H2_61_67_73.main_contra ha hb hc ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
    hp1_lo hp12 hp23 hn_eq hn_lt hw hdef
