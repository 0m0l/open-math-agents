import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-!
# Cutoff-45 Closure for `[(3,3,true),(7,1,false),(19,1,false),(29,1,false),(31,1,false),(43,1,false)]` + 3 Primes (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1`:
`closes [(3, 3, true), (7, 1, false), (19, 1, false), (29, 1, false), (31, 1, false), (43, 1, false)] 45 3 (10 ^ 21)`.

## Proof structure
1. **Part A (`47 ≤ p1`, `Δ = σ(n) - 2n ∈ {2, 6, 14, 18}`, `27, 21, 19, 29, 31, 43 ∤ σ(n)`, 100% symbolic):**
   - Primality excludes `45 = 9 * 5`, giving `47 ≤ p1`, `49 ≤ p2`, `51 ≤ p3`.
   - Eight small divisors of `104139 = 27 * 7 * 19 * 29` (`seed8List = [1, 3, 7, 9, 19, 21, 27, 29]`)
     cover `[0, 97] \ {2, 5, 6, 14, 15, 18}` (`seed8_goodCov`), and 23 greedy proper-divisor insertions
     extend this to `GoodCov (104139).divisors 87842` (`base104139_goodCov`).
   - Lifting uniformly across `31^d`, `43^e` (`U_pref = 87842 * 31 * 43 = 117093386`), then
     `7^(a - 1)` (via window `[27, 33]` in `27 * 19 * 29 = 14877`),
     `19^(b - 1)` (via window `[27, 45]` in `27 * 7 * 29 = 5481`),
     `29^(c - 1)` (via window `[46, 74]` in `27 * 7 * 19 = 3591`),
     and `p1^a1`, `p2^a2`, `p3^a3` (`p1 ≤ 20000`, `p2 ≤ 400000`, `p3 ≤ 3200000000`) yields
     `GoodCov n.divisors U` with `104139 * U = 87842 * n`.
   - Deficiency of `n / p3^a3` with `51 ≤ p3` gives `25 * Δ < n`, hence `Δ ≤ U` and `Δ < n`, so
     `n.Weird` forces `isGap Δ = true`, i.e., `Δ ∈ {2, 5, 6, 14, 15, 18}`.
   - `4 ∣ 40 = σ(27) ∣ σ(n)` and `Odd n` force `Δ % 4 = 2`, leaving `Δ ∈ {2, 6, 14, 18}`.
   - Since `27 ∣ n`, `21 ∣ n`, and `q ∣ n` for `q ∈ {19, 29, 31, 43}`, `σ(n) = 2n + Δ` forces
     `27, 21, 19, 29, 31, 43 ∤ σ(n)`.
2. **Part B (Nested prefix loops + blocked odd `p1`/`p2` iteration + 22 balanced `decide +kernel` shards):**
   - Proper-divisor deficiency forces `SM / (2*M - SM) + 1 ≤ p1`, and 3-tail abundance forces
     `2 * M * (p1 - 1) * (p1 + 1) * (p1 + 3) < SM * p1 * (p1 + 2) * (p1 + 4)`.
   - Two-level blocked odd iteration `checkP1Blocks` (`20 × 16`) / `checkP2Blocks` (`96 × 64`,
     filtered by `notDiv23`) paired with `checkA3Loop` (`D2 ∣ (S2 - Δ)` and `notDiv23 p3` for `a3 = 1`,
     `p3 = S2 / D2 + 1` for `a3 ≥ 2`, `Δ ∈ {2, 6, 14, 18}`) closes all prefixes (`42,478` total odd `p2` steps)
     across 22 balanced pure `decide +kernel` shards (`≤ 3,153` odd `p2` steps each).

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining reduction `parent 8de1ecc6dadd6d467a050b67046cb0125e346a44` (revision `f36d127198e8a275491364639c32efa3877da749`).
- Adapts the `GoodCov` greedy-chain lifting, cofactor windows, and `checkP2Blocks` / `checkA3Loop` machinery from
  `@bdolan02`'s accepted cutoff-69 `H1` (`82,593` base) and Neon 4 cutoff-69 `H2` (`3,591` base) closures.
- Proof formalization of `H1`: `@bdolan02`.
-/

namespace Erdos470Cutoff45H1_27_7_19_29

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

/- ### Part 2: `GoodCov` over `[0, U] \ {2, 5, 6, 14, 15, 18}` from `104139 = 27 * 7 * 19 * 29` and lifting -/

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

private def seed8List : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
private def extra23List : List ℕ :=
  [57, 63, 87, 133, 171, 189, 203, 261, 399, 513, 551, 609, 783,
   1197, 1653, 1827, 3591, 3857, 4959, 5481, 11571, 14877, 34713]

private lemma seed8_goodCov : GoodCov seed8List.toFinset 97 := by
  have hchk : (List.range 98).all (fun s => isGap s || canMake seed8List s) = true := by
    decide +kernel
  have hnd : seed8List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 98 := List.mem_range.mpr (by omega)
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


private lemma base104139_goodCov : GoodCov (104139 : ℕ).divisors 87842 := by
  have hchk : checkInsertChain 97 extra23List = true := by decide
  have hnd : extra23List.Nodup := by decide
  have hdisj : ∀ d ∈ extra23List, d ∉ seed8List.toFinset := by decide
  have hsum : 97 + extra23List.sum = 87842 := by decide
  have hcov := goodCov_chain seed8_goodCov hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed8List.toFinset ∪ extra23List.toFinset ⊆ (104139 : ℕ).divisors := by
    have hall : (seed8List ++ extra23List).all (fun d => decide (104139 % d = 0 ∧ d ≠ 0)) = true := by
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

private def win7List : List ℕ := [1, 3, 9, 19, 27, 29]
private def win19List : List ℕ := [1, 3, 7, 9, 21, 27, 29]
private def win29List : List ℕ := [1, 3, 7, 9, 19, 21, 27, 57, 63]

private lemma win7_cop : ∀ t, 27 ≤ t → t < 27 + 7 → HasSum (14877 : ℕ).divisors t := by
  have hchk : (List.range 7).all (fun k => canMake win7List (27 + k)) = true := by decide +kernel
  have hnd : win7List.Nodup := by decide
  have hsub : win7List.toFinset ⊆ (14877 : ℕ).divisors := by
    have hall : win7List.all (fun d => decide (14877 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t ht1 ht2
  have hmem : t - 27 ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hmk : canMake win7List t = true := by
    have h1 := List.all_eq_true.mp hchk (t - 27) hmem
    simpa [Nat.add_sub_cancel' ht1] using h1
  rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma win19_cop : ∀ t, 27 ≤ t → t < 27 + 19 → HasSum (5481 : ℕ).divisors t := by
  have hchk : (List.range 19).all (fun k => canMake win19List (27 + k)) = true := by decide +kernel
  have hnd : win19List.Nodup := by decide
  have hsub : win19List.toFinset ⊆ (5481 : ℕ).divisors := by
    have hall : win19List.all (fun d => decide (5481 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t ht1 ht2
  have hmem : t - 27 ∈ List.range 19 := List.mem_range.mpr (by omega)
  have hmk : canMake win19List t = true := by
    have h1 := List.all_eq_true.mp hchk (t - 27) hmem
    simpa [Nat.add_sub_cancel' ht1] using h1
  rcases canMake_sound hnd hmk with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private lemma win29_cop : ∀ t, 46 ≤ t → t < 46 + 29 → HasSum (3591 : ℕ).divisors t := by
  have hchk : (List.range 29).all (fun k => canMake win29List (46 + k)) = true := by decide +kernel
  have hnd : win29List.Nodup := by decide
  have hsub : win29List.toFinset ⊆ (3591 : ℕ).divisors := by
    have hall : win29List.all (fun d => decide (3591 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t ht1 ht2
  have hmem : t - 46 ∈ List.range 29 := List.mem_range.mpr (by omega)
  have hmk : canMake win29List t = true := by
    have h1 := List.all_eq_true.mp hchk (t - 46) hmem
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


/- ### Part 3: Part A — Symbolic reduction to `47 ≤ p1`, `Δ ∈ {2, 6, 14, 18}`, and modular exclusions -/

private lemma p1_ge_47 {p1 : ℕ} (hp1 : p1.Prime) (hodd1 : Odd p1) (hp1_45 : 45 ≤ p1) :
    47 ≤ p1 := by
  have hne : p1 ≠ 45 := by intro h; subst h; norm_num at hp1
  rcases hodd1 with ⟨k, hk⟩
  omega

private lemma not_dvd_prefix_104139 {p a b c d e : ℕ} (hp : p.Prime) (hlo : 47 ≤ p) :
    ¬ p ∣ 27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e := by
  intro hd
  rcases hp.dvd_mul.mp hd with h1 | h43
  · rcases hp.dvd_mul.mp h1 with h2 | h31
    · rcases hp.dvd_mul.mp h2 with h3 | h29
      · rcases hp.dvd_mul.mp h3 with h4 | h19
        · rcases hp.dvd_mul.mp h4 with h27 | h7
          · have := Nat.le_of_dvd (by norm_num) h27; omega
          · have := hp.dvd_of_dvd_pow h7; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := hp.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := hp.dvd_of_dvd_pow h29; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp.dvd_of_dvd_pow h31; have := Nat.le_of_dvd (by norm_num) this; omega
  · have := hp.dvd_of_dvd_pow h43; have := Nat.le_of_dvd (by norm_num) this; omega

private lemma partA_goodCov
    {a b c d e a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) :
    ∃ U, GoodCov n.divisors U ∧ 104139 * U = 87842 * n := by
  set ka := a - 1
  set kb := b - 1
  set kc := c - 1
  have hbase_eq : 27 * 7 ^ a * 19 ^ b * 29 ^ c = 104139 * 7 ^ ka * 19 ^ kb * 29 ^ kc := by
    have ha' : a = 1 + ka := by omega
    have hb' : b = 1 + kb := by omega
    have hc' : c = 1 + kc := by omega
    rw [ha', hb', hc', pow_add, pow_add, pow_add, pow_one, pow_one, pow_one]; ring
  have hn_reord : n = 104139 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb * 29 ^ kc * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    rw [hn_eq, hbase_eq]; ring
  have h7p : Nat.Prime 7 := by norm_num
  have h19p : Nat.Prime 19 := by norm_num
  have h29p : Nat.Prime 29 := by norm_num
  have h31p : Nat.Prime 31 := by norm_num
  have h43p : Nat.Prime 43 := by norm_num
  have hpowd : 31 ≤ 31 ^ d := base_le_pow (by norm_num) hd
  have hpowe : 43 ≤ 43 ^ e := base_le_pow (by norm_num) he
  have hpowka : 1 ≤ 7 ^ ka := Nat.one_le_pow ka 7 (by norm_num)
  have hpowkb : 1 ≤ 19 ^ kb := Nat.one_le_pow kb 19 (by norm_num)
  have hpowkc : 1 ≤ 29 ^ kc := Nat.one_le_pow kc 29 (by norm_num)
  have hpow1 : 47 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (by omega) ha1)
  have hpow2 : 49 ≤ p2 ^ a2 := le_trans (by omega) (base_le_pow (by omega) ha2)
  have hpow3 : p3 ≤ p3 ^ a3 := base_le_pow (by omega) ha3
  have hp1_hi : p1 ≤ 20000 := by
    by_contra hgt
    have h1 : 20001 ≤ p1 := by omega
    have h2 : 20003 ≤ p2 := by omega
    have h3 : 20005 ≤ p3 := by omega
    have hmul : 104139 * 31 * 43 * 1 * 1 * 1 * 20001 * 20003 * 20005 ≤ n := by
      rw [hn_reord]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpowd)
        hpowe) hpowka) hpowkb) hpowkc) (le_trans h1 (base_le_pow (by omega) ha1)))
        (le_trans h2 (base_le_pow (by omega) ha2))) (le_trans h3 hpow3)
    have hbig : LIMIT ≤ 104139 * 31 * 43 * 1 * 1 * 1 * 20001 * 20003 * 20005 := by norm_num [LIMIT]
    omega
  have hp2_hi : p2 ≤ 400000 := by
    by_contra hgt
    have h2 : 400001 ≤ p2 := by omega
    have h3 : 400003 ≤ p3 := by omega
    have hmul : 104139 * 31 * 43 * 1 * 1 * 1 * 47 * 400001 * 400003 ≤ n := by
      rw [hn_reord]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpowd)
        hpowe) hpowka) hpowkb) hpowkc) hpow1)
        (le_trans h2 (base_le_pow (by omega) ha2))) (le_trans h3 hpow3)
    have hbig : LIMIT ≤ 104139 * 31 * 43 * 1 * 1 * 1 * 47 * 400001 * 400003 := by norm_num [LIMIT]
    omega
  have hp3_hi : p3 ≤ 3200000000 := by
    by_contra hgt
    have h3 : 3200000001 ≤ p3 := by omega
    have hmul : 104139 * 31 * 43 * 1 * 1 * 1 * 47 * 49 * 3200000001 ≤ n := by
      rw [hn_reord]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpowd)
        hpowe) hpowka) hpowkb) hpowkc) hpow1) hpow2) (le_trans h3 hpow3)
    have hbig : LIMIT ≤ 104139 * 31 * 43 * 1 * 1 * 1 * 47 * 49 * 3200000001 := by norm_num [LIMIT]
    omega
  have hnd31 : ¬ 31 ∣ 104139 := by decide
  have hc1 := goodCov_mul_prime_pow (by norm_num) h31p hnd31 base104139_goodCov (by norm_num) d
  have hm1_pos : 0 < 104139 * 31 ^ d := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  have hU1_ge : 87842 * 31 ≤ 87842 * 31 ^ d := Nat.mul_le_mul_left _ hpowd
  have hnd43 : ¬ 43 ∣ 104139 * 31 ^ d := by
    intro h
    rcases h43p.dvd_mul.mp h with h1 | h2
    · exact absurd h1 (by decide)
    · have := h43p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hc2 := goodCov_mul_prime_pow hm1_pos h43p hnd43 hc1 (by omega) e
  have hm2_pos : 0 < 104139 * 31 ^ d * 43 ^ e := Nat.mul_pos hm1_pos (Nat.pow_pos (by norm_num))
  have hU2_ge : 87842 * 31 * 43 ≤ 87842 * 31 ^ d * 43 ^ e := Nat.mul_le_mul hU1_ge hpowe
  have hdvd_14877 : 14877 ∣ 104139 * 31 ^ d * 43 ^ e := ⟨7 * 31 ^ d * 43 ^ e, by ring⟩
  have hc3 := goodCov_mul_div_prime_pow hm2_pos h7p hdvd_14877 (by decide : ¬ 7 ∣ 14877)
    hc2 win7_cop (by omega) ka
  have hm3_pos : 0 < 104139 * 31 ^ d * 43 ^ e * 7 ^ ka :=
    Nat.mul_pos hm2_pos (Nat.pow_pos (by norm_num))
  have hU3_ge : 87842 * 31 * 43 ≤ 87842 * 31 ^ d * 43 ^ e * 7 ^ ka :=
    le_trans hU2_ge (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))
  have hdvd_5481 : 5481 ∣ 104139 * 31 ^ d * 43 ^ e * 7 ^ ka :=
    ⟨19 * 31 ^ d * 43 ^ e * 7 ^ ka, by ring⟩
  have hc4 := goodCov_mul_div_prime_pow hm3_pos h19p hdvd_5481 (by decide : ¬ 19 ∣ 5481)
    hc3 win19_cop (by omega) kb
  have hm4_pos : 0 < 104139 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb :=
    Nat.mul_pos hm3_pos (Nat.pow_pos (by norm_num))
  have hU4_ge : 87842 * 31 * 43 ≤ 87842 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb :=
    le_trans hU3_ge (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))
  have hdvd_3591 : 3591 ∣ 104139 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb :=
    ⟨29 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb, by ring⟩
  have hc5 := goodCov_mul_div_prime_pow hm4_pos h29p hdvd_3591 (by decide : ¬ 29 ∣ 3591)
    hc4 win29_cop (by omega) kc
  have hm5_pos : 0 < 104139 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb * 29 ^ kc :=
    Nat.mul_pos hm4_pos (Nat.pow_pos (by norm_num))
  have hU5_ge : 87842 * 31 * 43 ≤ 87842 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb * 29 ^ kc :=
    le_trans hU4_ge (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))
  have hpref_eq : 104139 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb * 29 ^ kc =
      27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e := by
    rw [hbase_eq]; ring
  have hnd_p1 : ¬ p1 ∣ 104139 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb * 29 ^ kc := by
    rw [hpref_eq]; exact not_dvd_prefix_104139 hp1 hp1_lo
  have hc6 := goodCov_mul_prime_pow hm5_pos hp1 hnd_p1 hc5 (by omega) a1
  have hm6_pos : 0 < 104139 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb * 29 ^ kc * p1 ^ a1 :=
    Nat.mul_pos hm5_pos (Nat.pow_pos hp1.pos)
  have hU6_ge : 87842 * 31 * 43 * 47 ≤
      87842 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb * 29 ^ kc * p1 ^ a1 :=
    Nat.mul_le_mul hU5_ge hpow1
  have hnd_p2 : ¬ p2 ∣ 104139 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb * 29 ^ kc * p1 ^ a1 := by
    intro hd'
    rcases hp2.dvd_mul.mp hd' with h1 | h2
    · rw [hpref_eq] at h1; exact not_dvd_prefix_104139 hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hc7 := goodCov_mul_prime_pow hm6_pos hp2 hnd_p2 hc6 (by omega) a2
  have hm7_pos : 0 < 104139 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb * 29 ^ kc * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_pos hm6_pos (Nat.pow_pos hp2.pos)
  have hU7_ge : 87842 * 31 * 43 * 47 * 49 ≤
      87842 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb * 29 ^ kc * p1 ^ a1 * p2 ^ a2 :=
    Nat.mul_le_mul hU6_ge hpow2
  have hnd_p3 : ¬ p3 ∣ 104139 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb * 29 ^ kc * p1 ^ a1 * p2 ^ a2 := by
    intro hd'
    rcases hp3.dvd_mul.mp hd' with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · rw [hpref_eq] at h1'; exact not_dvd_prefix_104139 hp3 (by omega) h1'
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hc8 := goodCov_mul_prime_pow hm7_pos hp3 hnd_p3 hc7 (by omega) a3
  refine ⟨87842 * 31 ^ d * 43 ^ e * 7 ^ ka * 19 ^ kb * 29 ^ kc * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, ?_, ?_⟩
  · simpa [hn_reord] using hc8
  · rw [hn_reord]; ring

private lemma delta_le_U_of_bounds {s n U : ℕ}
    (hab : 2 * n < s) (hmul : s * 50 < 2 * 51 * n) (hUeq : 104139 * U = 87842 * n) :
    s - 2 * n ≤ U ∧ s - 2 * n < n := by
  have h1 : 25 * (s - 2 * n) < n := by clear hUeq; omega
  have h2 : 104139 * (s - 2 * n) ≤ 104139 * U := by
    have ha : 104139 * (s - 2 * n) ≤ (87842 * 25) * (s - 2 * n) :=
      Nat.mul_le_mul_right _ (by norm_num)
    have hb : (87842 * 25) * (s - 2 * n) = 87842 * (25 * (s - 2 * n)) := by ring
    have hc : 87842 * (25 * (s - 2 * n)) ≤ 87842 * n :=
      Nat.mul_le_mul_left 87842 (Nat.le_of_lt h1)
    rw [hUeq]; exact le_trans ha (by rw [hb]; exact hc)
  have hlt : s - 2 * n < n := by clear hUeq h2; omega
  exact ⟨Nat.le_of_mul_le_mul_left h2 (by norm_num), hlt⟩

private lemma mod4_of_sub_two_mul {s n : ℕ} (hab : 2 * n < s) (h4 : 4 ∣ s) (hodd : Odd n) :
    (s - 2 * n) % 4 = 2 := by
  rcases h4 with ⟨q, hq⟩
  rcases hodd with ⟨m, hm⟩
  omega

private lemma gap_mod4_eq_two {Δ : ℕ} (hgap : isGap Δ = true) (hmod4 : Δ % 4 = 2) :
    Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with ((((h | h) | h) | h) | h) | h <;> omega

private lemma partA_delta_2_6_14_18
    {a b c d e a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ x ∈ n.divisors, x =
      40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT) (hn_pos : 0 < n) (hab : 2 * n < ∑ x ∈ n.divisors, x)
    (hnp : ¬ n.Pseudoperfect)
    (hdefA : 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e *
        sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2)) :
    (∑ x ∈ n.divisors, x) - 2 * n = 2 ∨ (∑ x ∈ n.divisors, x) - 2 * n = 6 ∨
    (∑ x ∈ n.divisors, x) - 2 * n = 14 ∨ (∑ x ∈ n.divisors, x) - 2 * n = 18 := by
  rcases partA_goodCov ha hb hc hd he ha1 ha2 ha3 hp1 hp2 hp3 hp1_lo hp12 hp23 hn_eq hn_lt with
    ⟨U, hUcov, hUeq⟩
  have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := 51) (by omega) (by omega) a3
  have hmul : (∑ x ∈ n.divisors, x) * 50 < 2 * 51 * n := by
    have hlhs : (∑ x ∈ n.divisors, x) * 50 =
        (40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e *
          sigmaPE p1 a1 * sigmaPE p2 a2) * (sigmaPE p3 a3 * 50) := by
      rw [hsig_eq]; ring
    have hrhs : 2 * 51 * n =
        (2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2)) *
          (51 * p3 ^ a3) := by
      rw [hn_eq]; ring
    rw [hlhs, hrhs]
    exact Nat.mul_lt_mul'' hdefA hr3
  obtain ⟨hDelta_le_U, hDelta_lt_n⟩ := delta_le_U_of_bounds hab hmul hUeq
  have hgap : isGap ((∑ x ∈ n.divisors, x) - 2 * n) = true := by
    by_contra hfalse
    have hgf : isGap ((∑ x ∈ n.divisors, x) - 2 * n) = false := by
      cases h : isGap ((∑ x ∈ n.divisors, x) - 2 * n) <;> simp_all
    rcases hUcov ((∑ x ∈ n.divisors, x) - 2 * n) hDelta_le_U hgf with ⟨S, hSsub, hSsum⟩
    have hSprop : S ⊆ n.properDivisors :=
      subset_properDivisors_of_sum_lt hSsub (hSsum.symm ▸ hDelta_lt_n)
    exact hnp (pseudoperfect_of_sub_eq hn_pos hab hSprop hSsum)
  have h4_sig : 4 ∣ ∑ x ∈ n.divisors, x := by
    rw [hsig_eq]
    exact ⟨10 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hn_odd : Odd n := by
    rw [hn_eq]
    have ho27 : Odd 27 := ⟨13, by norm_num⟩
    have ho7 : Odd 7 := ⟨3, by norm_num⟩
    have ho19 : Odd 19 := ⟨9, by norm_num⟩
    have ho29 : Odd 29 := ⟨14, by norm_num⟩
    have ho31 : Odd 31 := ⟨15, by norm_num⟩
    have ho43 : Odd 43 := ⟨21, by norm_num⟩
    exact (((((((ho27.mul (Odd.pow ho7)).mul (Odd.pow ho19)).mul (Odd.pow ho29)).mul
      (Odd.pow ho31)).mul (Odd.pow ho43)).mul
      (Odd.pow hodd1)).mul (Odd.pow hodd2)).mul (Odd.pow hodd3)
  exact gap_mod4_eq_two hgap (mod4_of_sub_two_mul hab h4_sig hn_odd)


private lemma not_dvd_of_delta_set {s n Δ m : ℕ}
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (heq : s = 2 * n + Δ) (hmn : m ∣ n) (hndΔ : ¬ m ∣ Δ) :
    ¬ m ∣ s := by
  rcases hmn with ⟨q, hq⟩
  intro ⟨r, hr⟩
  apply hndΔ
  have h1 : m * r = m * (2 * q) + Δ := by
    have : 2 * (m * q) = m * (2 * q) := by ring
    omega
  refine ⟨r - 2 * q, ?_⟩
  have hle : m * (2 * q) ≤ m * r := by omega
  have hle' : 2 * q ≤ r := by
    rcases hΔ with rfl | rfl | rfl | rfl <;> nlinarith
  rw [Nat.mul_sub_left_distrib]
  omega

/- ### Part 4: Part B — Nested prefix loops, blocked odd `p1`/`p2` iteration, and 17 `decide +kernel` shards -/

private lemma p_ge_of_deficient
    {A S p e : ℕ}
    (hp_pos : 0 < p) (he : 1 ≤ e) (hdef0 : S < 2 * A)
    (hdef1 : S * sigmaPE p e < 2 * (A * p ^ e)) :
    S / (2 * A - S) + 1 ≤ p := by
  set D := 2 * A - S
  have hD_pos : 0 < D := by omega
  have hpow_pos : 0 < p ^ (e - 1) := Nat.pow_pos hp_pos
  have h1 : S * ((p + 1) * p ^ (e - 1)) ≤ S * sigmaPE p e :=
    Nat.mul_le_mul_left S (add_one_mul_pow_le_sigmaPE he)
  have h2 : p ^ e = p * p ^ (e - 1) := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h3 : (S * (p + 1)) * p ^ (e - 1) < (2 * A * p) * p ^ (e - 1) := by
    have hl : (S * (p + 1)) * p ^ (e - 1) = S * ((p + 1) * p ^ (e - 1)) := by ring
    have hr : (2 * A * p) * p ^ (e - 1) = 2 * (A * p ^ e) := by rw [h2]; ring
    omega
  have h4 : S * (p + 1) < 2 * A * p := Nat.lt_of_mul_lt_mul_right h3
  have h5 : S < D * p := by
    have hsplit : 2 * A = D + S := by omega
    rw [hsplit] at h4
    nlinarith
  have hdm : D * (S / D) + S % D = S := Nat.div_add_mod S D
  by_contra hlt
  have hmul : D * p ≤ D * (S / D) := Nat.mul_le_mul_left D (by omega)
  omega

private lemma p1_stop_3_contra
    {M SM p1 p2 p3 a1 a2 a3 c : ℕ}
    (hc : 2 ≤ c) (hc1 : c ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hstop : LIMIT ≤ M * c * (c + 2) * (c + 4) ∨
      SM * (c * (c + 2) * (c + 4)) ≤ 2 * M * ((c - 1) * (c + 1) * (c + 3))) :
    False := by
  rcases hstop with hlim | habc
  · have hmul : M * c * (c + 2) * (c + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (le_trans hc1 (base_le_pow (by omega) ha1)))
        (le_trans (by omega) (base_le_pow (by omega) ha2)))
        (le_trans (by omega) (base_le_pow (by omega) ha3))
    omega
  · have hr1 := sigmaPE_ratio_lt_of_ge (p := p1) (c := c) (by omega) hc1 a1
    have hr2 := sigmaPE_ratio_lt_of_ge (p := p2) (c := c + 2) (by omega) (by omega) a2
    have hr3 := sigmaPE_ratio_lt_of_ge (p := p3) (c := c + 4) (by omega) (by omega) a3
    have hm := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hr1 hr2) hr3
    have hSM_pos : 0 < SM := by
      by_contra h0
      have : SM = 0 := by omega
      rw [this] at hab; simp at hab
    have hK_pos : 0 < (c - 1) * (c + 1) * (c + 3) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    set Q := p1 ^ a1 * p2 ^ a2 * p3 ^ a3
    have h1 : 2 * (M * Q) * ((c - 1) * (c + 1) * (c + 3)) <
        SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((c - 1) * (c + 1) * (c + 3)) := by
      have : M * Q = M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by dsimp only [Q]; ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_right hab hK_pos
    have h2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((c - 1) * (c + 1) * (c + 3)) <
        SM * (c * (c + 2) * (c + 4)) * Q := by
      have hl : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((c - 1) * (c + 1) * (c + 3)) =
          SM * (sigmaPE p1 a1 * (c - 1) * (sigmaPE p2 a2 * (c + 1)) * (sigmaPE p3 a3 * (c + 3))) := by
        ring
      have hr : SM * (c * (c + 2) * (c + 4)) * Q =
          SM * (c * p1 ^ a1 * ((c + 2) * p2 ^ a2) * ((c + 4) * p3 ^ a3)) := by
        dsimp only [Q]; ring
      rw [hl, hr]
      exact Nat.mul_lt_mul_of_pos_left hm hSM_pos
    have h3 : SM * (c * (c + 2) * (c + 4)) * Q ≤
        2 * (M * Q) * ((c - 1) * (c + 1) * (c + 3)) := by
      have hr : 2 * (M * Q) * ((c - 1) * (c + 1) * (c + 3)) =
          2 * M * ((c - 1) * (c + 1) * (c + 3)) * Q := by ring
      rw [hr]
      exact Nat.mul_le_mul_right Q habc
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

private lemma notDiv23_of_prime {p : ℕ} (hp : p.Prime) (hlo : 47 ≤ p) :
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
  if S2 ≤ delta || (S2 - delta) % D2 != 0 then true
  else
    let p3 := (S2 - delta) / D2
    !(p2 < p3 && A2 * p3 < LIMIT && notDiv23 p3)

private def checkA3Loop (A2 S2 D2 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a3 => decide (LIMIT ≤ A2 * (p2 + 2) ^ a3)
  | fuel + 1, a3 =>
    if LIMIT ≤ A2 * (p2 + 2) ^ a3 then true
    else
      let okThis :=
        if a3 == 1 then
          if S2 ≤ D2 * (p2 + 2) then true
          else checkDelta1 A2 S2 D2 p2 2 && checkDelta1 A2 S2 D2 p2 6 &&
               checkDelta1 A2 S2 D2 p2 14 && checkDelta1 A2 S2 D2 p2 18
        else
          if S2 ≤ D2 * (p2 + 1) then true
          else
            let p3 := S2 / D2 + 1
            let pa := p3 ^ a3
            let rhs := S2 * sigmaPE p3 (a3 - 1)
            !(p2 < p3 && A2 * pa < LIMIT &&
              (D2 * pa + 2 == rhs || D2 * pa + 6 == rhs || D2 * pa + 14 == rhs || D2 * pa + 18 == rhs))
      okThis && checkA3Loop A2 S2 D2 p2 fuel (a3 + 1)

private def checkA2Loop (A1 S1 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, a2 => decide (LIMIT ≤ A1 * p2 ^ a2 * (p2 + 2))
  | fuel + 1, a2 =>
    let A2 := A1 * p2 ^ a2
    if LIMIT ≤ A2 * (p2 + 2) then true
    else
      let S2 := S1 * sigmaPE p2 a2
      let okThis :=
        if S2 % 27 == 0 || S2 % 21 == 0 || 2 * A2 ≤ S2 then true
        else
          let D2 := 2 * A2 - S2
          checkA3Loop A2 S2 D2 p2 6 1
      okThis && checkA2Loop A1 S1 p2 fuel (a2 + 1)

private def checkP2Block (A1 S1 p2Cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, p2 =>
    if p2Cap < p2 || LIMIT ≤ A1 * p2 * (p2 + 2) then true
    else
      let okThis := if notDiv23 p2 then checkA2Loop A1 S1 p2 6 1 else true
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
        if S1 % 27 == 0 || S1 % 21 == 0 || 2 * A1 ≤ S1 then true
        else
          let D1 := 2 * A1 - S1
          let p2Cap := 2 * S1 / D1 + 1
          let lo0 := max (p1 + 2) (S1 / D1 + 1)
          let p2Lo := if lo0 % 2 == 1 then lo0 else lo0 + 1
          checkP2Blocks A1 S1 p2Cap 96 p2Lo
      okThis && checkA1Loop M SM p1 fuel (a1 + 1)

private def checkP1List (M SM : ℕ) (c1 : List ℕ) : Bool :=
  c1.all (fun p1 => checkA1Loop M SM p1 6 1)

private def p1Stop (M SM p1 : ℕ) : Bool :=
  decide (LIMIT ≤ M * p1 * (p1 + 2) * (p1 + 4)) ||
  decide (SM * (p1 * (p1 + 2) * (p1 + 4)) ≤ 2 * M * ((p1 - 1) * (p1 + 1) * (p1 + 3)))

private def checkP1Block (M SM : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, p1 =>
    if p1Stop M SM p1 then true
    else
      let okThis := if notDiv23 p1 then checkA1Loop M SM p1 6 1 else true
      okThis && checkP1Block M SM fuel (p1 + 2)

private def checkP1Blocks (M SM : ℕ) : ℕ → ℕ → Bool
  | 0, p1 => p1Stop M SM p1
  | blocks + 1, p1 =>
    if p1Stop M SM p1 then true
    else checkP1Block M SM 16 p1 && checkP1Blocks M SM blocks (p1 + 32)

private def checkPrefix (M SM : ℕ) : Bool :=
  if LIMIT ≤ M * 47 * 49 * 51 then true
  else if SM % 27 == 0 || SM % 21 == 0 || SM % 19 == 0 || SM % 29 == 0 ||
          SM % 31 == 0 || SM % 43 == 0 || 2 * M ≤ SM then true
  else
    let D0 := 2 * M - SM
    let lo0 := max 47 (SM / D0 + 1)
    let p1Lo := if lo0 % 2 == 1 then lo0 else lo0 + 1
    checkP1Blocks M SM 20 p1Lo

private def checkExpE (mD sD : ℕ) : ℕ → ℕ → Bool
  | 0, e => decide (LIMIT ≤ mD * 43 ^ e * 47 * 49 * 51)
  | fuel + 1, e =>
    let M := mD * 43 ^ e
    if LIMIT ≤ M * 47 * 49 * 51 then true
    else checkPrefix M (sD * sigmaPE 43 e) && checkExpE mD sD fuel (e + 1)

private def checkExpD (mC sC : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (LIMIT ≤ mC * 31 ^ d * 43 * 47 * 49 * 51)
  | fuel + 1, d =>
    let mD := mC * 31 ^ d
    if LIMIT ≤ mD * 43 * 47 * 49 * 51 then true
    else checkExpE mD (sC * sigmaPE 31 d) 6 1 && checkExpD mC sC fuel (d + 1)

private def checkExpC (mB sB : ℕ) : ℕ → ℕ → Bool
  | 0, c => decide (LIMIT ≤ mB * 29 ^ c * 31 * 43 * 47 * 49 * 51)
  | fuel + 1, c =>
    let mC := mB * 29 ^ c
    if LIMIT ≤ mC * 31 * 43 * 47 * 49 * 51 then true
    else checkExpD mC (sB * sigmaPE 29 c) 7 1 && checkExpC mB sB fuel (c + 1)

private def checkExpB (mA sA : ℕ) : ℕ → ℕ → Bool
  | 0, b => decide (LIMIT ≤ mA * 19 ^ b * 29 * 31 * 43 * 47 * 49 * 51)
  | fuel + 1, b =>
    let mB := mA * 19 ^ b
    if LIMIT ≤ mB * 29 * 31 * 43 * 47 * 49 * 51 then true
    else checkExpC mB (sA * sigmaPE 19 b) 7 1 && checkExpB mA sA fuel (b + 1)

private def checkExpA : ℕ → ℕ → Bool
  | 0, a => decide (LIMIT ≤ 27 * 7 ^ a * 19 * 29 * 31 * 43 * 47 * 49 * 51)
  | fuel + 1, a =>
    let mA := 27 * 7 ^ a
    if LIMIT ≤ mA * 19 * 29 * 31 * 43 * 47 * 49 * 51 then true
    else checkExpB mA (40 * sigmaPE 7 a) 8 1 && checkExpA fuel (a + 1)

private lemma checkDelta1_sound
    {A2 S2 D2 p2 p3 delta : ℕ}
    (hD2 : 0 < D2) (hp23 : p2 + 2 ≤ p3) (hdelta : delta < S2)
    (hmain : D2 * p3 = S2 - delta) (hlt : A2 * p3 < LIMIT) (hnd3 : notDiv23 p3 = true)
    (hchk : checkDelta1 A2 S2 D2 p2 delta = true) :
    False := by
  unfold checkDelta1 at hchk
  have hmod0 : (S2 - delta) % D2 = 0 := by rw [← hmain, mul_comm, Nat.mul_mod_left]
  have hnot_cond : ¬ ((decide (S2 ≤ delta) || ((S2 - delta) % D2 != 0)) = true) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    omega
  rw [if_neg hnot_cond] at hchk
  have hdiv : (S2 - delta) / D2 = p3 := by rw [← hmain, Nat.mul_div_cancel_left p3 hD2]
  dsimp only at hchk
  rw [hdiv] at hchk
  have htrue : (decide (p2 < p3) && decide (A2 * p3 < LIMIT) && notDiv23 p3) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, hlt⟩, hnd3⟩
  rw [htrue] at hchk
  simp at hchk

private lemma checkA3_sound
    {A2 S2 D2 p2 p3 a3 Δ fuel a3_lo : ℕ}
    (ha3_lo : 1 ≤ a3_lo) (ha3_ge : a3_lo ≤ a3)
    (hD2 : 0 < D2) (hD2_eq : D2 = 2 * A2 - S2) (hdef2 : S2 < 2 * A2)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hnd3 : notDiv23 p3 = true)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) (hΔ_lt : Δ < S2)
    (hsig_eq : S2 * sigmaPE p3 a3 = 2 * (A2 * p3 ^ a3) + Δ)
    (hn_lt : A2 * p3 ^ a3 < LIMIT)
    (hchk : checkA3Loop A2 S2 D2 p2 fuel a3_lo = true) :
    False := by
  induction fuel generalizing a3_lo with
  | zero =>
    simp only [checkA3Loop, decide_eq_true_eq] at hchk
    have hmul : A2 * (p2 + 2) ^ a3_lo ≤ A2 * p3 ^ a3 :=
      Nat.mul_le_mul_left A2
        (le_trans (Nat.pow_le_pow_right (by omega) ha3_ge) (Nat.pow_le_pow_left hp23 a3))
    omega
  | succ fuel ih =>
    unfold checkA3Loop at hchk
    dsimp only at hchk
    by_cases hlim : LIMIT ≤ A2 * (p2 + 2) ^ a3_lo
    · have hmul : A2 * (p2 + 2) ^ a3_lo ≤ A2 * p3 ^ a3 :=
        Nat.mul_le_mul_left A2
          (le_trans (Nat.pow_le_pow_right (by omega) ha3_ge) (Nat.pow_le_pow_left hp23 a3))
      omega
    · rw [if_neg hlim] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hok, hnext⟩
      by_cases heq : a3 = a3_lo
      · subst heq
        by_cases h1 : a3 = 1
        · subst h1
          simp only [beq_self_eq_true, ↓reduceIte] at hok
          have hmain : D2 * p3 + Δ = S2 := by
            have hsig1 : sigmaPE p3 1 = 1 + p3 := by simp [sigmaPE]
            rw [hsig1, pow_one] at hsig_eq
            have hsplit : 2 * A2 = D2 + S2 := by omega
            have hmul2 : 2 * (A2 * p3) = (D2 + S2) * p3 := by rw [← hsplit]; ring
            rw [hmul2] at hsig_eq
            nlinarith
          have hgt : D2 * (p2 + 2) < S2 := by
            have h1 : D2 * (p2 + 2) ≤ D2 * p3 := Nat.mul_le_mul_left D2 hp23
            rcases hΔ with rfl | rfl | rfl | rfl <;> omega
          rw [if_neg (by omega)] at hok
          simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨⟨hc2, hc6⟩, hc14⟩, hc18⟩
          have hlt1 : A2 * p3 < LIMIT := by simpa [pow_one] using hn_lt
          rcases hΔ with rfl | rfl | rfl | rfl
          · exact checkDelta1_sound hD2 hp23 hΔ_lt (by omega) hlt1 hnd3 hc2
          · exact checkDelta1_sound hD2 hp23 hΔ_lt (by omega) hlt1 hnd3 hc6
          · exact checkDelta1_sound hD2 hp23 hΔ_lt (by omega) hlt1 hnd3 hc14
          · exact checkDelta1_sound hD2 hp23 hΔ_lt (by omega) hlt1 hnd3 hc18
        · have hne : ¬ ((a3 == 1) = true) := by simp [h1]
          rw [if_neg hne] at hok
          have ha3_ge2 : 2 ≤ a3 := by omega
          have hmain : D2 * p3 ^ a3 + Δ = S2 * sigmaPE p3 (a3 - 1) := by
            have hsig_split : sigmaPE p3 a3 = sigmaPE p3 (a3 - 1) + p3 ^ a3 := by
              have hsub : a3 = (a3 - 1) + 1 := by omega
              conv_lhs => rw [hsub, sigmaPE]
              rw [← hsub]
            rw [hsig_split] at hsig_eq
            have hsplit : 2 * A2 = D2 + S2 := by omega
            have hmul2 : 2 * (A2 * p3 ^ a3) = (D2 + S2) * p3 ^ a3 := by rw [← hsplit]; ring
            rw [hmul2] at hsig_eq
            nlinarith
          have hp3_eq : p3 = S2 / D2 + 1 := p3_eq_div_add_one hD2 (by omega) ha3_ge2 hΔ_lt hmain
          have hgt : D2 * (p2 + 1) < S2 := by
            have hdm : D2 * (S2 / D2) + S2 % D2 = S2 := Nat.div_add_mod S2 D2
            have h1 : p2 + 1 ≤ S2 / D2 := by omega
            have h2 : D2 * (p2 + 1) ≤ D2 * (S2 / D2) := Nat.mul_le_mul_left D2 h1
            by_cases hmod0 : S2 % D2 = 0
            · have hS2_eq : S2 = D2 * (S2 / D2) := by omega
              have hne' : p2 + 1 < S2 / D2 := by
                by_contra hle'
                have hpeq : p3 = p2 + 2 := by omega
                have hdiv_eq : S2 / D2 = p2 + 1 := by omega
                have : S2 = D2 * (p2 + 1) := by rw [hS2_eq, hdiv_eq]
                have hlt_sig : sigmaPE p3 (a3 - 1) * (p3 - 1) < p3 ^ a3 := by
                  have hsub : (a3 - 1) + 1 = a3 := by omega
                  simpa [hsub] using sigmaPE_mul_pred_lt (by omega : 1 < p3) (a3 - 1)
                have hmul_l : D2 * p3 ^ a3 * (p3 - 1) < S2 * sigmaPE p3 (a3 - 1) * (p3 - 1) := by
                  have hΔ_pos : 0 < Δ := by rcases hΔ with rfl | rfl | rfl | rfl <;> omega
                  have : D2 * p3 ^ a3 < S2 * sigmaPE p3 (a3 - 1) := by omega
                  exact Nat.mul_lt_mul_of_pos_right this (by omega)
                have hmul_r : S2 * sigmaPE p3 (a3 - 1) * (p3 - 1) < S2 * p3 ^ a3 := by
                  rw [mul_assoc]
                  exact Nat.mul_lt_mul_of_pos_left hlt_sig (by omega)
                have hlt_d : D2 * (p3 - 1) < S2 := by
                  have hc : D2 * (p3 - 1) * p3 ^ a3 = D2 * p3 ^ a3 * (p3 - 1) := by ring
                  have hcomb : D2 * (p3 - 1) * p3 ^ a3 < S2 * p3 ^ a3 := by rw [hc]; exact lt_trans hmul_l hmul_r
                  exact Nat.lt_of_mul_lt_mul_right hcomb
                have : p3 - 1 = p2 + 1 := by omega
                rw [this] at hlt_d
                omega
              have : D2 * (p2 + 1) < D2 * (S2 / D2) := Nat.mul_lt_mul_of_pos_left hne' hD2
              omega
            · omega
          rw [if_neg (by omega)] at hok
          rw [← hp3_eq] at hok
          have htrue : (decide (p2 < p3) && decide (A2 * p3 ^ a3 < LIMIT) &&
              (D2 * p3 ^ a3 + 2 == S2 * sigmaPE p3 (a3 - 1) ||
               D2 * p3 ^ a3 + 6 == S2 * sigmaPE p3 (a3 - 1) ||
               D2 * p3 ^ a3 + 14 == S2 * sigmaPE p3 (a3 - 1) ||
               D2 * p3 ^ a3 + 18 == S2 * sigmaPE p3 (a3 - 1))) = true := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
            refine ⟨⟨by omega, hn_lt⟩, ?_⟩
            rcases hΔ with rfl | rfl | rfl | rfl <;> omega
          rw [htrue] at hok
          simp at hok
      · exact ih (by omega) (by omega) hnext

private lemma checkA2_sound
    {A1 S1 p2 p3 a2 a3 Δ fuel a2_lo : ℕ}
    (ha2_lo : 1 ≤ a2_lo) (ha2_ge : a2_lo ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2_lo : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hnd3 : notDiv23 p3 = true)
    (hdef2 : S1 * sigmaPE p2 a2 < 2 * (A1 * p2 ^ a2))
    (hnd27_2 : ¬ 27 ∣ S1 * sigmaPE p2 a2) (hnd21_2 : ¬ 21 ∣ S1 * sigmaPE p2 a2)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) (hΔ_lt : Δ < S1 * sigmaPE p2 a2)
    (hsig_eq : S1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (A1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : A1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkA2Loop A1 S1 p2 fuel a2_lo = true) :
    False := by
  induction fuel generalizing a2_lo with
  | zero =>
    simp only [checkA2Loop, decide_eq_true_eq] at hchk
    have hmul : A1 * p2 ^ a2_lo * (p2 + 2) ≤ A1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A1 (Nat.pow_le_pow_right (by omega) ha2_ge))
        (le_trans hp23 (base_le_pow (by omega) ha3_pos))
    omega
  | succ fuel ih =>
    unfold checkA2Loop at hchk
    dsimp only at hchk
    by_cases hlim : LIMIT ≤ A1 * p2 ^ a2_lo * (p2 + 2)
    · have hmul : A1 * p2 ^ a2_lo * (p2 + 2) ≤ A1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A1 (Nat.pow_le_pow_right (by omega) ha2_ge))
          (le_trans hp23 (base_le_pow (by omega) ha3_pos))
      omega
    · rw [if_neg hlim] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hok, hnext⟩
      by_cases heq : a2 = a2_lo
      · subst heq
        have hnot27 : (S1 * sigmaPE p2 a2) % 27 ≠ 0 := fun h => hnd27_2 (Nat.dvd_of_mod_eq_zero h)
        have hnot21 : (S1 * sigmaPE p2 a2) % 21 ≠ 0 := fun h => hnd21_2 (Nat.dvd_of_mod_eq_zero h)
        have hcond : ¬ ((S1 * sigmaPE p2 a2 % 27 == 0 || S1 * sigmaPE p2 a2 % 21 == 0 ||
            decide (2 * (A1 * p2 ^ a2) ≤ S1 * sigmaPE p2 a2)) = true) := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
          omega
        rw [if_neg hcond] at hok
        exact checkA3_sound (le_refl 1) ha3_pos (by omega) rfl hdef2 hp2_lo hp23 hnd3
          hΔ hΔ_lt hsig_eq hn_lt hok
      · exact ih (by omega) (by omega) hnext

private lemma checkP2Block_sound
    {A1 S1 p2Cap p2 fuel p2_lo : ℕ}
    (hlo : p2_lo ≤ p2) (hhi : p2 < p2_lo + 2 * fuel) (hmod : (p2 - p2_lo) % 2 = 0)
    (hcap : p2 ≤ p2Cap) (hlim : A1 * p2 * (p2 + 2) < LIMIT)
    (hnd : notDiv23 p2 = true)
    (hchk : checkP2Block A1 S1 p2Cap fuel p2_lo = true) :
    checkA2Loop A1 S1 p2 6 1 = true := by
  induction fuel generalizing p2_lo with
  | zero => omega
  | succ fuel ih =>
    unfold checkP2Block at hchk
    have hnot_stop : ¬ (decide (p2Cap < p2_lo) || decide (LIMIT ≤ A1 * p2_lo * (p2_lo + 2))) = true := by
      have hmul : A1 * p2_lo * (p2_lo + 2) ≤ A1 * p2 * (p2 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A1 hlo) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    rw [if_neg hnot_stop] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hnext⟩
    by_cases heq : p2 = p2_lo
    · subst heq
      rw [if_pos hnd] at hok
      exact hok
    · exact ih (by omega) (by omega) (by omega) hnext

private lemma checkP2Blocks_sound
    {A1 S1 p2Cap p2 blocks p2_lo : ℕ}
    (hlo : p2_lo ≤ p2) (hmod : (p2 - p2_lo) % 2 = 0)
    (hcap : p2 ≤ p2Cap) (hlim : A1 * p2 * (p2 + 2) < LIMIT)
    (hnd : notDiv23 p2 = true)
    (hchk : checkP2Blocks A1 S1 p2Cap blocks p2_lo = true) :
    checkA2Loop A1 S1 p2 6 1 = true := by
  induction blocks generalizing p2_lo with
  | zero =>
    unfold checkP2Blocks at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hmul : A1 * p2_lo * (p2_lo + 2) ≤ A1 * p2 * (p2 + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A1 hlo) (by omega)
    omega
  | succ blocks ih =>
    unfold checkP2Blocks at hchk
    have hnot_stop : ¬ (decide (p2Cap < p2_lo) || decide (LIMIT ≤ A1 * p2_lo * (p2_lo + 2))) = true := by
      have hmul : A1 * p2_lo * (p2_lo + 2) ≤ A1 * p2 * (p2 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A1 hlo) (by omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    rw [if_neg hnot_stop] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hblk, hnext⟩
    by_cases hlt : p2 < p2_lo + 128
    · exact checkP2Block_sound hlo hlt hmod hcap hlim hnd hblk
    · exact ih (by omega) (by omega) hnext

private lemma checkA1_sound
    {M SM p1 p2 p3 a1 a2 a3 Δ fuel a1_lo : ℕ}
    (ha1_lo : 1 ≤ a1_lo) (ha1_ge : a1_lo ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp2 : p2.Prime) (hodd2 : Odd p2) (hnd3 : notDiv23 p3 = true)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hdef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnd27_1 : ¬ 27 ∣ SM * sigmaPE p1 a1) (hnd21_1 : ¬ 21 ∣ SM * sigmaPE p1 a1)
    (hnd27_2 : ¬ 27 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hnd21_2 : ¬ 21 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) (hΔ_lt : Δ < SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkA1Loop M SM p1 fuel a1_lo = true) :
    False := by
  induction fuel generalizing a1_lo with
  | zero =>
    simp only [checkA1Loop, decide_eq_true_eq] at hchk
    have hmul : M * p1 ^ a1_lo * (p1 + 2) * (p1 + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega) ha1_ge))
        (le_trans hp12 (base_le_pow (by omega) ha2_pos)))
        (le_trans (by omega) (base_le_pow (by omega) ha3_pos))
    omega
  | succ fuel ih =>
    unfold checkA1Loop at hchk
    dsimp only at hchk
    by_cases hlim : LIMIT ≤ M * p1 ^ a1_lo * (p1 + 2) * (p1 + 4)
    · have hmul : M * p1 ^ a1_lo * (p1 + 2) * (p1 + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by omega) ha1_ge))
          (le_trans hp12 (base_le_pow (by omega) ha2_pos)))
          (le_trans (by omega) (base_le_pow (by omega) ha3_pos))
      omega
    · rw [if_neg hlim] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hok, hnext⟩
      by_cases heq : a1 = a1_lo
      · subst heq
        have hnot27 : (SM * sigmaPE p1 a1) % 27 ≠ 0 := fun h => hnd27_1 (Nat.dvd_of_mod_eq_zero h)
        have hnot21 : (SM * sigmaPE p1 a1) % 21 ≠ 0 := fun h => hnd21_1 (Nat.dvd_of_mod_eq_zero h)
        have hcond : ¬ ((SM * sigmaPE p1 a1 % 27 == 0 || SM * sigmaPE p1 a1 % 21 == 0 ||
            decide (2 * (M * p1 ^ a1) ≤ SM * sigmaPE p1 a1)) = true) := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
          omega
        rw [if_neg hcond] at hok
        have hΔ_pos : 0 < Δ := by rcases hΔ with rfl | rfl | rfl | rfl <;> omega
        have hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
            SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
        have hp2_le_cap : p2 ≤ 2 * (SM * sigmaPE p1 a1) / (2 * (M * p1 ^ a1) - SM * sigmaPE p1 a1) + 1 :=
          p2_le_of_abundant (by omega) hp23 hdef1 hab
        have hp2_ge_def : (SM * sigmaPE p1 a1) / (2 * (M * p1 ^ a1) - SM * sigmaPE p1 a1) + 1 ≤ p2 :=
          p_ge_of_deficient hp2.pos ha2_pos hdef1 hdef2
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
        have hchk_a2 : checkA2Loop (M * p1 ^ a1) (SM * sigmaPE p1 a1) p2 6 1 = true :=
          checkP2Blocks_sound hp2Lo_le hp2Lo_mod hp2_le_cap hlim_p2 hnds2 hok
        exact checkA2_sound (le_refl 1) ha2_pos ha3_pos (by omega) hp23 hnd3 hdef2 hnd27_2 hnd21_2
          hΔ hΔ_lt hsig_eq hn_lt hchk_a2
      · exact ih (by omega) (by omega) hnext

private lemma checkP1List_sound
    {M SM p1 p2 p3 a1 a2 a3 Δ : ℕ} {c1 : List ℕ}
    (ha1_pos : 1 ≤ a1) (ha2_pos : 1 ≤ a2) (ha3_pos : 1 ≤ a3)
    (hp1_mem : p1 ∈ c1) (hp2 : p2.Prime) (hodd2 : Odd p2) (hnd3 : notDiv23 p3 = true)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hdef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnd27_1 : ¬ 27 ∣ SM * sigmaPE p1 a1) (hnd21_1 : ¬ 21 ∣ SM * sigmaPE p1 a1)
    (hnd27_2 : ¬ 27 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hnd21_2 : ¬ 21 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) (hΔ_lt : Δ < SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkP1List M SM c1 = true) :
    False := by
  have h1 := List.all_eq_true.mp hchk p1 hp1_mem
  exact checkA1_sound (le_refl 1) ha1_pos ha2_pos ha3_pos hp2 hodd2 hnd3 hp1_lo hp12 hp23
    hdef1 hdef2 hnd27_1 hnd21_1 hnd27_2 hnd21_2 hΔ hΔ_lt hsig_eq hn_lt h1

private lemma p1Stop_false
    {M SM p1 p2 p3 a1 a2 a3 p1_lo : ℕ}
    (hlo_ge : 2 ≤ p1_lo) (hlo : p1_lo ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT) :
    ¬ (p1Stop M SM p1_lo = true) := by
  intro hst
  unfold p1Stop at hst
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hst
  exact p1_stop_3_contra hlo_ge hlo hp12 hp23 ha1 ha2 ha3 hab hn_lt hst

private lemma checkP1Block_sound
    {M SM p1 p2 p3 a1 a2 a3 fuel p1_lo : ℕ}
    (hlo_ge : 2 ≤ p1_lo) (hlo : p1_lo ≤ p1) (hhi : p1 < p1_lo + 2 * fuel)
    (hmod : (p1 - p1_lo) % 2 = 0)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hnd1 : notDiv23 p1 = true)
    (hchk : checkP1Block M SM fuel p1_lo = true) :
    checkA1Loop M SM p1 6 1 = true := by
  induction fuel generalizing p1_lo with
  | zero => omega
  | succ fuel ih =>
    unfold checkP1Block at hchk
    have hns := p1Stop_false hlo_ge hlo hp12 hp23 ha1 ha2 ha3 hab hn_lt
    rw [if_neg hns] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hnext⟩
    by_cases heq : p1 = p1_lo
    · subst heq
      rw [if_pos hnd1] at hok
      exact hok
    · exact ih (by omega) (by omega) (by omega) (by omega) hnext

private lemma checkP1Blocks_sound
    {M SM p1 p2 p3 a1 a2 a3 blocks p1_lo : ℕ}
    (hlo_ge : 2 ≤ p1_lo) (hlo : p1_lo ≤ p1) (hmod : (p1 - p1_lo) % 2 = 0)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hnd1 : notDiv23 p1 = true)
    (hchk : checkP1Blocks M SM blocks p1_lo = true) :
    checkA1Loop M SM p1 6 1 = true := by
  induction blocks generalizing p1_lo with
  | zero =>
    unfold checkP1Blocks at hchk
    exact absurd hchk (p1Stop_false hlo_ge hlo hp12 hp23 ha1 ha2 ha3 hab hn_lt)
  | succ blocks ih =>
    unfold checkP1Blocks at hchk
    have hns := p1Stop_false hlo_ge hlo hp12 hp23 ha1 ha2 ha3 hab hn_lt
    rw [if_neg hns] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hblk, hnext⟩
    by_cases hlt : p1 < p1_lo + 32
    · exact checkP1Block_sound hlo_ge hlo hlt hmod hp12 hp23 ha1 ha2 ha3 hab hn_lt hnd1 hblk
    · exact ih (by omega) (by omega) (by omega) hnext


private lemma checkPrefix_sound
    {M SM p1 p2 p3 a1 a2 a3 Δ : ℕ}
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2) (hnd3 : notDiv23 p3 = true)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef0 : SM < 2 * M)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hdef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hnd27 : ¬ 27 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd21 : ¬ 21 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd19 : ¬ 19 ∣ SM) (hnd29 : ¬ 29 ∣ SM) (hnd31 : ¬ 31 ∣ SM) (hnd43 : ¬ 43 ∣ SM)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) (hΔ_lt : Δ < SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkPrefix M SM = true) :
    False := by
  have hnd27_0 : ¬ 27 ∣ SM := fun h =>
    hnd27 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hnd21_0 : ¬ 21 ∣ SM := fun h =>
    hnd21 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hnd27_1 : ¬ 27 ∣ SM * sigmaPE p1 a1 := fun h =>
    hnd27 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hnd21_1 : ¬ 21 ∣ SM * sigmaPE p1 a1 := fun h =>
    hnd21 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hnd27_2 : ¬ 27 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hnd27 (dvd_mul_of_dvd_left h _)
  have hnd21_2 : ¬ 21 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hnd21 (dvd_mul_of_dvd_left h _)
  have hlim0 : M * 47 * 49 * 51 < LIMIT := by
    have hmul : M * 47 * 49 * 51 ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (le_trans hp1_lo (base_le_pow (by omega) ha1)))
        (le_trans (by omega) (base_le_pow (by omega) ha2)))
        (le_trans (by omega) (base_le_pow (by omega) ha3))
    omega
  unfold checkPrefix at hchk
  rw [if_neg (by omega)] at hchk
  have hskip : ¬ ((SM % 27 == 0 || SM % 21 == 0 || SM % 19 == 0 || SM % 29 == 0 ||
      SM % 31 == 0 || SM % 43 == 0 || decide (2 * M ≤ SM)) = true) := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    have h1 : SM % 27 ≠ 0 := fun h => hnd27_0 (Nat.dvd_of_mod_eq_zero h)
    have h2 : SM % 21 ≠ 0 := fun h => hnd21_0 (Nat.dvd_of_mod_eq_zero h)
    have h3 : SM % 19 ≠ 0 := fun h => hnd19 (Nat.dvd_of_mod_eq_zero h)
    have h4 : SM % 29 ≠ 0 := fun h => hnd29 (Nat.dvd_of_mod_eq_zero h)
    have h5 : SM % 31 ≠ 0 := fun h => hnd31 (Nat.dvd_of_mod_eq_zero h)
    have h6 : SM % 43 ≠ 0 := fun h => hnd43 (Nat.dvd_of_mod_eq_zero h)
    omega
  rw [if_neg hskip] at hchk
  have hp1_ge_def : SM / (2 * M - SM) + 1 ≤ p1 := p_ge_of_deficient hp1.pos ha1 hdef0 hdef1
  have hp1_odd : p1 % 2 = 1 := by rcases hodd1 with ⟨k, hk⟩; omega
  set lo0 := max 47 (SM / (2 * M - SM) + 1)
  set p1Lo := if lo0 % 2 == 1 then lo0 else lo0 + 1
  have hlo0_le : lo0 ≤ p1 := max_le hp1_lo hp1_ge_def
  have hp1Lo_ge : 2 ≤ p1Lo := by dsimp only [p1Lo, lo0]; split_ifs <;> omega
  have hp1Lo_le : p1Lo ≤ p1 := by
    dsimp only [p1Lo]
    split_ifs with h
    · exact hlo0_le
    · simp only [beq_iff_eq] at h; omega
  have hp1Lo_mod : (p1 - p1Lo) % 2 = 0 := by
    dsimp only [p1Lo]
    split_ifs with h
    · simp only [beq_iff_eq] at h; omega
    · simp only [beq_iff_eq] at h; omega
  have hΔ_pos : 0 < Δ := by rcases hΔ with rfl | rfl | rfl | rfl <;> omega
  have hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
  have hnds1 : notDiv23 p1 = true := notDiv23_of_prime hp1 hp1_lo
  have hchk_a1 : checkA1Loop M SM p1 6 1 = true :=
    checkP1Blocks_sound hp1Lo_ge hp1Lo_le hp1Lo_mod hp12 hp23 ha1 ha2 ha3 hab hn_lt hnds1 hchk
  exact checkA1_sound (le_refl 1) ha1 ha2 ha3 hp2 hodd2 hnd3 hp1_lo hp12 hp23
    hdef1 hdef2 hnd27_1 hnd21_1 hnd27_2 hnd21_2 hΔ hΔ_lt hsig_eq hn_lt hchk_a1

private lemma checkExpE_sound
    {mD sD e p1 p2 p3 a1 a2 a3 Δ fuel e_lo : ℕ}
    (he_ge : e_lo ≤ e)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2) (hnd3 : notDiv23 p3 = true)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef0 : sD * sigmaPE 43 e < 2 * (mD * 43 ^ e))
    (hdef1 : sD * sigmaPE 43 e * sigmaPE p1 a1 < 2 * (mD * 43 ^ e * p1 ^ a1))
    (hdef2 : sD * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (mD * 43 ^ e * p1 ^ a1 * p2 ^ a2))
    (hnd27 : ¬ 27 ∣ sD * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd21 : ¬ 21 ∣ sD * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd19 : ¬ 19 ∣ sD * sigmaPE 43 e) (hnd29 : ¬ 29 ∣ sD * sigmaPE 43 e)
    (hnd31 : ¬ 31 ∣ sD * sigmaPE 43 e) (hnd43 : ¬ 43 ∣ sD * sigmaPE 43 e)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) (hΔ_lt : Δ < sD * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : sD * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (mD * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : mD * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkExpE mD sD fuel e_lo = true) :
    False := by
  have hlim_lo : ∀ k ≤ e, mD * 43 ^ k * 47 * 49 * 51 < LIMIT := fun k hk => by
    have hmul : mD * 43 ^ k * 47 * 49 * 51 ≤ mD * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left mD (Nat.pow_le_pow_right (by norm_num) hk))
        (le_trans hp1_lo (base_le_pow (by omega) ha1)))
        (le_trans (by omega) (base_le_pow (by omega) ha2)))
        (le_trans (by omega) (base_le_pow (by omega) ha3))
    omega
  induction fuel generalizing e_lo with
  | zero =>
    simp only [checkExpE, decide_eq_true_eq] at hchk
    have := hlim_lo e_lo he_ge; omega
  | succ fuel ih =>
    unfold checkExpE at hchk
    have := hlim_lo e_lo he_ge
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hnext⟩
    by_cases heq : e = e_lo
    · subst heq
      exact checkPrefix_sound ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
        hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private lemma checkExpD_sound
    {mC sC d e p1 p2 p3 a1 a2 a3 Δ fuel d_lo : ℕ}
    (hd_ge : d_lo ≤ d) (he : 1 ≤ e)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2) (hnd3 : notDiv23 p3 = true)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef0 : sC * sigmaPE 31 d * sigmaPE 43 e < 2 * (mC * 31 ^ d * 43 ^ e))
    (hdef1 : sC * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 < 2 * (mC * 31 ^ d * 43 ^ e * p1 ^ a1))
    (hdef2 : sC * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (mC * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2))
    (hnd27 : ¬ 27 ∣ sC * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd21 : ¬ 21 ∣ sC * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd19 : ¬ 19 ∣ sC * sigmaPE 31 d * sigmaPE 43 e) (hnd29 : ¬ 29 ∣ sC * sigmaPE 31 d * sigmaPE 43 e)
    (hnd31 : ¬ 31 ∣ sC * sigmaPE 31 d * sigmaPE 43 e) (hnd43 : ¬ 43 ∣ sC * sigmaPE 31 d * sigmaPE 43 e)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hΔ_lt : Δ < sC * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : sC * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (mC * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : mC * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkExpD mC sC fuel d_lo = true) :
    False := by
  have hlim_lo : ∀ k ≤ d, mC * 31 ^ k * 43 * 47 * 49 * 51 < LIMIT := fun k hk => by
    have hmul : mC * 31 ^ k * 43 * 47 * 49 * 51 ≤ mC * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left mC (Nat.pow_le_pow_right (by norm_num) hk))
        (base_le_pow (by norm_num) he))
        (le_trans hp1_lo (base_le_pow (by omega) ha1)))
        (le_trans (by omega) (base_le_pow (by omega) ha2)))
        (le_trans (by omega) (base_le_pow (by omega) ha3))
    omega
  induction fuel generalizing d_lo with
  | zero =>
    simp only [checkExpD, decide_eq_true_eq] at hchk
    have := hlim_lo d_lo hd_ge; omega
  | succ fuel ih =>
    unfold checkExpD at hchk
    have := hlim_lo d_lo hd_ge
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hnext⟩
    by_cases heq : d = d_lo
    · subst heq
      exact checkExpE_sound he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
        hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private lemma checkExpC_sound
    {mB sB c d e p1 p2 p3 a1 a2 a3 Δ fuel c_lo : ℕ}
    (hc_ge : c_lo ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2) (hnd3 : notDiv23 p3 = true)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef0 : sB * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e < 2 * (mB * 29 ^ c * 31 ^ d * 43 ^ e))
    (hdef1 : sB * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 <
      2 * (mB * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1))
    (hdef2 : sB * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (mB * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2))
    (hnd27 : ¬ 27 ∣ sB * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd21 : ¬ 21 ∣ sB * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd19 : ¬ 19 ∣ sB * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hnd29 : ¬ 29 ∣ sB * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hnd31 : ¬ 31 ∣ sB * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hnd43 : ¬ 43 ∣ sB * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hΔ_lt : Δ < sB * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : sB * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (mB * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : mB * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkExpC mB sB fuel c_lo = true) :
    False := by
  have hlim_lo : ∀ k ≤ c, mB * 29 ^ k * 31 * 43 * 47 * 49 * 51 < LIMIT := fun k hk => by
    have hmul : mB * 29 ^ k * 31 * 43 * 47 * 49 * 51 ≤
        mB * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left mB (Nat.pow_le_pow_right (by norm_num) hk))
        (base_le_pow (by norm_num) hd))
        (base_le_pow (by norm_num) he))
        (le_trans hp1_lo (base_le_pow (by omega) ha1)))
        (le_trans (by omega) (base_le_pow (by omega) ha2)))
        (le_trans (by omega) (base_le_pow (by omega) ha3))
    omega
  induction fuel generalizing c_lo with
  | zero =>
    simp only [checkExpC, decide_eq_true_eq] at hchk
    have := hlim_lo c_lo hc_ge; omega
  | succ fuel ih =>
    unfold checkExpC at hchk
    have := hlim_lo c_lo hc_ge
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hnext⟩
    by_cases heq : c = c_lo
    · subst heq
      exact checkExpD_sound hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
        hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private lemma checkExpB_sound
    {mA sA b c d e p1 p2 p3 a1 a2 a3 Δ fuel b_lo : ℕ}
    (hb_ge : b_lo ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2) (hnd3 : notDiv23 p3 = true)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef0 : sA * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e <
      2 * (mA * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e))
    (hdef1 : sA * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 <
      2 * (mA * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1))
    (hdef2 : sA * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (mA * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2))
    (hnd27 : ¬ 27 ∣ sA * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd21 : ¬ 21 ∣ sA * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd19 : ¬ 19 ∣ sA * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hnd29 : ¬ 29 ∣ sA * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hnd31 : ¬ 31 ∣ sA * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hnd43 : ¬ 43 ∣ sA * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hΔ_lt : Δ < sA * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : sA * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (mA * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : mA * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkExpB mA sA fuel b_lo = true) :
    False := by
  have hlim_lo : ∀ k ≤ b, mA * 19 ^ k * 29 * 31 * 43 * 47 * 49 * 51 < LIMIT := fun k hk => by
    have hmul : mA * 19 ^ k * 29 * 31 * 43 * 47 * 49 * 51 ≤
        mA * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left mA (Nat.pow_le_pow_right (by norm_num) hk))
        (base_le_pow (by norm_num) hc))
        (base_le_pow (by norm_num) hd))
        (base_le_pow (by norm_num) he))
        (le_trans hp1_lo (base_le_pow (by omega) ha1)))
        (le_trans (by omega) (base_le_pow (by omega) ha2)))
        (le_trans (by omega) (base_le_pow (by omega) ha3))
    omega
  induction fuel generalizing b_lo with
  | zero =>
    simp only [checkExpB, decide_eq_true_eq] at hchk
    have := hlim_lo b_lo hb_ge; omega
  | succ fuel ih =>
    unfold checkExpB at hchk
    have := hlim_lo b_lo hb_ge
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hnext⟩
    by_cases heq : b = b_lo
    · subst heq
      exact checkExpC_sound hc hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
        hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private lemma checkExpA_sound
    {a b c d e p1 p2 p3 a1 a2 a3 Δ fuel a_lo : ℕ}
    (ha_ge : a_lo ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2) (hnd3 : notDiv23 p3 = true)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef0 : 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e <
      2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e))
    (hdef1 : 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 <
      2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1))
    (hdef2 : 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2))
    (hnd27 : ¬ 27 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd21 : ¬ 21 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd19 : ¬ 19 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hnd29 : ¬ 29 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hnd31 : ¬ 31 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hnd43 : ¬ 43 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hΔ_lt : Δ < 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : 27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hchk : checkExpA fuel a_lo = true) :
    False := by
  have hlim_lo : ∀ k ≤ a, 27 * 7 ^ k * 19 * 29 * 31 * 43 * 47 * 49 * 51 < LIMIT := fun k hk => by
    have hmul : 27 * 7 ^ k * 19 * 29 * 31 * 43 * 47 * 49 * 51 ≤
        27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right (by norm_num) hk))
        (base_le_pow (by norm_num) hb))
        (base_le_pow (by norm_num) hc))
        (base_le_pow (by norm_num) hd))
        (base_le_pow (by norm_num) he))
        (le_trans hp1_lo (base_le_pow (by omega) ha1)))
        (le_trans (by omega) (base_le_pow (by omega) ha2)))
        (le_trans (by omega) (base_le_pow (by omega) ha3))
    omega
  induction fuel generalizing a_lo with
  | zero =>
    simp only [checkExpA, decide_eq_true_eq] at hchk
    have := hlim_lo a_lo ha_ge; omega
  | succ fuel ih =>
    unfold checkExpA at hchk
    have := hlim_lo a_lo ha_ge
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hnext⟩
    by_cases heq : a = a_lo
    · subst heq
      exact checkExpB_sound hb hc hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
        hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt hok
    · exact ih (by omega) hnext

private def M_a3_1 : ℕ := 6802047063
private def SM_a3_1 : ℕ := 13516800000
private def M_a3_2 : ℕ := 197259364827
private def SM_a3_2 : ℕ := 392437760000

private lemma shard_a1_b1_c1 :
    checkExpD (27 * 7 ^ 1 * 19 ^ 1 * 29 ^ 1) (40 * sigmaPE 7 1 * sigmaPE 19 1 * sigmaPE 29 1) 7 1 = true := by
  decide +kernel
private lemma shard_a1_b1_c2 :
    checkExpD (27 * 7 ^ 1 * 19 ^ 1 * 29 ^ 2) (40 * sigmaPE 7 1 * sigmaPE 19 1 * sigmaPE 29 2) 7 1 = true := by
  decide +kernel
private lemma shard_a1_b1_c3p :
    checkExpC (27 * 7 ^ 1 * 19 ^ 1) (40 * sigmaPE 7 1 * sigmaPE 19 1) 5 3 = true := by
  decide +kernel
private lemma shard_a1_b2 :
    checkExpC (27 * 7 ^ 1 * 19 ^ 2) (40 * sigmaPE 7 1 * sigmaPE 19 2) 7 1 = true := by
  decide +kernel
private lemma shard_a1_b3p :
    checkExpB (27 * 7 ^ 1) (40 * sigmaPE 7 1) 6 3 = true := by
  decide +kernel

private lemma shard_a2 :
    checkExpB (27 * 7 ^ 2) (40 * sigmaPE 7 2) 8 1 = true := by
  decide +kernel

private lemma shard_a3_1_a : checkP1List M_a3_1 SM_a3_1 (candsStep2 155 notDiv23 18) = true := by
  decide +kernel
private lemma shard_a3_1_b : checkP1List M_a3_1 SM_a3_1 (candsStep2 191 notDiv23 137) = true := by
  decide +kernel
private lemma shard_a3_b1_c1_d1_e2p :
    checkExpE (27 * 7 ^ 3 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1)
      (40 * sigmaPE 7 3 * sigmaPE 19 1 * sigmaPE 29 1 * sigmaPE 31 1) 5 2 = true := by
  decide +kernel
private lemma shard_a3_b1_c1_d2p :
    checkExpD (27 * 7 ^ 3 * 19 ^ 1 * 29 ^ 1)
      (40 * sigmaPE 7 3 * sigmaPE 19 1 * sigmaPE 29 1) 6 2 = true := by
  decide +kernel
private lemma shard_a3_2_a : checkP1List M_a3_2 SM_a3_2 (candsStep2 189 notDiv23 41) = true := by
  decide +kernel
private lemma shard_a3_2_b : checkP1List M_a3_2 SM_a3_2 (candsStep2 271 notDiv23 148) = true := by
  decide +kernel
private lemma shard_a3_b1_c2_rest :
    (checkExpE (27 * 7 ^ 3 * 19 ^ 1 * 29 ^ 2 * 31 ^ 1)
      (40 * sigmaPE 7 3 * sigmaPE 19 1 * sigmaPE 29 2 * sigmaPE 31 1) 5 2 &&
     checkExpD (27 * 7 ^ 3 * 19 ^ 1 * 29 ^ 2)
      (40 * sigmaPE 7 3 * sigmaPE 19 1 * sigmaPE 29 2) 6 2) = true := by
  decide +kernel
private lemma shard_a3_b1_c3p :
    checkExpC (27 * 7 ^ 3 * 19 ^ 1) (40 * sigmaPE 7 3 * sigmaPE 19 1) 5 3 = true := by
  decide +kernel
private lemma shard_a3_b2 :
    checkExpC (27 * 7 ^ 3 * 19 ^ 2) (40 * sigmaPE 7 3 * sigmaPE 19 2) 7 1 = true := by
  decide +kernel
private lemma shard_a3_b3p :
    checkExpB (27 * 7 ^ 3) (40 * sigmaPE 7 3) 6 3 = true := by
  decide +kernel

private lemma shard_a4_1111 :
    checkPrefix (27 * 7 ^ 4 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1 * 43 ^ 1)
      (40 * sigmaPE 7 4 * sigmaPE 19 1 * sigmaPE 29 1 * sigmaPE 31 1 * sigmaPE 43 1) = true := by
  decide +kernel
private lemma shard_a4_b1_c1_d1_e2p :
    checkExpE (27 * 7 ^ 4 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1)
      (40 * sigmaPE 7 4 * sigmaPE 19 1 * sigmaPE 29 1 * sigmaPE 31 1) 5 2 = true := by
  decide +kernel
private lemma shard_a4_b1_c1_d2p :
    checkExpD (27 * 7 ^ 4 * 19 ^ 1 * 29 ^ 1)
      (40 * sigmaPE 7 4 * sigmaPE 19 1 * sigmaPE 29 1) 6 2 = true := by
  decide +kernel
private lemma shard_a4_b1_c2p :
    checkExpC (27 * 7 ^ 4 * 19 ^ 1) (40 * sigmaPE 7 4 * sigmaPE 19 1) 6 2 = true := by
  decide +kernel
private lemma shard_a4_b2p :
    checkExpB (27 * 7 ^ 4) (40 * sigmaPE 7 4) 7 2 = true := by
  decide +kernel

private lemma shard_a5p :
    checkExpA 7 5 = true := by
  decide +kernel

private lemma close_big_prefix
    {M SM p1 p2 p3 a1 a2 a3 Δ p1_lo p1_end : ℕ}
    (hlo_odd : p1_lo % 2 = 1) (hend_ge : 2 ≤ p1_end)
    (hlo_exact : SM / (2 * M - SM) + 1 ≤ p1_lo) (hlo_exact2 : p1_lo ≤ SM / (2 * M - SM) + 2)
    (hstop : p1Stop M SM p1_end = true)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hodd1 : Odd p1)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef0 : SM < 2 * M)
    (hdef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hnd27 : ¬ 27 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd21 : ¬ 21 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hsig_eq : SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hbands : p1_lo ≤ p1 → p1 < p1_end → p1 % 2 = 1 → notDiv23 p1 = true →
      ¬ 27 ∣ SM * sigmaPE p1 a1 → ¬ 21 ∣ SM * sigmaPE p1 a1 →
      ¬ 27 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 → ¬ 21 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 → False) :
    False := by
  have hge_def : SM / (2 * M - SM) + 1 ≤ p1 := p_ge_of_deficient hp1.pos ha1 hdef0 hdef1
  have hp1_odd : p1 % 2 = 1 := by rcases hodd1 with ⟨k, hk⟩; omega
  have hp1_ge_lo : p1_lo ≤ p1 := by omega
  have hΔ_pos : 0 < Δ := by rcases hΔ with rfl | rfl | rfl | rfl <;> omega
  have hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by omega
  have hp1_lt_end : p1 < p1_end := by
    by_contra hge
    have hns := p1Stop_false hend_ge (by omega) hp12 hp23 ha1 ha2 ha3 hab hn_lt
    exact hns hstop
  have hnd27_1 : ¬ 27 ∣ SM * sigmaPE p1 a1 := fun h =>
    hnd27 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hnd21_1 : ¬ 21 ∣ SM * sigmaPE p1 a1 := fun h =>
    hnd21 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hnd27_2 : ¬ 27 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hnd27 (dvd_mul_of_dvd_left h _)
  have hnd21_2 : ¬ 21 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h =>
    hnd21 (dvd_mul_of_dvd_left h _)
  have hnds1 : notDiv23 p1 = true := notDiv23_of_prime hp1 hp1_lo
  exact hbands hp1_ge_lo hp1_lt_end hp1_odd hnds1 hnd27_1 hnd21_1 hnd27_2 hnd21_2

private lemma partB_dispatch
    {a b c d e p1 p2 p3 a1 a2 a3 Δ : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hodd1 : Odd p1) (hodd2 : Odd p2) (hnd3 : notDiv23 p3 = true)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hdef0 : 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e <
      2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e))
    (hdef1 : 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 <
      2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1))
    (hdef2 : 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2))
    (hnd27 : ¬ 27 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd21 : ¬ 21 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hnd19 : ¬ 19 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hnd29 : ¬ 29 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hnd31 : ¬ 31 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hnd43 : ¬ 43 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hΔ_lt : Δ < 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hsig_eq : 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
      2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ)
    (hn_lt : 27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT) :
    False := by
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    by_cases hb1 : b = 1
    · subst hb1
      by_cases hc1 : c = 1
      · subst hc1
        exact checkExpD_sound hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
          hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a1_b1_c1
      · by_cases hc2 : c = 2
        · subst hc2
          exact checkExpD_sound hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
            hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a1_b1_c2
        · exact checkExpC_sound (by omega : 3 ≤ c) hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
            hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a1_b1_c3p
    · by_cases hb2 : b = 2
      · subst hb2
        exact checkExpC_sound hc hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
          hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a1_b2
      · exact checkExpB_sound (by omega : 3 ≤ b) hc hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
          hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a1_b3p
  · by_cases ha_eq2 : a = 2
    · subst ha_eq2
      exact checkExpB_sound hb hc hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
        hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a2
    · by_cases ha_eq3 : a = 3
      · subst ha_eq3
        by_cases hb1 : b = 1
        · subst hb1
          by_cases hc1 : c = 1
          · subst hc1
            by_cases hd1 : d = 1
            · subst hd1
              by_cases he1 : e = 1
              · subst he1
                have hM : 27 * 7 ^ 3 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1 * 43 ^ 1 = M_a3_1 := by decide
                have hSM : 40 * sigmaPE 7 3 * sigmaPE 19 1 * sigmaPE 29 1 * sigmaPE 31 1 * sigmaPE 43 1 = SM_a3_1 := by decide
                rw [hM] at hdef0 hdef1 hdef2 hsig_eq hn_lt
                rw [hSM] at hdef0 hdef1 hdef2 hnd27 hnd21 hΔ_lt hsig_eq
                exact close_big_prefix (p1_lo := 155) (p1_end := 465)
                  (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
                  ha1 ha2 ha3 hp1 hodd1 hp1_lo hp12 hp23
                  hdef0 hdef1 hnd27 hnd21 hΔ hsig_eq hn_lt
                  (fun hlo hhi hodd hnds1 h27_1 h21_1 h27_2 h21_2 => by
                    by_cases h1 : p1 < 191
                    · exact checkP1List_sound ha1 ha2 ha3
                        (mem_candsStep2 (by omega) (by omega) (by omega) hnds1) hp2 hodd2 hnd3
                        hp1_lo hp12 hp23 hdef1 hdef2 h27_1 h21_1 h27_2 h21_2 hΔ hΔ_lt hsig_eq hn_lt shard_a3_1_a
                    · exact checkP1List_sound ha1 ha2 ha3
                        (mem_candsStep2 (by omega) (by omega) (by omega) hnds1) hp2 hodd2 hnd3
                        hp1_lo hp12 hp23 hdef1 hdef2 h27_1 h21_1 h27_2 h21_2 hΔ hΔ_lt hsig_eq hn_lt shard_a3_1_b)
              · exact checkExpE_sound (by omega : 2 ≤ e) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
                  hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a3_b1_c1_d1_e2p
            · exact checkExpD_sound (by omega : 2 ≤ d) he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
                hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a3_b1_c1_d2p
          · by_cases hc2 : c = 2
            · subst hc2
              have hr := shard_a3_b1_c2_rest
              simp only [Bool.and_eq_true] at hr
              rcases hr with ⟨hrE, hrD⟩
              by_cases hd1 : d = 1
              · subst hd1
                by_cases he1 : e = 1
                · subst he1
                  have hM : 27 * 7 ^ 3 * 19 ^ 1 * 29 ^ 2 * 31 ^ 1 * 43 ^ 1 = M_a3_2 := by decide
                  have hSM : 40 * sigmaPE 7 3 * sigmaPE 19 1 * sigmaPE 29 2 * sigmaPE 31 1 * sigmaPE 43 1 = SM_a3_2 := by decide
                  rw [hM] at hdef0 hdef1 hdef2 hsig_eq hn_lt
                  rw [hSM] at hdef0 hdef1 hdef2 hnd27 hnd21 hΔ_lt hsig_eq
                  exact close_big_prefix (p1_lo := 189) (p1_end := 567)
                    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
                    ha1 ha2 ha3 hp1 hodd1 hp1_lo hp12 hp23
                    hdef0 hdef1 hnd27 hnd21 hΔ hsig_eq hn_lt
                    (fun hlo hhi hodd hnds1 h27_1 h21_1 h27_2 h21_2 => by
                      by_cases h1 : p1 < 271
                      · exact checkP1List_sound ha1 ha2 ha3
                          (mem_candsStep2 (by omega) (by omega) (by omega) hnds1) hp2 hodd2 hnd3
                          hp1_lo hp12 hp23 hdef1 hdef2 h27_1 h21_1 h27_2 h21_2 hΔ hΔ_lt hsig_eq hn_lt shard_a3_2_a
                      · exact checkP1List_sound ha1 ha2 ha3
                          (mem_candsStep2 (by omega) (by omega) (by omega) hnds1) hp2 hodd2 hnd3
                          hp1_lo hp12 hp23 hdef1 hdef2 h27_1 h21_1 h27_2 h21_2 hΔ hΔ_lt hsig_eq hn_lt shard_a3_2_b)
                · exact checkExpE_sound (by omega : 2 ≤ e) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
                    hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt hrE
              · exact checkExpD_sound (by omega : 2 ≤ d) he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
                  hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt hrD
            · exact checkExpC_sound (by omega : 3 ≤ c) hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
                hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a3_b1_c3p
        · by_cases hb2 : b = 2
          · subst hb2
            exact checkExpC_sound hc hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
              hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a3_b2
          · exact checkExpB_sound (by omega : 3 ≤ b) hc hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
              hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a3_b3p
      · by_cases ha_eq4 : a = 4
        · subst ha_eq4
          by_cases hb1 : b = 1
          · subst hb1
            by_cases hc1 : c = 1
            · subst hc1
              by_cases hd1 : d = 1
              · subst hd1
                by_cases he1 : e = 1
                · subst he1
                  exact checkPrefix_sound ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
                    hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a4_1111
                · exact checkExpE_sound (by omega : 2 ≤ e) ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
                    hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a4_b1_c1_d1_e2p
              · exact checkExpD_sound (by omega : 2 ≤ d) he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
                  hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a4_b1_c1_d2p
            · exact checkExpC_sound (by omega : 2 ≤ c) hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
                hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a4_b1_c2p
          · exact checkExpB_sound (by omega : 2 ≤ b) hc hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
              hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a4_b2p
        · exact checkExpA_sound (by omega : 5 ≤ a) hb hc hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3
            hp1_lo hp12 hp23 hdef0 hdef1 hdef2 hnd27 hnd21 hnd19 hnd29 hnd31 hnd43 hΔ hΔ_lt hsig_eq hn_lt shard_a5p

/- ### Part 5: Final assembly -/

private lemma sigmaPE_7_ge_8 {a : ℕ} (ha : 1 ≤ a) : 8 ≤ sigmaPE 7 a := by
  induction a with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; decide
    · exact le_trans (ih (by omega)) (by rw [sigmaPE]; exact Nat.le_add_right _ _)

private lemma lt_of_delta_set_320 {Δ X : ℕ}
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) (hX : 320 ≤ X) : Δ < X := by
  rcases hΔ with rfl | rfl | rfl | rfl <;> omega

private lemma not_dvd_delta_primes {Δ : ℕ} (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) :
    (¬ 27 ∣ Δ) ∧ (¬ 21 ∣ Δ) ∧ (¬ 19 ∣ Δ) ∧ (¬ 29 ∣ Δ) ∧ (¬ 31 ∣ Δ) ∧ (¬ 43 ∣ Δ) := by
  rcases hΔ with rfl | rfl | rfl | rfl <;> decide

private lemma sigma_prod_ge_320 {a b c d e p1 p2 a1 a2 : ℕ} (ha : 1 ≤ a) :
    320 ≤ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e *
      sigmaPE p1 a1 * sigmaPE p2 a2 := by
  have h0 : 320 ≤ 40 * sigmaPE 7 a := by
    have := sigmaPE_7_ge_8 ha; omega
  have h1 := le_trans h0 (Nat.le_mul_of_pos_right _ (sigmaPE_pos 19 b))
  have h2 := le_trans h1 (Nat.le_mul_of_pos_right _ (sigmaPE_pos 29 c))
  have h3 := le_trans h2 (Nat.le_mul_of_pos_right _ (sigmaPE_pos 31 d))
  have h4 := le_trans h3 (Nat.le_mul_of_pos_right _ (sigmaPE_pos 43 e))
  have h5 := le_trans h4 (Nat.le_mul_of_pos_right _ (sigmaPE_pos p1 a1))
  exact le_trans h5 (Nat.le_mul_of_pos_right _ (sigmaPE_pos p2 a2))

private lemma two_mul_lt_sum_divisors {n : ℕ} (h : n < ∑ x ∈ n.properDivisors, x) :
    2 * n < ∑ x ∈ n.divisors, x := by
  have h2 : ∑ x ∈ n.properDivisors, x + n = ∑ x ∈ n.divisors, x :=
    (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
  omega

private lemma main_contra_dvds
    {a b c d e a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hn_eq : n = 27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :
    27 ∣ n ∧ 21 ∣ n ∧ 19 ∣ n ∧ 29 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n := by
  subst hn_eq
  have h7 : 7 ∣ 7 ^ a := by simpa using Nat.pow_dvd_pow 7 ha
  have h21 : 21 ∣ 27 * 7 ^ a := by
    rcases h7 with ⟨q, hq⟩
    exact ⟨9 * q, by rw [hq]; ring⟩
  have h19 : 19 ∣ 19 ^ b := by simpa using Nat.pow_dvd_pow 19 hb
  have h29 : 29 ∣ 29 ^ c := by simpa using Nat.pow_dvd_pow 29 hc
  have h31 : 31 ∣ 31 ^ d := by simpa using Nat.pow_dvd_pow 31 hd
  have h43 : 43 ∣ 43 ^ e := by simpa using Nat.pow_dvd_pow 43 he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left dvd_rfl _) _) _) _) _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      h21 _) _) _) _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h19 _) _) _) _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h29 _) _) _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h31 _) _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h43 _) _) _) _

private lemma main_contra_sigma
    {a b c d e a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_lo : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) :
    (0 < n) ∧
    (∑ x ∈ n.divisors, x =
      40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) ∧
    (40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e <
      2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e)) ∧
    (40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e *
        sigmaPE p1 a1 <
      2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1)) ∧
    (40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e *
        sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2)) := by
  have h3p : Nat.Prime 3 := by norm_num
  have h7p : Nat.Prime 7 := by norm_num
  have h19p : Nat.Prime 19 := by norm_num
  have h29p : Nat.Prime 29 := by norm_num
  have h31p : Nat.Prime 31 := by norm_num
  have h43p : Nat.Prime 43 := by norm_num
  have hcop7 : Nat.Coprime 27 (7 ^ a) :=
    (coprime_of_prime_gt h7p (by decide)).pow_right a
  have hcop19 : Nat.Coprime (27 * 7 ^ a) (19 ^ b) :=
    (coprime_of_prime_gt h19p (fun h => by
      rcases h19p.dvd_mul.mp h with h1 | h2
      · exact absurd h1 (by decide)
      · have := h19p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega)).pow_right b
  have hcop29 : Nat.Coprime (27 * 7 ^ a * 19 ^ b) (29 ^ c) :=
    (coprime_of_prime_gt h29p (fun h => by
      rcases h29p.dvd_mul.mp h with h1 | h2
      · rcases h29p.dvd_mul.mp h1 with h27 | h7
        · exact absurd h27 (by decide)
        · have := h29p.dvd_of_dvd_pow h7; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h29p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega)).pow_right c
  have hcop31 : Nat.Coprime (27 * 7 ^ a * 19 ^ b * 29 ^ c) (31 ^ d) :=
    (coprime_of_prime_gt h31p (fun h => by
      rcases h31p.dvd_mul.mp h with h1 | h2
      · rcases h31p.dvd_mul.mp h1 with h1' | h19
        · rcases h31p.dvd_mul.mp h1' with h27 | h7
          · exact absurd h27 (by decide)
          · have := h31p.dvd_of_dvd_pow h7; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := h31p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h31p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega)).pow_right d
  have hcop43 : Nat.Coprime (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d) (43 ^ e) :=
    (coprime_of_prime_gt h43p (fun h => by
      rcases h43p.dvd_mul.mp h with h1 | h2
      · rcases h43p.dvd_mul.mp h1 with h1' | h29
        · rcases h43p.dvd_mul.mp h1' with h1'' | h19
          · rcases h43p.dvd_mul.mp h1'' with h27 | h7
            · exact absurd h27 (by decide)
            · have := h43p.dvd_of_dvd_pow h7; have := Nat.le_of_dvd (by norm_num) this; omega
          · have := h43p.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega
        · have := h43p.dvd_of_dvd_pow h29; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h43p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega)).pow_right e
  have hcop1 : Nat.Coprime (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e) (p1 ^ a1) :=
    (coprime_of_prime_gt hp1 (not_dvd_prefix_104139 hp1 hp1_lo)).pow_right a1
  have hcop2 : Nat.Coprime (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1) (p2 ^ a2) :=
    (coprime_of_prime_gt hp2 (fun h => by
      rcases hp2.dvd_mul.mp h with h1 | h2
      · exact not_dvd_prefix_104139 hp2 (by omega) h1
      · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega)).pow_right a2
  have hcop3 : Nat.Coprime (27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (coprime_of_prime_gt hp3 (fun h => by
      rcases hp3.dvd_mul.mp h with h1 | h2
      · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
        · exact not_dvd_prefix_104139 hp3 (by omega) h1'
        · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
      · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega)).pow_right a3
  have hsig27 : ∑ x ∈ (27 : ℕ).divisors, x = 40 := by
    have h1 := sum_divisors_prime_pow_eq_sigmaPE h3p 3
    have h2 : sigmaPE 3 3 = 40 := by decide
    have h3 : (3 : ℕ) ^ 3 = 27 := by decide
    rw [h3, h2] at h1; exact h1
  set M := 27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e
  set A1 := M * p1 ^ a1
  set A2 := A1 * p2 ^ a2
  have hsigM : ∑ x ∈ M.divisors, x =
      40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e := by
    dsimp only [M]
    rw [sum_divisors_mul_coprime hcop43, sum_divisors_mul_coprime hcop31,
      sum_divisors_mul_coprime hcop29, sum_divisors_mul_coprime hcop19,
      sum_divisors_mul_coprime hcop7, hsig27,
      sum_divisors_prime_pow_eq_sigmaPE h7p a,
      sum_divisors_prime_pow_eq_sigmaPE h19p b,
      sum_divisors_prime_pow_eq_sigmaPE h29p c,
      sum_divisors_prime_pow_eq_sigmaPE h31p d,
      sum_divisors_prime_pow_eq_sigmaPE h43p e]
  have hsigA1 : ∑ x ∈ A1.divisors, x =
      40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e *
        sigmaPE p1 a1 := by
    dsimp only [A1]
    rw [sum_divisors_mul_coprime hcop1, hsigM, sum_divisors_prime_pow_eq_sigmaPE hp1 a1]
  have hsigA2 : ∑ x ∈ A2.divisors, x =
      40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e *
        sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [A2]
    rw [sum_divisors_mul_coprime hcop2, hsigA1, sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsig_eq : ∑ x ∈ n.divisors, x =
      40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hn_eq, sum_divisors_mul_coprime hcop3, hsigA2, sum_divisors_prime_pow_eq_sigmaPE hp3 a3]
  have hM_pos : 0 < M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by norm_num) (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))
  have hA1_pos : 0 < A1 := Nat.mul_pos hM_pos (Nat.pow_pos hp1.pos)
  have hA2_pos : 0 < A2 := Nat.mul_pos hA1_pos (Nat.pow_pos hp2.pos)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hA2_pos (Nat.pow_pos hp3.pos)
  have hp1_gt1 : 1 < p1 ^ a1 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha1)
  have hp2_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha2)
  have hp3_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
  have hM_prop : M ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; dsimp only [M]; ring⟩, ?_⟩
    have hgt12 : 1 < p1 ^ a1 * p2 ^ a2 := lt_of_lt_of_le hp1_gt1 (Nat.le_mul_of_pos_right _ (by omega))
    have hgt1 : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := lt_of_lt_of_le hgt12 (Nat.le_mul_of_pos_right _ (by omega))
    have hmul_eq : n = M * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; dsimp only [M]; ring
    rw [hmul_eq]; exact lt_mul_of_one_lt_right hM_pos hgt1
  have hA1_prop : A1 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; dsimp only [A1, M]; ring⟩, ?_⟩
    have hgt1 : 1 < p2 ^ a2 * p3 ^ a3 := lt_of_lt_of_le hp2_gt1 (Nat.le_mul_of_pos_right _ (by omega))
    have hmul_eq : n = A1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; dsimp only [A1, M]; ring
    rw [hmul_eq]; exact lt_mul_of_one_lt_right hA1_pos hgt1
  have hA2_prop : A2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p3 ^ a3, hn_eq⟩, ?_⟩
    rw [hn_eq]; exact lt_mul_of_one_lt_right hA2_pos hp3_gt1
  have hdef0 : 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e < 2 * M := by
    have h1 : ∑ x ∈ M.properDivisors, x < M := hdef M hM_prop
    have h2 : ∑ x ∈ M.properDivisors, x + M = ∑ x ∈ M.divisors, x :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := M)).symm
    rw [hsigM] at h2; omega
  have hdef1 : 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 < 2 * A1 := by
    have h1 : ∑ x ∈ A1.properDivisors, x < A1 := hdef A1 hA1_prop
    have h2 : ∑ x ∈ A1.properDivisors, x + A1 = ∑ x ∈ A1.divisors, x :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A1)).symm
    rw [hsigA1] at h2; omega
  have hdef2 : 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * A2 := by
    have h1 : ∑ x ∈ A2.properDivisors, x < A2 := hdef A2 hA2_prop
    have h2 : ∑ x ∈ A2.properDivisors, x + A2 = ∑ x ∈ A2.divisors, x :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := A2)).symm
    rw [hsigA2] at h2; omega
  exact ⟨hn_pos, hsig_eq, hdef0, hdef1, hdef2⟩

private lemma main_contra
    {a b c d e a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_45 : 45 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 27 * 7 ^ a * 19 ^ b * 29 ^ c * 31 ^ d * 43 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) :
    False := by
  have hp1_lo : 47 ≤ p1 := p1_ge_47 hp1 hodd1 hp1_45
  rcases main_contra_sigma ha1 ha2 ha3 hp1 hp2 hp3 hp1_lo hp12 hp23 hn_eq hdef with
    ⟨hn_pos, hsig_eq, hdef0, hdef1, hdef2⟩
  have hab : 2 * n < ∑ x ∈ n.divisors, x := two_mul_lt_sum_divisors hw.1
  have hΔ_raw := partA_delta_2_6_14_18 ha hb hc hd he ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
    hp1_lo hp12 hp23 hn_eq hsig_eq hn_lt hn_pos hab hw.2 hdef2
  have hΔ_ex : ∃ Δ, (Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18) ∧ ∑ x ∈ n.divisors, x = 2 * n + Δ :=
    ⟨(∑ x ∈ n.divisors, x) - 2 * n, hΔ_raw, (Nat.add_sub_of_le (Nat.le_of_lt hab)).symm⟩
  rcases hΔ_ex with ⟨Δ, hΔ_set, hsig_2n⟩
  rcases main_contra_dvds ha hb hc hd he hn_eq with
    ⟨h27_n, h21_n, h19_n, h29_n, h31_n, h43_n⟩
  rcases not_dvd_delta_primes hΔ_set with ⟨hd27, hd21, hd19, hd29, hd31, hd43⟩
  have hnd27_s : ¬ 27 ∣ ∑ x ∈ n.divisors, x := not_dvd_of_delta_set hΔ_set hsig_2n h27_n hd27
  have hnd21_s : ¬ 21 ∣ ∑ x ∈ n.divisors, x := not_dvd_of_delta_set hΔ_set hsig_2n h21_n hd21
  have hnd19_s : ¬ 19 ∣ ∑ x ∈ n.divisors, x := not_dvd_of_delta_set hΔ_set hsig_2n h19_n hd19
  have hnd29_s : ¬ 29 ∣ ∑ x ∈ n.divisors, x := not_dvd_of_delta_set hΔ_set hsig_2n h29_n hd29
  have hnd31_s : ¬ 31 ∣ ∑ x ∈ n.divisors, x := not_dvd_of_delta_set hΔ_set hsig_2n h31_n hd31
  have hnd43_s : ¬ 43 ∣ ∑ x ∈ n.divisors, x := not_dvd_of_delta_set hΔ_set hsig_2n h43_n hd43
  rw [hsig_eq] at hnd27_s hnd21_s hnd19_s hnd29_s hnd31_s hnd43_s hsig_2n
  rw [hn_eq] at hn_lt hsig_2n
  have hnd19_M : ¬ 19 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e :=
    fun h => hnd19_s (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hnd29_M : ¬ 29 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e :=
    fun h => hnd29_s (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hnd31_M : ¬ 31 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e :=
    fun h => hnd31_s (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hnd43_M : ¬ 43 ∣ 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e :=
    fun h => hnd43_s (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hΔ_lt : Δ < 40 * sigmaPE 7 a * sigmaPE 19 b * sigmaPE 29 c * sigmaPE 31 d * sigmaPE 43 e *
      sigmaPE p1 a1 * sigmaPE p2 a2 :=
    lt_of_delta_set_320 hΔ_set (sigma_prod_ge_320 ha)
  have hp3_ge47 : 47 ≤ p3 :=
    le_trans hp1_lo (le_trans (Nat.le_add_right p1 2)
      (le_trans hp12 (le_trans (Nat.le_add_right p2 2) hp23)))
  have hnd3 : notDiv23 p3 = true := notDiv23_of_prime hp3 hp3_ge47
  exact partB_dispatch ha hb hc hd he ha1 ha2 ha3 hp1 hp2 hodd1 hodd2 hnd3 hp1_lo hp12 hp23
    hdef0 hdef1 hdef2 hnd27_s hnd21_s hnd19_M hnd29_M hnd31_M hnd43_M hΔ_set hΔ_lt hsig_2n hn_lt

end Erdos470Cutoff45H1_27_7_19_29

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p7, ea⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p19, eb⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p29, ec⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p31, ed⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p43, ee⟩, xs⟩
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap
  · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  cases hxs with | cons hx3 h1 =>
  cases h1 with | cons hx7 h2 =>
  cases h2 with | cons hx19 h3 =>
  cases h3 with | cons hx29 h4 =>
  cases h4 with | cons hx31 h5 =>
  cases h5 with | cons hx43 _ =>
  rcases hx3 with ⟨_, rfl, _, h3e⟩; have h3e' : e3 = 3 := (h3e rfl).symm; subst h3e'
  rcases hx7 with ⟨_, rfl, ha, _⟩
  rcases hx19 with ⟨_, rfl, hb, _⟩
  rcases hx29 with ⟨_, rfl, hc, _⟩
  rcases hx31 with ⟨_, rfl, hd, _⟩
  rcases hx43 with ⟨_, rfl, he, _⟩
  dsimp only at ha hb hc hd he
  rcases ys with _ | ⟨⟨y1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨y3, a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3, hodd3, ha3, _⟩
  have hn_eq : n = 27 * 7 ^ ea * 19 ^ eb * 29 ^ ec * 31 ^ ed * 43 ^ ee * y1 ^ a1 * y2 ^ a2 * y3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  exact Erdos470Cutoff45H1_27_7_19_29.main_contra ha hb hc hd he ha1 ha2 ha3 hp1 hp2 hp3 hodd1 hodd2 hodd3
    hp1_lo hp12 hp23 hn_eq hn_lt hw hdef
