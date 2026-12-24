import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

/-!
# Paired Cutoff-243 / Cutoff-279 Closure for `[(3,1,true),(5,2,true),(7,2,false),(37,1,false),...]` (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4`:
- Branch 1: `closes [(3, 1, true), (5, 2, true), (7, 2, false), (37, 1, false), (241, 1, false)] 243 4 (10 ^ 21)`
- Branch 2: `closes [(3, 1, true), (5, 2, true), (7, 2, false), (37, 1, false)] 279 5 (10 ^ 21)`

## Proof structure
1. **Part A (`3675 = 3 * 25 * 49` `GoodCov` base, `Δ ∈ {2, 14}`, and complete symbolic exponent collapse):**
   - `seed9List = [1, 3, 5, 7, 15, 21, 25, 35, 49]` plus 8 proper divisors (`extra8List`) gives
     `GoodCov (3675 : ℕ).divisors 3375` with only 3 gaps `{2, 14, 17}` (`18 ≤ s → isGap s = false`).
   - Cofactor window `[40, 46]` in `2775 = 75 * 37` (coprime to `7`) lifts `7^(a - 2)` after `37^b`
     (`U₁ ≥ 124,875`), followed by `241^c` and `p₁..p₄` (Branch 1) or `p₁..p₅` (Branch 2).
   - Deficiency of `n / p_last^a_last` with `249 ≤ p_last` gives `124 * Δ < n`, hence `3675 * Δ ≤ 3375 * n`,
     forcing `isGap Δ = true`; `4 ∣ σ(3) ∣ σ(n)` and `Odd n` force `Δ % 4 = 2`, so **`Δ = 2 ∨ Δ = 14`**.
   - Since `3 ∣ n`, `5 ∣ n`, `σ(n) = 2n + Δ` forces **`3 ∤ σ(n)`** and **`5 ∤ σ(n)`**:
     - `3 ∣ σ(7^2) = 57`, `5 ∣ σ(7^3) = 400`, `3 ∣ σ(7^5) = 19608`, and `n < 10^21` (`a < 7`) force **`a = 4 ∨ a = 6`**.
     - `3 ∣ σ(37^2) = 1407` and `n < 10^21` (`b < 3`) force **`b = 1`**.
     - Size (`n < 10^21`) with `4 ≤ a` forces **`c = 1`** (Branch 1) and **`a_i = 1`** for every tail prime in both branches.
   - Hence `3 ∤ (p_i + 1)`, `5 ∤ (p_i + 1)`, and primality (`p_i ≥ 243`) force **`p_i % 6 = 1`** (`candP p_i = true`,
     stride-6 spacing `p_i + 6 ≤ p_{i+1}`, `247 ≤ p₁` in Branch 1, `283 ≤ p₁` in Branch 2).
2. **Part B (Stride-6 executable certificate with exact deficiency pruning across balanced `decide +kernel` shards):**
   - `checkLast1` prunes non-deficient prefixes (`2 * M ≤ SM`) and tests the unique residue equations
     `(2 * M - SM) * q = SM - Δ` for `Δ ∈ {2, 14}` against `lo ≤ q ∧ candP q ∧ M * q < 10^21`.
   - Blocked stride-6 tail walkers (`check2Blocks` `6 × 64`, `check3Blocks` `12 × 16`, `check4Blocks` `6 × 16`)
     close both `a = 6` cases (`0` active `checkLast1` steps) and shard `a = 4` across balanced
     `candsStep6` shards (`≤ 3,456` `checkLast1` steps per shard).

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining reduction `parent a81211b86e95cd3c5999e1547e34726a05de7eab` (main `042402b5029b612998ca43a334b61c35d9c6a621`).
- Codex manager interval design (`tick592-interval.md` §201) and `@bdolan02`'s accepted `GoodCov` divisor-coverage proofs.
- Proof formalization of `H4`: `@bdolan02`.
-/

namespace Erdos470Cutoff243_279H4_3675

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

/- ### Part 2: `GoodCov` over `[0, U] \ {2, 14, 17}` from `3675 = 3 * 25 * 49` and lifting -/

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

private def seed9List : List ℕ := [1, 3, 5, 7, 15, 21, 25, 35, 49]
private def extra8List : List ℕ := [75, 105, 147, 175, 245, 525, 735, 1225]

private lemma seed9_goodCov : GoodCov seed9List.toFinset 143 := by
  have hchk : (List.range 144).all (fun s => isGap s || canMake seed9List s) = true := by
    decide +kernel
  have hnd : seed9List.Nodup := by decide
  intro s hs hgap
  have hmem : s ∈ List.range 144 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hchk s hmem
  rw [Bool.or_eq_true, hgap] at h1
  rcases h1 with hfalse | hmk
  · cases hfalse
  · exact canMake_sound hnd hmk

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

private lemma base3675_goodCov : GoodCov (3675 : ℕ).divisors 3375 := by
  have hchk : checkInsertChain 143 extra8List = true := by decide
  have hnd : extra8List.Nodup := by decide
  have hdisj : ∀ d ∈ extra8List, d ∉ seed9List.toFinset := by decide
  have hsum : 143 + extra8List.sum = 3375 := by decide
  have hcov := goodCov_chain seed9_goodCov hnd hdisj hchk
  rw [hsum] at hcov
  have hsub : seed9List.toFinset ∪ extra8List.toFinset ⊆ (3675 : ℕ).divisors := by
    have hall : (seed9List ++ extra8List).all (fun d => decide (3675 % d = 0 ∧ d ≠ 0)) = true := by
      decide
    intro d hd
    have hmem : d ∈ seed9List ++ extra8List := by
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
      exact List.mem_append.mpr hd
    have h1 := List.all_eq_true.mp hall d hmem
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro s hs hgap
  rcases hcov s hs hgap with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub hsub, hSsum⟩

private def win7List : List ℕ := [1, 3, 5, 15, 25, 37]

private lemma win7_cop : ∀ t, 40 ≤ t → t < 40 + 7 → HasSum (2775 : ℕ).divisors t := by
  have hchk : (List.range 7).all (fun k => canMake win7List (40 + k)) = true := by decide +kernel
  have hnd : win7List.Nodup := by decide
  have hsub : win7List.toFinset ⊆ (2775 : ℕ).divisors := by
    have hall : win7List.all (fun d => decide (2775 % d = 0 ∧ d ≠ 0)) = true := by decide
    intro d hd
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, by norm_num⟩
  intro t ht1 ht2
  have hmem : t - 40 ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hmk : canMake win7List t = true := by
    have h1 := List.all_eq_true.mp hchk (t - 40) hmem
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
    (hstep : W + 18 * p ≤ U)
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
      have hq_ge : 18 ≤ q := by
        have h1 : 18 * p ≤ s - W := by omega
        by_contra hlt
        have h2 : q + 1 ≤ 18 := by omega
        have h3 : p * q + p ≤ 18 * p := by nlinarith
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
        hasSum_image_mul hppos (ih q hq_le (isGap_false_of_ge18 hq_ge))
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
    (hcov : GoodCov m.divisors U) (hstep : 18 + 18 * p ≤ U) (e : ℕ) :
    GoodCov (m * p ^ e).divisors (U * p ^ e) :=
  goodCov_mul_div_prime_pow hm hp dvd_rfl hnd hcov
    (fun t ht1 ht2 => hcov t (by omega) (isGap_false_of_ge18 ht1)) hstep e


/- ### Part 3: Part A — Symbolic reduction to `Δ ∈ {2, 14}`, exponent collapse, and `candP` -/

private lemma two_mul_lt_sum_divisors {n : ℕ} (hab : n.Abundant) :
    2 * n < ∑ d ∈ n.divisors, d := by
  have hprop : n < ∑ d ∈ n.properDivisors, d := hab
  have hsum : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
    (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
  omega

private lemma not_dvd_75_7_37 {p a b : ℕ} (hp : p.Prime) (hlo : 241 ≤ p) :
    ¬ p ∣ 75 * 7 ^ a * 37 ^ b := by
  intro hd
  rcases hp.dvd_mul.mp hd with h1 | h37
  · rcases hp.dvd_mul.mp h1 with h75 | h7
    · rcases hp.dvd_mul.mp (show p ∣ 3 * 5 ^ 2 from h75) with h3 | h5
      · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := hp.dvd_of_dvd_pow h5; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp.dvd_of_dvd_pow h7; have := Nat.le_of_dvd (by norm_num) this; omega
  · have := hp.dvd_of_dvd_pow h37; have := Nat.le_of_dvd (by norm_num) this; omega

private lemma not_dvd_75_7_37_241 {p a b c : ℕ} (hp : p.Prime) (hlo : 243 ≤ p) :
    ¬ p ∣ 75 * 7 ^ a * 37 ^ b * 241 ^ c := by
  intro hd
  rcases hp.dvd_mul.mp hd with h1 | h241
  · exact not_dvd_75_7_37 hp (by omega) h1
  · have := hp.dvd_of_dvd_pow h241; have := Nat.le_of_dvd (by norm_num) this; omega

private lemma goodCov_prefix_3675 {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    GoodCov (75 * 7 ^ a * 37 ^ b).divisors (3375 * 7 ^ (a - 2) * 37 ^ b) := by
  have h37p : Nat.Prime 37 := by norm_num
  have h7p : Nat.Prime 7 := by norm_num
  have hcov1 : GoodCov (3675 * 37 ^ b).divisors (3375 * 37 ^ b) :=
    goodCov_mul_prime_pow (by norm_num) h37p (by decide) base3675_goodCov (by norm_num) b
  have h37_le : 37 ≤ 37 ^ b := base_le_pow (by norm_num) hb
  have hU1_ge : 3375 * 37 ≤ 3375 * 37 ^ b := Nat.mul_le_mul_left 3375 h37_le
  have hsub2775 : 2775 ∣ 3675 * 37 ^ b := by
    have hpow : 37 ^ b = 37 * 37 ^ (b - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
    refine ⟨49 * 37 ^ (b - 1), ?_⟩
    rw [hpow]; ring
  have hcov2 : GoodCov ((3675 * 37 ^ b) * 7 ^ (a - 2)).divisors ((3375 * 37 ^ b) * 7 ^ (a - 2)) :=
    goodCov_mul_div_prime_pow (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
      h7p hsub2775 (by decide) hcov1 win7_cop (by omega) (a - 2)
  have hm_eq : (3675 * 37 ^ b) * 7 ^ (a - 2) = 75 * 7 ^ a * 37 ^ b := by
    have h7a : 7 ^ a = 49 * 7 ^ (a - 2) := by
      have : a = (a - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [h7a]; ring
  have hU_eq : (3375 * 37 ^ b) * 7 ^ (a - 2) = 3375 * 7 ^ (a - 2) * 37 ^ b := by ring
  rwa [hm_eq, hU_eq] at hcov2

private lemma delta_le_U_of_bounds {s n U pLast aLast : ℕ}
    (hpLast_lo : 249 ≤ pLast)
    (hsig_eq : s * (pLast - 1) < 2 * pLast * n)
    (hUeq : 3675 * U = 3375 * n)
    (hab : 2 * n < s) :
    s - 2 * n ≤ U ∧ s - 2 * n < n := by
  have hΔ_lt : (s - 2 * n) * (pLast - 1) < 2 * n := by
    have h1 : (s - 2 * n) * (pLast - 1) + 2 * n * (pLast - 1) = s * (pLast - 1) := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : 2 * n * (pLast - 1) + 2 * n = 2 * pLast * n := by
      have : 2 * n * (pLast - 1) + 2 * n = 2 * n * ((pLast - 1) + 1) := by ring
      rw [this, Nat.sub_add_cancel (by omega)]; ring
    omega
  have h124 : (s - 2 * n) * 248 < 2 * n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : 248 ≤ pLast - 1)) hΔ_lt
  have h124' : 124 * (s - 2 * n) < n := by clear hUeq; omega
  have hmul : 3675 * (s - 2 * n) ≤ 3675 * U := by
    rw [hUeq]
    have h1 : 3675 * (s - 2 * n) ≤ 3375 * (124 * (s - 2 * n)) := by
      have : 3675 * (s - 2 * n) ≤ (3375 * 124) * (s - 2 * n) :=
        Nat.mul_le_mul_right _ (by norm_num)
      rw [← mul_assoc]; exact this
    have h2 : 3375 * (124 * (s - 2 * n)) ≤ 3375 * n := Nat.mul_le_mul_left 3375 (le_of_lt h124')
    exact le_trans h1 h2
  exact ⟨Nat.le_of_mul_le_mul_left hmul (by norm_num), by clear hUeq; omega⟩

private lemma mod4_of_sub_two_mul {s n : ℕ} (hab : 2 * n < s) (h4 : 4 ∣ s) (hodd : Odd n) :
    (s - 2 * n) % 4 = 2 := by
  rcases h4 with ⟨k, rfl⟩
  rcases hodd with ⟨m, rfl⟩
  omega

private lemma gap_mod4_eq_two {Δ : ℕ} (hgap : isGap Δ = true) (hmod4 : Δ % 4 = 2) :
    Δ = 2 ∨ Δ = 14 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases hgap with (rfl | rfl) | rfl <;> omega

private lemma delta_2_or_14_of_goodCov {n s U pLast : ℕ}
    (hn_pos : 0 < n) (hpLast_lo : 249 ≤ pLast)
    (hsig : ∑ d ∈ n.divisors, d = s)
    (hcov : GoodCov n.divisors U) (hUeq : 3675 * U = 3375 * n)
    (h4 : 4 ∣ s) (hodd : Odd n)
    (hsig_lt : s * (pLast - 1) < 2 * pLast * n)
    (hab : 2 * n < s) (hnp : ¬ n.Pseudoperfect) :
    ∃ Δ, 2 * n + Δ = s ∧ (Δ = 2 ∨ Δ = 14) := by
  rcases delta_le_U_of_bounds (aLast := 0) hpLast_lo hsig_lt hUeq hab with ⟨hΔ_le_U, hΔ_lt_n⟩
  have hgap : isGap (s - 2 * n) = true := by
    by_contra hng
    have hfalse : isGap (s - 2 * n) = false := Bool.eq_false_iff.mpr hng
    rcases hcov (s - 2 * n) hΔ_le_U hfalse with ⟨T, hTsub, hTsum⟩
    have hTprop : T ⊆ n.properDivisors :=
      subset_properDivisors_of_sum_lt hTsub (by omega)
    exact hnp (pseudoperfect_of_sub_eq hn_pos (by rwa [hsig]) hTprop (by rw [hsig, hTsum]))
  have hmod4 : (s - 2 * n) % 4 = 2 := mod4_of_sub_two_mul hab h4 hodd
  exact ⟨s - 2 * n, by omega, gap_mod4_eq_two hgap hmod4⟩

private lemma not_dvd3_not_dvd5_of_delta {s n Δ : ℕ}
    (hΔ : 2 * n + Δ = s) (hcases : Δ = 2 ∨ Δ = 14) (h3 : 3 ∣ n) (h5 : 5 ∣ n) :
    ¬ 3 ∣ s ∧ ¬ 5 ∣ s := by
  rcases h3 with ⟨k3, hk3⟩
  rcases h5 with ⟨k5, hk5⟩
  constructor
  · rintro ⟨m, hm⟩; rcases hcases with rfl | rfl <;> omega
  · rintro ⟨m, hm⟩; rcases hcases with rfl | rfl <;> omega

private lemma a_eq_4_or_6 {a : ℕ} (ha2 : 2 ≤ a) (ha7 : a < 7)
    (hnd3 : ¬ 3 ∣ sigmaPE 7 a) (hnd5 : ¬ 5 ∣ sigmaPE 7 a) :
    a = 4 ∨ a = 6 := by
  interval_cases a
  · exact absurd (by decide : 3 ∣ sigmaPE 7 2) hnd3
  · exact absurd (by decide : 5 ∣ sigmaPE 7 3) hnd5
  · exact Or.inl rfl
  · exact absurd (by decide : 3 ∣ sigmaPE 7 5) hnd3
  · exact Or.inr rfl

private lemma b_eq_1 {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b < 3)
    (hnd3 : ¬ 3 ∣ sigmaPE 37 b) : b = 1 := by
  interval_cases b
  · rfl
  · exact absurd (by decide : 3 ∣ sigmaPE 37 2) hnd3

private def candP (p : ℕ) : Bool :=
  p % 6 == 1 && p % 5 != 0 && p % 5 != 4 && p % 7 != 0 && p % 11 != 0 &&
  p % 13 != 0 && p % 17 != 0 && p % 19 != 0 && p % 23 != 0 && p % 29 != 0 &&
  p % 31 != 0 && p % 37 != 0

private lemma candP_of_prime {p : ℕ} (hp : p.Prime) (hlo : 243 ≤ p)
    (hnd3 : ¬ 3 ∣ (p + 1)) (hnd5 : ¬ 5 ∣ (p + 1)) :
    candP p = true ∧ p % 6 = 1 := by
  have hmod : ∀ q, 1 < q → q < 243 → p % q ≠ 0 := by
    intro q hq1 hq2 h0
    have hd := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2 <;> omega
  have h2 : p % 2 ≠ 0 := hmod 2 (by norm_num) (by norm_num)
  have h3 : p % 3 ≠ 0 := hmod 3 (by norm_num) (by norm_num)
  have h3' : p % 3 ≠ 2 := by intro h; apply hnd3; exact Nat.dvd_of_mod_eq_zero (by omega)
  have h6 : p % 6 = 1 := by omega
  have h5 : p % 5 ≠ 0 := hmod 5 (by norm_num) (by norm_num)
  have h5' : p % 5 ≠ 4 := by intro h; apply hnd5; exact Nat.dvd_of_mod_eq_zero (by omega)
  have h7 : p % 7 ≠ 0 := hmod 7 (by norm_num) (by norm_num)
  have h11 : p % 11 ≠ 0 := hmod 11 (by norm_num) (by norm_num)
  have h13 : p % 13 ≠ 0 := hmod 13 (by norm_num) (by norm_num)
  have h17 : p % 17 ≠ 0 := hmod 17 (by norm_num) (by norm_num)
  have h19 : p % 19 ≠ 0 := hmod 19 (by norm_num) (by norm_num)
  have h23 : p % 23 ≠ 0 := hmod 23 (by norm_num) (by norm_num)
  have h29 : p % 29 ≠ 0 := hmod 29 (by norm_num) (by norm_num)
  have h31 : p % 31 ≠ 0 := hmod 31 (by norm_num) (by norm_num)
  have h37 : p % 37 ≠ 0 := hmod 37 (by norm_num) (by norm_num)
  refine ⟨?_, h6⟩
  simp [candP, h6, h5, h5', h7, h11, h13, h17, h19, h23, h29, h31, h37]

private lemma odd_pow_of_odd {p e : ℕ} (hp : Odd p) : Odd (p ^ e) := hp.pow

/- ### Part 4: Executable stride-6 certificate and soundness proofs -/

private def checkDelta (M SM D lo delta : ℕ) : Bool :=
  if delta < SM && (SM - delta) % D == 0 then
    let q := (SM - delta) / D
    !(lo ≤ q && candP q && M * q < LIMIT)
  else
    true

private def checkLast1 (M SM lo : ℕ) : Bool :=
  if 2 * M ≤ SM then true
  else
    let D := 2 * M - SM
    if SM ≤ D * lo then true
    else checkDelta M SM D lo 2 && checkDelta M SM D lo 14

private lemma checkDelta_sound {M SM D lo delta q : ℕ}
    (hD_pos : 0 < D) (hq_pos : 0 < q) (hDq : D * q + delta = SM)
    (hq_ge : lo ≤ q) (hcand : candP q = true) (hsz : M * q < LIMIT)
    (hchk : checkDelta M SM D lo delta = true) : False := by
  have hlt : delta < SM := by
    have : 0 < D * q := Nat.mul_pos hD_pos hq_pos
    omega
  have hsub : SM - delta = D * q := by omega
  have hmod : (SM - delta) % D = 0 := by rw [hsub, Nat.mul_mod_right]
  have hdiv : (SM - delta) / D = q := by rw [hsub, Nat.mul_div_cancel_left q hD_pos]
  unfold checkDelta at hchk
  have hcond : (decide (delta < SM) && ((SM - delta) % D == 0)) = true := by
    simp [hlt, hmod]
  rw [if_pos hcond] at hchk
  dsimp only at hchk
  rw [hdiv] at hchk
  have htrue : (decide (lo ≤ q) && candP q && decide (M * q < LIMIT)) = true := by
    simp [hq_ge, hcand, hsz]
  rw [htrue] at hchk
  simp at hchk

private lemma checkLast1_sound {M SM lo q Δ : ℕ}
    (hDef : SM < 2 * M) (hq_pos : 0 < q) (hq_ge : lo ≤ q)
    (hcand : candP q = true) (hsz : M * q < LIMIT)
    (hΔ : 2 * (M * q) + Δ = SM * (q + 1)) (hΔ_cases : Δ = 2 ∨ Δ = 14)
    (hchk : checkLast1 M SM lo = true) : False := by
  unfold checkLast1 at hchk
  rw [if_neg (by omega : ¬ 2 * M ≤ SM)] at hchk
  dsimp only at hchk
  set D := 2 * M - SM
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hDq : D * q + Δ = SM := by
    have h1 : D * q + SM * q = 2 * M * q := by
      dsimp only [D]; rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : SM * (q + 1) = SM * q + SM := by ring
    have h3 : 2 * (M * q) = 2 * M * q := by ring
    omega
  have hDlo : D * lo < SM := by
    have hle : D * lo ≤ D * q := Nat.mul_le_mul_left D hq_ge
    rcases hΔ_cases with rfl | rfl <;> omega
  rw [if_neg (by omega : ¬ SM ≤ D * lo)] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hΔ_cases with rfl | rfl
  · exact checkDelta_sound hD_pos hq_pos hDq hq_ge hcand hsz hchk.1
  · exact checkDelta_sound hD_pos hq_pos hDq hq_ge hcand hsz hchk.2

private lemma ratio_mono_step {a b : ℕ} (hab : a ≤ b) :
    a * (b + 1) ≤ b * (a + 1) := by
  nlinarith

private lemma stop2_mono {M SM r p : ℕ} (hr : 0 < r) (hrp : r ≤ p)
    (h : SM * (r + 1) * (r + 7) ≤ 2 * M * r * (r + 6) ∨ LIMIT ≤ M * r * (r + 6)) :
    SM * (p + 1) * (p + 7) ≤ 2 * M * p * (p + 6) ∨ LIMIT ≤ M * p * (p + 6) := by
  rcases h with h1 | h2
  · left
    have ha : r * (p + 1) ≤ p * (r + 1) := ratio_mono_step hrp
    have hb : (r + 6) * (p + 7) ≤ (p + 6) * (r + 7) := ratio_mono_step (by omega)
    have hprod : (r * (r + 6)) * ((p + 1) * (p + 7)) ≤ (p * (p + 6)) * ((r + 1) * (r + 7)) := by
      have := Nat.mul_le_mul ha hb
      linarith
    have hmul : SM * (p + 1) * (p + 7) * (r * (r + 6)) ≤ 2 * M * p * (p + 6) * (r * (r + 6)) := by
      calc SM * (p + 1) * (p + 7) * (r * (r + 6))
          = SM * ((r * (r + 6)) * ((p + 1) * (p + 7))) := by ring
        _ ≤ SM * ((p * (p + 6)) * ((r + 1) * (r + 7))) := Nat.mul_le_mul_left SM hprod
        _ = (SM * (r + 1) * (r + 7)) * (p * (p + 6)) := by ring
        _ ≤ (2 * M * r * (r + 6)) * (p * (p + 6)) := Nat.mul_le_mul_right _ h1
        _ = 2 * M * p * (p + 6) * (r * (r + 6)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hr (by omega))
  · right
    exact le_trans h2 (Nat.mul_le_mul (Nat.mul_le_mul_left M hrp) (by omega))

private lemma stop3_mono {M SM r p : ℕ} (hr : 0 < r) (hrp : r ≤ p)
    (h : SM * (r + 1) * (r + 7) * (r + 13) ≤ 2 * M * r * (r + 6) * (r + 12) ∨
         LIMIT ≤ M * r * (r + 6) * (r + 12)) :
    SM * (p + 1) * (p + 7) * (p + 13) ≤ 2 * M * p * (p + 6) * (p + 12) ∨
    LIMIT ≤ M * p * (p + 6) * (p + 12) := by
  rcases h with h1 | h2
  · left
    have ha : r * (p + 1) ≤ p * (r + 1) := ratio_mono_step hrp
    have hb : (r + 6) * (p + 7) ≤ (p + 6) * (r + 7) := ratio_mono_step (by omega)
    have hc : (r + 12) * (p + 13) ≤ (p + 12) * (r + 13) := ratio_mono_step (by omega)
    have hprod : (r * (r + 6) * (r + 12)) * ((p + 1) * (p + 7) * (p + 13)) ≤
        (p * (p + 6) * (p + 12)) * ((r + 1) * (r + 7) * (r + 13)) := by
      have hab := Nat.mul_le_mul ha hb
      have habc := Nat.mul_le_mul hab hc
      linarith
    have hmul : SM * (p + 1) * (p + 7) * (p + 13) * (r * (r + 6) * (r + 12)) ≤
        2 * M * p * (p + 6) * (p + 12) * (r * (r + 6) * (r + 12)) := by
      calc SM * (p + 1) * (p + 7) * (p + 13) * (r * (r + 6) * (r + 12))
          = SM * ((r * (r + 6) * (r + 12)) * ((p + 1) * (p + 7) * (p + 13))) := by ring
        _ ≤ SM * ((p * (p + 6) * (p + 12)) * ((r + 1) * (r + 7) * (r + 13))) :=
            Nat.mul_le_mul_left SM hprod
        _ = (SM * (r + 1) * (r + 7) * (r + 13)) * (p * (p + 6) * (p + 12)) := by ring
        _ ≤ (2 * M * r * (r + 6) * (r + 12)) * (p * (p + 6) * (p + 12)) :=
            Nat.mul_le_mul_right _ h1
        _ = 2 * M * p * (p + 6) * (p + 12) * (r * (r + 6) * (r + 12)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.mul_pos hr (by omega)) (by omega))
  · right
    exact le_trans h2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hrp) (by omega)) (by omega))

private lemma stop4_mono {M SM r p : ℕ} (hr : 0 < r) (hrp : r ≤ p)
    (h : SM * (r + 1) * (r + 7) * (r + 13) * (r + 19) ≤ 2 * M * r * (r + 6) * (r + 12) * (r + 18) ∨
         LIMIT ≤ M * r * (r + 6) * (r + 12) * (r + 18)) :
    SM * (p + 1) * (p + 7) * (p + 13) * (p + 19) ≤ 2 * M * p * (p + 6) * (p + 12) * (p + 18) ∨
    LIMIT ≤ M * p * (p + 6) * (p + 12) * (p + 18) := by
  rcases h with h1 | h2
  · left
    have ha : r * (p + 1) ≤ p * (r + 1) := ratio_mono_step hrp
    have hb : (r + 6) * (p + 7) ≤ (p + 6) * (r + 7) := ratio_mono_step (by omega)
    have hc : (r + 12) * (p + 13) ≤ (p + 12) * (r + 13) := ratio_mono_step (by omega)
    have hd : (r + 18) * (p + 19) ≤ (p + 18) * (r + 19) := ratio_mono_step (by omega)
    have hprod : (r * (r + 6) * (r + 12) * (r + 18)) * ((p + 1) * (p + 7) * (p + 13) * (p + 19)) ≤
        (p * (p + 6) * (p + 12) * (p + 18)) * ((r + 1) * (r + 7) * (r + 13) * (r + 19)) := by
      have hab := Nat.mul_le_mul ha hb
      have hcd := Nat.mul_le_mul hc hd
      have habcd := Nat.mul_le_mul hab hcd
      linarith
    have hmul : SM * (p + 1) * (p + 7) * (p + 13) * (p + 19) * (r * (r + 6) * (r + 12) * (r + 18)) ≤
        2 * M * p * (p + 6) * (p + 12) * (p + 18) * (r * (r + 6) * (r + 12) * (r + 18)) := by
      calc SM * (p + 1) * (p + 7) * (p + 13) * (p + 19) * (r * (r + 6) * (r + 12) * (r + 18))
          = SM * ((r * (r + 6) * (r + 12) * (r + 18)) * ((p + 1) * (p + 7) * (p + 13) * (p + 19))) := by ring
        _ ≤ SM * ((p * (p + 6) * (p + 12) * (p + 18)) * ((r + 1) * (r + 7) * (r + 13) * (r + 19))) :=
            Nat.mul_le_mul_left SM hprod
        _ = (SM * (r + 1) * (r + 7) * (r + 13) * (r + 19)) * (p * (p + 6) * (p + 12) * (p + 18)) := by ring
        _ ≤ (2 * M * r * (r + 6) * (r + 12) * (r + 18)) * (p * (p + 6) * (p + 12) * (p + 18)) :=
            Nat.mul_le_mul_right _ h1
        _ = 2 * M * p * (p + 6) * (p + 12) * (p + 18) * (r * (r + 6) * (r + 12) * (r + 18)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr (by omega)) (by omega)) (by omega))
  · right
    exact le_trans h2
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hrp) (by omega)) (by omega)) (by omega))

private lemma stop5_mono {M SM r p : ℕ} (hr : 0 < r) (hrp : r ≤ p)
    (h : SM * (r + 1) * (r + 7) * (r + 13) * (r + 19) * (r + 25) ≤
           2 * M * r * (r + 6) * (r + 12) * (r + 18) * (r + 24) ∨
         LIMIT ≤ M * r * (r + 6) * (r + 12) * (r + 18) * (r + 24)) :
    SM * (p + 1) * (p + 7) * (p + 13) * (p + 19) * (p + 25) ≤
      2 * M * p * (p + 6) * (p + 12) * (p + 18) * (p + 24) ∨
    LIMIT ≤ M * p * (p + 6) * (p + 12) * (p + 18) * (p + 24) := by
  rcases h with h1 | h2
  · left
    have ha : r * (p + 1) ≤ p * (r + 1) := ratio_mono_step hrp
    have hb : (r + 6) * (p + 7) ≤ (p + 6) * (r + 7) := ratio_mono_step (by omega)
    have hc : (r + 12) * (p + 13) ≤ (p + 12) * (r + 13) := ratio_mono_step (by omega)
    have hd : (r + 18) * (p + 19) ≤ (p + 18) * (r + 19) := ratio_mono_step (by omega)
    have he : (r + 24) * (p + 25) ≤ (p + 24) * (r + 25) := ratio_mono_step (by omega)
    have hprod : (r * (r + 6) * (r + 12) * (r + 18) * (r + 24)) *
          ((p + 1) * (p + 7) * (p + 13) * (p + 19) * (p + 25)) ≤
        (p * (p + 6) * (p + 12) * (p + 18) * (p + 24)) *
          ((r + 1) * (r + 7) * (r + 13) * (r + 19) * (r + 25)) := by
      have hab := Nat.mul_le_mul ha hb
      have hcd := Nat.mul_le_mul hc hd
      have habcd := Nat.mul_le_mul hab hcd
      have habcde := Nat.mul_le_mul habcd he
      linarith
    have hmul : SM * (p + 1) * (p + 7) * (p + 13) * (p + 19) * (p + 25) *
          (r * (r + 6) * (r + 12) * (r + 18) * (r + 24)) ≤
        2 * M * p * (p + 6) * (p + 12) * (p + 18) * (p + 24) *
          (r * (r + 6) * (r + 12) * (r + 18) * (r + 24)) := by
      calc SM * (p + 1) * (p + 7) * (p + 13) * (p + 19) * (p + 25) *
            (r * (r + 6) * (r + 12) * (r + 18) * (r + 24))
          = SM * ((r * (r + 6) * (r + 12) * (r + 18) * (r + 24)) *
              ((p + 1) * (p + 7) * (p + 13) * (p + 19) * (p + 25))) := by ring
        _ ≤ SM * ((p * (p + 6) * (p + 12) * (p + 18) * (p + 24)) *
              ((r + 1) * (r + 7) * (r + 13) * (r + 19) * (r + 25))) :=
            Nat.mul_le_mul_left SM hprod
        _ = (SM * (r + 1) * (r + 7) * (r + 13) * (r + 19) * (r + 25)) *
              (p * (p + 6) * (p + 12) * (p + 18) * (p + 24)) := by ring
        _ ≤ (2 * M * r * (r + 6) * (r + 12) * (r + 18) * (r + 24)) *
              (p * (p + 6) * (p + 12) * (p + 18) * (p + 24)) :=
            Nat.mul_le_mul_right _ h1
        _ = 2 * M * p * (p + 6) * (p + 12) * (p + 18) * (p + 24) *
              (r * (r + 6) * (r + 12) * (r + 18) * (r + 24)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr (by omega)) (by omega)) (by omega)) (by omega))
  · right
    exact le_trans h2
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hrp) (by omega)) (by omega)) (by omega)) (by omega))

private def stop2 (M SM p : ℕ) : Bool :=
  decide (SM * (p + 1) * (p + 7) ≤ 2 * M * p * (p + 6)) || decide (LIMIT ≤ M * p * (p + 6))

private def stop3 (M SM p : ℕ) : Bool :=
  decide (SM * (p + 1) * (p + 7) * (p + 13) ≤ 2 * M * p * (p + 6) * (p + 12)) ||
  decide (LIMIT ≤ M * p * (p + 6) * (p + 12))

private def stop4 (M SM p : ℕ) : Bool :=
  decide (SM * (p + 1) * (p + 7) * (p + 13) * (p + 19) ≤ 2 * M * p * (p + 6) * (p + 12) * (p + 18)) ||
  decide (LIMIT ≤ M * p * (p + 6) * (p + 12) * (p + 18))

private def stop5 (M SM p : ℕ) : Bool :=
  decide (SM * (p + 1) * (p + 7) * (p + 13) * (p + 19) * (p + 25) ≤
    2 * M * p * (p + 6) * (p + 12) * (p + 18) * (p + 24)) ||
  decide (LIMIT ≤ M * p * (p + 6) * (p + 12) * (p + 18) * (p + 24))

private lemma stop2_false_of_ab {M SM p1 p2 : ℕ}
    (hp1 : 0 < p1) (hp12 : p1 + 6 ≤ p2)
    (hsz : M * p1 * p2 < LIMIT)
    (hab : 2 * (M * p1 * p2) < SM * (p1 + 1) * (p2 + 1)) :
    stop2 M SM p1 = false := by
  have hsz1 : M * p1 * (p1 + 6) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (M * p1) hp12) hsz
  have hrat : (p1 + 6) * (p2 + 1) ≤ p2 * (p1 + 7) := ratio_mono_step hp12
  have hab1 : 2 * M * p1 * (p1 + 6) < SM * (p1 + 1) * (p1 + 7) := by
    have hmul : 2 * M * p1 * (p1 + 6) * p2 < SM * (p1 + 1) * (p1 + 7) * p2 := by
      calc 2 * M * p1 * (p1 + 6) * p2
          = 2 * (M * p1 * p2) * (p1 + 6) := by ring
        _ < SM * (p1 + 1) * (p2 + 1) * (p1 + 6) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = SM * (p1 + 1) * ((p1 + 6) * (p2 + 1)) := by ring
        _ ≤ SM * (p1 + 1) * (p2 * (p1 + 7)) := Nat.mul_le_mul_left _ hrat
        _ = SM * (p1 + 1) * (p1 + 7) * p2 := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  simp only [stop2, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨by omega, by omega⟩

private lemma stop3_false_of_ab {M SM p1 p2 p3 : ℕ}
    (hp1 : 0 < p1) (hp12 : p1 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3)
    (hsz : M * p1 * p2 * p3 < LIMIT)
    (hab : 2 * (M * p1 * p2 * p3) < SM * (p1 + 1) * (p2 + 1) * (p3 + 1)) :
    stop3 M SM p1 = false := by
  have hp13 : p1 + 12 ≤ p3 := by omega
  have hsz1 : M * p1 * (p1 + 6) * (p1 + 12) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left (M * p1) hp12) hp13) hsz
  have hr2 : (p1 + 6) * (p2 + 1) ≤ p2 * (p1 + 7) := ratio_mono_step hp12
  have hr3 : (p1 + 12) * (p3 + 1) ≤ p3 * (p1 + 13) := ratio_mono_step hp13
  have hr23 : ((p1 + 6) * (p1 + 12)) * ((p2 + 1) * (p3 + 1)) ≤ (p2 * p3) * ((p1 + 7) * (p1 + 13)) := by
    have := Nat.mul_le_mul hr2 hr3; linarith
  have hab1 : 2 * M * p1 * (p1 + 6) * (p1 + 12) < SM * (p1 + 1) * (p1 + 7) * (p1 + 13) := by
    have hmul : 2 * M * p1 * (p1 + 6) * (p1 + 12) * (p2 * p3) <
        SM * (p1 + 1) * (p1 + 7) * (p1 + 13) * (p2 * p3) := by
      calc 2 * M * p1 * (p1 + 6) * (p1 + 12) * (p2 * p3)
          = 2 * (M * p1 * p2 * p3) * ((p1 + 6) * (p1 + 12)) := by ring
        _ < SM * (p1 + 1) * (p2 + 1) * (p3 + 1) * ((p1 + 6) * (p1 + 12)) :=
            Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega) (by omega))
        _ = SM * (p1 + 1) * (((p1 + 6) * (p1 + 12)) * ((p2 + 1) * (p3 + 1))) := by ring
        _ ≤ SM * (p1 + 1) * ((p2 * p3) * ((p1 + 7) * (p1 + 13))) := Nat.mul_le_mul_left _ hr23
        _ = SM * (p1 + 1) * (p1 + 7) * (p1 + 13) * (p2 * p3) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  simp only [stop3, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨by omega, by omega⟩

private lemma stop4_false_of_ab {M SM p1 p2 p3 p4 : ℕ}
    (hp1 : 0 < p1) (hp12 : p1 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hsz : M * p1 * p2 * p3 * p4 < LIMIT)
    (hab : 2 * (M * p1 * p2 * p3 * p4) < SM * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) :
    stop4 M SM p1 = false := by
  have hp13 : p1 + 12 ≤ p3 := by omega
  have hp14 : p1 + 18 ≤ p4 := by omega
  have hsz1 : M * p1 * (p1 + 6) * (p1 + 12) * (p1 + 18) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (M * p1) hp12) hp13) hp14) hsz
  have hr2 : (p1 + 6) * (p2 + 1) ≤ p2 * (p1 + 7) := ratio_mono_step hp12
  have hr3 : (p1 + 12) * (p3 + 1) ≤ p3 * (p1 + 13) := ratio_mono_step hp13
  have hr4 : (p1 + 18) * (p4 + 1) ≤ p4 * (p1 + 19) := ratio_mono_step hp14
  have hr234 : ((p1 + 6) * (p1 + 12) * (p1 + 18)) * ((p2 + 1) * (p3 + 1) * (p4 + 1)) ≤
      (p2 * p3 * p4) * ((p1 + 7) * (p1 + 13) * (p1 + 19)) := by
    have h23 := Nat.mul_le_mul hr2 hr3
    have h234 := Nat.mul_le_mul h23 hr4
    linarith
  have hab1 : 2 * M * p1 * (p1 + 6) * (p1 + 12) * (p1 + 18) <
      SM * (p1 + 1) * (p1 + 7) * (p1 + 13) * (p1 + 19) := by
    have hmul : 2 * M * p1 * (p1 + 6) * (p1 + 12) * (p1 + 18) * (p2 * p3 * p4) <
        SM * (p1 + 1) * (p1 + 7) * (p1 + 13) * (p1 + 19) * (p2 * p3 * p4) := by
      calc 2 * M * p1 * (p1 + 6) * (p1 + 12) * (p1 + 18) * (p2 * p3 * p4)
          = 2 * (M * p1 * p2 * p3 * p4) * ((p1 + 6) * (p1 + 12) * (p1 + 18)) := by ring
        _ < SM * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * ((p1 + 6) * (p1 + 12) * (p1 + 18)) :=
            Nat.mul_lt_mul_of_pos_right hab
              (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        _ = SM * (p1 + 1) * (((p1 + 6) * (p1 + 12) * (p1 + 18)) * ((p2 + 1) * (p3 + 1) * (p4 + 1))) := by ring
        _ ≤ SM * (p1 + 1) * ((p2 * p3 * p4) * ((p1 + 7) * (p1 + 13) * (p1 + 19))) :=
            Nat.mul_le_mul_left _ hr234
        _ = SM * (p1 + 1) * (p1 + 7) * (p1 + 13) * (p1 + 19) * (p2 * p3 * p4) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  simp only [stop4, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨by omega, by omega⟩

private lemma stop5_false_of_ab {M SM p1 p2 p3 p4 p5 : ℕ}
    (hp1 : 0 < p1) (hp12 : p1 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3)
    (hp34 : p3 + 6 ≤ p4) (hp45 : p4 + 6 ≤ p5)
    (hsz : M * p1 * p2 * p3 * p4 * p5 < LIMIT)
    (hab : 2 * (M * p1 * p2 * p3 * p4 * p5) <
      SM * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) :
    stop5 M SM p1 = false := by
  have hp13 : p1 + 12 ≤ p3 := by omega
  have hp14 : p1 + 18 ≤ p4 := by omega
  have hp15 : p1 + 24 ≤ p5 := by omega
  have hsz1 : M * p1 * (p1 + 6) * (p1 + 12) * (p1 + 18) * (p1 + 24) < LIMIT :=
    lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (M * p1) hp12) hp13) hp14) hp15)
      hsz
  have hr2 : (p1 + 6) * (p2 + 1) ≤ p2 * (p1 + 7) := ratio_mono_step hp12
  have hr3 : (p1 + 12) * (p3 + 1) ≤ p3 * (p1 + 13) := ratio_mono_step hp13
  have hr4 : (p1 + 18) * (p4 + 1) ≤ p4 * (p1 + 19) := ratio_mono_step hp14
  have hr5 : (p1 + 24) * (p5 + 1) ≤ p5 * (p1 + 25) := ratio_mono_step hp15
  have hr2345 : ((p1 + 6) * (p1 + 12) * (p1 + 18) * (p1 + 24)) *
        ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
      (p2 * p3 * p4 * p5) * ((p1 + 7) * (p1 + 13) * (p1 + 19) * (p1 + 25)) := by
    have h23 := Nat.mul_le_mul hr2 hr3
    have h45 := Nat.mul_le_mul hr4 hr5
    have h2345 := Nat.mul_le_mul h23 h45
    linarith
  have hab1 : 2 * M * p1 * (p1 + 6) * (p1 + 12) * (p1 + 18) * (p1 + 24) <
      SM * (p1 + 1) * (p1 + 7) * (p1 + 13) * (p1 + 19) * (p1 + 25) := by
    have hmul : 2 * M * p1 * (p1 + 6) * (p1 + 12) * (p1 + 18) * (p1 + 24) * (p2 * p3 * p4 * p5) <
        SM * (p1 + 1) * (p1 + 7) * (p1 + 13) * (p1 + 19) * (p1 + 25) * (p2 * p3 * p4 * p5) := by
      calc 2 * M * p1 * (p1 + 6) * (p1 + 12) * (p1 + 18) * (p1 + 24) * (p2 * p3 * p4 * p5)
          = 2 * (M * p1 * p2 * p3 * p4 * p5) * ((p1 + 6) * (p1 + 12) * (p1 + 18) * (p1 + 24)) := by ring
        _ < SM * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) *
              ((p1 + 6) * (p1 + 12) * (p1 + 18) * (p1 + 24)) :=
            Nat.mul_lt_mul_of_pos_right hab
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
        _ = SM * (p1 + 1) * (((p1 + 6) * (p1 + 12) * (p1 + 18) * (p1 + 24)) *
              ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) := by ring
        _ ≤ SM * (p1 + 1) * ((p2 * p3 * p4 * p5) *
              ((p1 + 7) * (p1 + 13) * (p1 + 19) * (p1 + 25))) :=
            Nat.mul_le_mul_left _ hr2345
        _ = SM * (p1 + 1) * (p1 + 7) * (p1 + 13) * (p1 + 19) * (p1 + 25) * (p2 * p3 * p4 * p5) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  simp only [stop5, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨by omega, by omega⟩

private lemma stop2_true_imp_ge {M SM r p : ℕ} (hr : 0 < r) (hrp : r ≤ p)
    (h : stop2 M SM r = true) : stop2 M SM p = true := by
  simp only [stop2, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact stop2_mono hr hrp h

private lemma stop3_true_imp_ge {M SM r p : ℕ} (hr : 0 < r) (hrp : r ≤ p)
    (h : stop3 M SM r = true) : stop3 M SM p = true := by
  simp only [stop3, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact stop3_mono hr hrp h

private lemma stop4_true_imp_ge {M SM r p : ℕ} (hr : 0 < r) (hrp : r ≤ p)
    (h : stop4 M SM r = true) : stop4 M SM p = true := by
  simp only [stop4, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact stop4_mono hr hrp h

private lemma stop5_true_imp_ge {M SM r p : ℕ} (hr : 0 < r) (hrp : r ≤ p)
    (h : stop5 M SM r = true) : stop5 M SM p = true := by
  simp only [stop5, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact stop5_mono hr hrp h

/- #### Generic blocked stride-6 loop soundness -/

private def checkStepBlock (stopF bodyF : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, p =>
    if stopF p then true
    else (if candP p then bodyF p else true) && checkStepBlock stopF bodyF k (p + 6)

private def checkStepBlocks (stopF bodyF : ℕ → Bool) (blk : ℕ) : ℕ → ℕ → Bool
  | 0, p => stopF p
  | b + 1, p =>
    if stopF p then true
    else checkStepBlock stopF bodyF blk p && checkStepBlocks stopF bodyF blk b (p + 6 * blk)

private lemma checkStepBlock_sound {stopF bodyF : ℕ → Bool}
    (hmono : ∀ r p, 0 < r → r ≤ p → stopF r = true → stopF p = true)
    {k p q : ℕ} (hp_pos : 0 < p) (hge : p ≤ q) (hlt : q < p + 6 * k)
    (hmod : q % 6 = p % 6)
    (hchk : checkStepBlock stopF bodyF k p = true)
    (hns : stopF q = false) (hcand : candP q = true) :
    bodyF q = true := by
  induction k generalizing p with
  | zero => omega
  | succ m ih =>
    unfold checkStepBlock at hchk
    by_cases hs : stopF p = true
    · exact absurd (hmono p q hp_pos hge hs) (by rw [hns]; decide)
    · rw [if_neg hs] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases heq : q = p
      · subst heq; rw [if_pos hcand] at hchk; exact hchk.1
      · exact ih (by omega) (by omega) (by omega) (by omega) hchk.2

private lemma checkStepBlocks_sound {stopF bodyF : ℕ → Bool}
    (hmono : ∀ r p, 0 < r → r ≤ p → stopF r = true → stopF p = true)
    {blk b p q : ℕ} (hp_pos : 0 < p) (hge : p ≤ q) (hmod : q % 6 = p % 6)
    (hchk : checkStepBlocks stopF bodyF blk b p = true)
    (hns : stopF q = false) (hcand : candP q = true) :
    bodyF q = true := by
  induction b generalizing p with
  | zero =>
    unfold checkStepBlocks at hchk
    exact absurd (hmono p q hp_pos hge hchk) (by rw [hns]; decide)
  | succ m ih =>
    unfold checkStepBlocks at hchk
    by_cases hs : stopF p = true
    · exact absurd (hmono p q hp_pos hge hs) (by rw [hns]; decide)
    · rw [if_neg hs] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hlt : q < p + 6 * blk
      · exact checkStepBlock_sound hmono hp_pos hge hlt hmod hchk.1 hns hcand
      · exact ih (by omega) (by omega) (by omega) hchk.2

/- #### Concrete tail walkers (levels 2, 3, 4) and `candsStep6` sharding -/

private def check2Tail (M SM lo : ℕ) : Bool :=
  if 2 * M ≤ SM then true
  else checkStepBlocks (stop2 M SM) (fun p => checkLast1 (M * p) (SM * (p + 1)) (p + 6)) 64 6 lo

private def check3Tail (M SM lo : ℕ) : Bool :=
  if 2 * M ≤ SM then true
  else checkStepBlocks (stop3 M SM) (fun p => check2Tail (M * p) (SM * (p + 1)) (p + 6)) 16 12 lo

private def check4Tail (M SM lo : ℕ) : Bool :=
  if 2 * M ≤ SM then true
  else checkStepBlocks (stop4 M SM) (fun p => check3Tail (M * p) (SM * (p + 1)) (p + 6)) 16 6 lo

private def candsStep6 (start : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let rest := candsStep6 (start + 6) n
    if candP start then start :: rest else rest

private lemma mem_candsStep6 {start n p : ℕ}
    (hge : start ≤ p) (hlt : p < start + 6 * n) (hmod : p % 6 = start % 6)
    (hpred : candP p = true) : p ∈ candsStep6 start n := by
  induction n generalizing start with
  | zero => omega
  | succ k ih =>
    unfold candsStep6
    dsimp only
    by_cases heq : p = start
    · subst heq; rw [if_pos hpred]; exact List.mem_cons_self
    · have hge' : start + 6 ≤ p := by omega
      have hmem := ih hge' (by omega) (by omega)
      split_ifs
      · exact List.mem_cons_of_mem _ hmem
      · exact hmem

private def check3List (M SM : ℕ) (cs : List ℕ) : Bool :=
  cs.all (fun p => check3Tail (M * p) (SM * (p + 1)) (p + 6))

private def check4List (M SM : ℕ) (cs : List ℕ) : Bool :=
  cs.all (fun p => check4Tail (M * p) (SM * (p + 1)) (p + 6))

private lemma check2Tail_sound {M SM lo p1 p2 Δ : ℕ}
    (hDef0 : SM < 2 * M) (hDef1 : SM * (p1 + 1) < 2 * (M * p1))
    (hlo_pos : 0 < lo) (hp1_ge : lo ≤ p1) (hp1_mod : p1 % 6 = lo % 6)
    (hp1_cand : candP p1 = true) (hp12 : p1 + 6 ≤ p2) (hp2_cand : candP p2 = true)
    (hsz : M * p1 * p2 < LIMIT)
    (hΔ : 2 * (M * p1 * p2) + Δ = SM * (p1 + 1) * (p2 + 1)) (hΔ_cases : Δ = 2 ∨ Δ = 14)
    (hchk : check2Tail M SM lo = true) : False := by
  unfold check2Tail at hchk
  rw [if_neg (by omega : ¬ 2 * M ≤ SM)] at hchk
  have hab : 2 * (M * p1 * p2) < SM * (p1 + 1) * (p2 + 1) := by
    rcases hΔ_cases with rfl | rfl <;> omega
  have hns : stop2 M SM p1 = false := stop2_false_of_ab (by omega) hp12 hsz hab
  have h1 := checkStepBlocks_sound
    (fun r p hr hrp => stop2_true_imp_ge hr hrp) hlo_pos hp1_ge hp1_mod hchk hns hp1_cand
  exact checkLast1_sound hDef1 (by omega) hp12 hp2_cand hsz hΔ hΔ_cases h1

private lemma check3Tail_sound {M SM lo p1 p2 p3 Δ : ℕ}
    (hDef0 : SM < 2 * M) (hDef1 : SM * (p1 + 1) < 2 * (M * p1))
    (hDef2 : SM * (p1 + 1) * (p2 + 1) < 2 * (M * p1 * p2))
    (hlo_pos : 0 < lo) (hp1_ge : lo ≤ p1) (hp1_mod : p1 % 6 = lo % 6)
    (hp1_cand : candP p1 = true)
    (hp12 : p1 + 6 ≤ p2) (hp2_mod : p2 % 6 = p1 % 6) (hp2_cand : candP p2 = true)
    (hp23 : p2 + 6 ≤ p3) (hp3_cand : candP p3 = true)
    (hsz : M * p1 * p2 * p3 < LIMIT)
    (hΔ : 2 * (M * p1 * p2 * p3) + Δ = SM * (p1 + 1) * (p2 + 1) * (p3 + 1))
    (hΔ_cases : Δ = 2 ∨ Δ = 14)
    (hchk : check3Tail M SM lo = true) : False := by
  unfold check3Tail at hchk
  rw [if_neg (by omega : ¬ 2 * M ≤ SM)] at hchk
  have hab : 2 * (M * p1 * p2 * p3) < SM * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
    rcases hΔ_cases with rfl | rfl <;> omega
  have hns : stop3 M SM p1 = false := stop3_false_of_ab (by omega) hp12 hp23 hsz hab
  have h2 := checkStepBlocks_sound
    (fun r p hr hrp => stop3_true_imp_ge hr hrp) hlo_pos hp1_ge hp1_mod hchk hns hp1_cand
  exact check2Tail_sound hDef1 hDef2 (by omega) hp12 (by omega) hp2_cand hp23 hp3_cand hsz hΔ hΔ_cases h2

private lemma check4Tail_sound {M SM lo p1 p2 p3 p4 Δ : ℕ}
    (hDef0 : SM < 2 * M) (hDef1 : SM * (p1 + 1) < 2 * (M * p1))
    (hDef2 : SM * (p1 + 1) * (p2 + 1) < 2 * (M * p1 * p2))
    (hDef3 : SM * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M * p1 * p2 * p3))
    (hlo_pos : 0 < lo) (hp1_ge : lo ≤ p1) (hp1_mod : p1 % 6 = lo % 6)
    (hp1_cand : candP p1 = true)
    (hp12 : p1 + 6 ≤ p2) (hp2_mod : p2 % 6 = p1 % 6) (hp2_cand : candP p2 = true)
    (hp23 : p2 + 6 ≤ p3) (hp3_mod : p3 % 6 = p2 % 6) (hp3_cand : candP p3 = true)
    (hp34 : p3 + 6 ≤ p4) (hp4_cand : candP p4 = true)
    (hsz : M * p1 * p2 * p3 * p4 < LIMIT)
    (hΔ : 2 * (M * p1 * p2 * p3 * p4) + Δ = SM * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hΔ_cases : Δ = 2 ∨ Δ = 14)
    (hchk : check4Tail M SM lo = true) : False := by
  unfold check4Tail at hchk
  rw [if_neg (by omega : ¬ 2 * M ≤ SM)] at hchk
  have hab : 2 * (M * p1 * p2 * p3 * p4) < SM * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    rcases hΔ_cases with rfl | rfl <;> omega
  have hns : stop4 M SM p1 = false := stop4_false_of_ab (by omega) hp12 hp23 hp34 hsz hab
  have h3 := checkStepBlocks_sound
    (fun r p hr hrp => stop4_true_imp_ge hr hrp) hlo_pos hp1_ge hp1_mod hchk hns hp1_cand
  exact check3Tail_sound hDef1 hDef2 hDef3 (by omega) hp12 (by omega) hp2_cand hp23
    (by omega) hp3_cand hp34 hp4_cand hsz hΔ hΔ_cases h3

/- ### Part 5: Balanced `decide +kernel` shards for Branch 1 and Branch 2 -/

private def M1_4 : ℕ := 1605728775
private def SM1_4 : ℕ := 3193991504
private def M1_6 : ℕ := 78680709975
private def SM1_6 : ℕ := 156514706128

private def M2_4 : ℕ := 6662775
private def SM2_4 : ℕ := 13198312
private def M2_6 : ℕ := 326475975
private def SM2_6 : ℕ := 646754984

-- Branch 1 (`a = 6`)
private lemma cert_b1_a6 : check4Tail M1_6 SM1_6 247 = true := by decide +kernel

-- Branch 1 (`a = 4`): stop at 727 + 7 balanced `candsStep6` shards covering [247, 727)
private lemma cert_b1_a4_stop : stop4 M1_4 SM1_4 727 = true := by decide +kernel
private lemma cert_b1_a4_s1 : check3List M1_4 SM1_4 (candsStep6 247 6) = true := by decide +kernel
private lemma cert_b1_a4_s2 : check3List M1_4 SM1_4 (candsStep6 283 5) = true := by decide +kernel
private lemma cert_b1_a4_s3 : check3List M1_4 SM1_4 (candsStep6 313 4) = true := by decide +kernel
private lemma cert_b1_a4_s4 : check3List M1_4 SM1_4 (candsStep6 337 6) = true := by decide +kernel
private lemma cert_b1_a4_s5 : check3List M1_4 SM1_4 (candsStep6 373 8) = true := by decide +kernel
private lemma cert_b1_a4_s6 : check3List M1_4 SM1_4 (candsStep6 421 7) = true := by decide +kernel
private lemma cert_b1_a4_s7 : check3List M1_4 SM1_4 (candsStep6 463 44) = true := by decide +kernel

-- Branch 2 (`a = 6`)
private lemma cert_b2_a6_stop : stop5 M2_6 SM2_6 307 = true := by decide +kernel
private lemma cert_b2_a6_s1 : check4List M2_6 SM2_6 (candsStep6 283 4) = true := by decide +kernel

-- Branch 2 (`a = 4`): stop at 511 + `p1 ∈ [283, 367)` (= `[283, 307, 313, 331, 337]`) + `[367, 511)`
private lemma cert_b2_a4_stop : stop5 M2_4 SM2_4 511 = true := by decide +kernel
private lemma cert_b2_a4_lo_cands : candsStep6 283 14 = [283, 307, 313, 331, 337] := by decide
private lemma cert_b2_a4_hi : check4List M2_4 SM2_4 (candsStep6 367 24) = true := by decide +kernel
private lemma cert_b2_a4_331 : check4Tail (M2_4 * 331) (SM2_4 * 332) 337 = true := by decide +kernel
private lemma cert_b2_a4_337 : check4Tail (M2_4 * 337) (SM2_4 * 338) 343 = true := by decide +kernel

-- Branch 2 (`a = 4`, `p1 = 283`): stop4 at 655 + 4 balanced shards
private lemma cert_b2_283_stop : stop4 (M2_4 * 283) (SM2_4 * 284) 655 = true := by decide +kernel
private lemma cert_b2_283_s1 : check3List (M2_4 * 283) (SM2_4 * 284) (candsStep6 289 5) = true := by decide +kernel
private lemma cert_b2_283_s2 : check3List (M2_4 * 283) (SM2_4 * 284) (candsStep6 319 8) = true := by decide +kernel
private lemma cert_b2_283_s3 : check3List (M2_4 * 283) (SM2_4 * 284) (candsStep6 367 9) = true := by decide +kernel
private lemma cert_b2_283_s4 : check3List (M2_4 * 283) (SM2_4 * 284) (candsStep6 421 39) = true := by decide +kernel

-- Branch 2 (`a = 4`, `p1 = 307`): stop4 at 625 + 3 balanced shards
private lemma cert_b2_307_stop : stop4 (M2_4 * 307) (SM2_4 * 308) 625 = true := by decide +kernel
private lemma cert_b2_307_s1 : check3List (M2_4 * 307) (SM2_4 * 308) (candsStep6 313 4) = true := by decide +kernel
private lemma cert_b2_307_s2 : check3List (M2_4 * 307) (SM2_4 * 308) (candsStep6 337 14) = true := by decide +kernel
private lemma cert_b2_307_s3 : check3List (M2_4 * 307) (SM2_4 * 308) (candsStep6 421 34) = true := by decide +kernel

-- Branch 2 (`a = 4`, `p1 = 313`): stop4 at 619 + 2 balanced shards
private lemma cert_b2_313_stop : stop4 (M2_4 * 313) (SM2_4 * 314) 619 = true := by decide +kernel
private lemma cert_b2_313_s1 : check3List (M2_4 * 313) (SM2_4 * 314) (candsStep6 319 9) = true := by decide +kernel
private lemma cert_b2_313_s2 : check3List (M2_4 * 313) (SM2_4 * 314) (candsStep6 373 41) = true := by decide +kernel

/- #### Dispatch helpers for sharded `check3List` and `check4List` -/

private lemma contra_of_check3List {M SM p1 p2 p3 p4 Δ : ℕ} {cs : List ℕ}
    (hmem : p1 ∈ cs) (hlist : check3List M SM cs = true)
    (hDef1 : SM * (p1 + 1) < 2 * (M * p1))
    (hDef2 : SM * (p1 + 1) * (p2 + 1) < 2 * (M * p1 * p2))
    (hDef3 : SM * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M * p1 * p2 * p3))
    (hp1_pos : 0 < p1) (hp12 : p1 + 6 ≤ p2) (hp2_mod : p2 % 6 = p1 % 6)
    (hp2_cand : candP p2 = true) (hp23 : p2 + 6 ≤ p3) (hp3_mod : p3 % 6 = p2 % 6)
    (hp3_cand : candP p3 = true) (hp34 : p3 + 6 ≤ p4) (hp4_cand : candP p4 = true)
    (hsz : M * p1 * p2 * p3 * p4 < LIMIT)
    (hΔ : 2 * (M * p1 * p2 * p3 * p4) + Δ = SM * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hΔ_cases : Δ = 2 ∨ Δ = 14) : False := by
  have hchk := List.all_eq_true.mp hlist p1 hmem
  exact check3Tail_sound hDef1 hDef2 hDef3 (by omega) hp12 (by omega) hp2_cand
    hp23 (by omega) hp3_cand hp34 hp4_cand hsz hΔ hΔ_cases hchk

private lemma contra_of_check4List {M SM p1 p2 p3 p4 p5 Δ : ℕ} {cs : List ℕ}
    (hmem : p1 ∈ cs) (hlist : check4List M SM cs = true)
    (hDef1 : SM * (p1 + 1) < 2 * (M * p1))
    (hDef2 : SM * (p1 + 1) * (p2 + 1) < 2 * (M * p1 * p2))
    (hDef3 : SM * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M * p1 * p2 * p3))
    (hDef4 : SM * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (M * p1 * p2 * p3 * p4))
    (hp1_pos : 0 < p1) (hp12 : p1 + 6 ≤ p2) (hp2_mod : p2 % 6 = p1 % 6)
    (hp2_cand : candP p2 = true) (hp23 : p2 + 6 ≤ p3) (hp3_mod : p3 % 6 = p2 % 6)
    (hp3_cand : candP p3 = true) (hp34 : p3 + 6 ≤ p4) (hp4_mod : p4 % 6 = p3 % 6)
    (hp4_cand : candP p4 = true) (hp45 : p4 + 6 ≤ p5) (hp5_cand : candP p5 = true)
    (hsz : M * p1 * p2 * p3 * p4 * p5 < LIMIT)
    (hΔ : 2 * (M * p1 * p2 * p3 * p4 * p5) + Δ =
      SM * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
    (hΔ_cases : Δ = 2 ∨ Δ = 14) : False := by
  have hchk := List.all_eq_true.mp hlist p1 hmem
  exact check4Tail_sound hDef1 hDef2 hDef3 hDef4 (by omega) hp12 (by omega) hp2_cand
    hp23 (by omega) hp3_cand hp34 (by omega) hp4_cand hp45 hp5_cand hsz hΔ hΔ_cases hchk

/- ### Part 6: Branch 1 (`[(3,1,true),(5,2,true),(7,2,false),(37,1,false),(241,1,false)] 243 4 (10^21)`) -/

private lemma ge_247_of_ge_243_mod6 {p : ℕ} (h1 : 243 ≤ p) (h2 : p % 6 = 1) : 247 ≤ p := by omega
private lemma ge_283_of_ge_279_mod6 {p : ℕ} (h1 : 279 ≤ p) (h2 : p % 6 = 1) : 283 ≤ p := by omega
private lemma add6_le_of_add2_mod6 {p q : ℕ} (h1 : p + 2 ≤ q) (h2 : p % 6 = 1) (h3 : q % 6 = 1) :
    p + 6 ≤ q := by omega
private lemma ge_two_of_ge_one_ne {e : ℕ} (h1 : 1 ≤ e) (hne : e ≠ 1) : 2 ≤ e := by omega

private lemma branch1_goodCov
    {a b c a1 a2 a3 a4 p1 p2 p3 p4 n : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp1_lo : 243 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 75 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hn_lt : n < LIMIT) :
    ∃ U, GoodCov n.divisors U ∧ 3675 * U = 3375 * n := by
  have h241p : Nat.Prime 241 := by norm_num
  have h7a_ge : 49 ≤ 7 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
  have h37b_ge : 37 ≤ 37 ^ b := base_le_pow (by norm_num) hb
  have h241c_ge : 241 ≤ 241 ^ c := base_le_pow (by norm_num) hc
  have hp1_le_pow : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
  have hp2_le_pow : p2 ≤ p2 ^ a2 := base_le_pow (by omega) ha2
  have hp3_le_pow : p3 ≤ p3 ^ a3 := base_le_pow (by omega) ha3
  have hp4_le_pow : p4 ≤ p4 ^ a4 := base_le_pow (by omega) ha4
  have hM_ge : 32769975 ≤ 75 * 7 ^ a * 37 ^ b * 241 ^ c := by
    calc 32769975 = 75 * 49 * 37 * 241 := by norm_num
      _ ≤ 75 * 7 ^ a * 37 ^ b * 241 ^ c :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7a_ge) h37b_ge) h241c_ge
  have hp1_ub : p1 ≤ 14000 := by
    by_contra hgt
    have h1 : 14000 ≤ p1 := by omega
    have h2 : 14000 ≤ p2 := by omega
    have h3 : 14000 ≤ p3 := by omega
    have h4 : 14000 ≤ p4 := by omega
    have hge : 32769975 * 14000 * 14000 * 14000 * 14000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge
        (le_trans h1 hp1_le_pow)) (le_trans h2 hp2_le_pow)) (le_trans h3 hp3_le_pow))
        (le_trans h4 hp4_le_pow)
    have hlim : LIMIT ≤ 32769975 * 14000 * 14000 * 14000 * 14000 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hge) hn_lt
  have hp2_ub : p2 ≤ 51000 := by
    by_contra hgt
    have h2 : 51000 ≤ p2 := by omega
    have h3 : 51000 ≤ p3 := by omega
    have h4 : 51000 ≤ p4 := by omega
    have hge : 32769975 * 243 * 51000 * 51000 * 51000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge
        (le_trans hp1_lo hp1_le_pow)) (le_trans h2 hp2_le_pow)) (le_trans h3 hp3_le_pow))
        (le_trans h4 hp4_le_pow)
    have hlim : LIMIT ≤ 32769975 * 243 * 51000 * 51000 * 51000 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hge) hn_lt
  have hp3_ub : p3 ≤ 720000 := by
    by_contra hgt
    have h3 : 720000 ≤ p3 := by omega
    have h4 : 720000 ≤ p4 := by omega
    have hge : 32769975 * 243 * 245 * 720000 * 720000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge
        (le_trans hp1_lo hp1_le_pow)) (le_trans (by omega) hp2_le_pow))
        (le_trans h3 hp3_le_pow)) (le_trans h4 hp4_le_pow)
    have hlim : LIMIT ≤ 32769975 * 243 * 245 * 720000 * 720000 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hge) hn_lt
  have hp4_ub : p4 ≤ 2100000000 := by
    by_contra hgt
    have h4 : 2100000000 ≤ p4 := by omega
    have hge : 32769975 * 243 * 245 * 247 * 2100000000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge
        (le_trans hp1_lo hp1_le_pow)) (le_trans (by omega) hp2_le_pow))
        (le_trans (by omega) hp3_le_pow)) (le_trans h4 hp4_le_pow)
    have hlim : LIMIT ≤ 32769975 * 243 * 245 * 247 * 2100000000 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hge) hn_lt
  set m0 := 75 * 7 ^ a * 37 ^ b
  set U0 := 3375 * 7 ^ (a - 2) * 37 ^ b
  have hm0_pos : 0 < m0 := Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
    (Nat.pow_pos (by norm_num))
  have hU0_ge : 124875 ≤ U0 := by
    have h1 : 1 ≤ 7 ^ (a - 2) := Nat.pow_pos (by norm_num)
    calc 124875 = 3375 * 1 * 37 := by norm_num
      _ ≤ 3375 * 7 ^ (a - 2) * 37 ^ b := Nat.mul_le_mul (Nat.mul_le_mul_left 3375 h1) h37b_ge
  have hcov0 : GoodCov m0.divisors U0 := goodCov_prefix_3675 ha hb
  have hcov1 : GoodCov (m0 * 241 ^ c).divisors (U0 * 241 ^ c) :=
    goodCov_mul_prime_pow hm0_pos h241p (not_dvd_75_7_37 h241p (by norm_num)) hcov0
      (le_trans (by norm_num) hU0_ge) c
  set m1 := m0 * 241 ^ c
  set U1 := U0 * 241 ^ c
  have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (Nat.pow_pos (by norm_num))
  have hU1_ge : 30094875 ≤ U1 := by
    calc 30094875 = 124875 * 241 := by norm_num
      _ ≤ U0 * 241 ^ c := Nat.mul_le_mul hU0_ge h241c_ge
  have hcov2 : GoodCov (m1 * p1 ^ a1).divisors (U1 * p1 ^ a1) :=
    goodCov_mul_prime_pow hm1_pos hp1 (not_dvd_75_7_37_241 hp1 hp1_lo) hcov1
      (le_trans (by omega : 18 + 18 * p1 ≤ 30094875) hU1_ge) a1
  set m2 := m1 * p1 ^ a1
  set U2 := U1 * p1 ^ a1
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos hp1.pos)
  have hU2_ge : 30094875 * 243 ≤ U2 := Nat.mul_le_mul hU1_ge (le_trans hp1_lo hp1_le_pow)
  have hnd2 : ¬ p2 ∣ m2 := fun h => by
    rcases hp2.dvd_mul.mp h with h1 | h2
    · exact not_dvd_75_7_37_241 hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcov3 : GoodCov (m2 * p2 ^ a2).divisors (U2 * p2 ^ a2) :=
    goodCov_mul_prime_pow hm2_pos hp2 hnd2 hcov2
      (le_trans (by omega : 18 + 18 * p2 ≤ 30094875 * 243) hU2_ge) a2
  set m3 := m2 * p2 ^ a2
  set U3 := U2 * p2 ^ a2
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos hp2.pos)
  have hU3_ge : 30094875 * 243 * 245 ≤ U3 := Nat.mul_le_mul hU2_ge (le_trans (by omega) hp2_le_pow)
  have hnd3 : ¬ p3 ∣ m3 := fun h => by
    rcases hp3.dvd_mul.mp h with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · exact not_dvd_75_7_37_241 hp3 (by omega) h1'
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcov4 : GoodCov (m3 * p3 ^ a3).divisors (U3 * p3 ^ a3) :=
    goodCov_mul_prime_pow hm3_pos hp3 hnd3 hcov3
      (le_trans (by omega : 18 + 18 * p3 ≤ 30094875 * 243 * 245) hU3_ge) a3
  set m4 := m3 * p3 ^ a3
  set U4 := U3 * p3 ^ a3
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (Nat.pow_pos hp3.pos)
  have hU4_ge : 30094875 * 243 * 245 * 247 ≤ U4 :=
    Nat.mul_le_mul hU3_ge (le_trans (by omega) hp3_le_pow)
  have hnd4 : ¬ p4 ∣ m4 := fun h => by
    rcases hp4.dvd_mul.mp h with h1 | h2
    · rcases hp4.dvd_mul.mp h1 with h1' | hp2d
      · rcases hp4.dvd_mul.mp h1' with h1'' | hp1d
        · exact not_dvd_75_7_37_241 hp4 (by omega) h1''
        · have := hp4.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
      · have := hp4.dvd_of_dvd_pow hp2d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp4.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcov5 : GoodCov (m4 * p4 ^ a4).divisors (U4 * p4 ^ a4) :=
    goodCov_mul_prime_pow hm4_pos hp4 hnd4 hcov4
      (le_trans (by omega : 18 + 18 * p4 ≤ 30094875 * 243 * 245 * 247) hU4_ge) a4
  have hm5_eq : m4 * p4 ^ a4 = n := by rw [hn_eq]
  rw [hm5_eq] at hcov5
  refine ⟨U4 * p4 ^ a4, hcov5, ?_⟩
  have h7a : 7 ^ a = 49 * 7 ^ (a - 2) := by
    have : a = (a - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  rw [hn_eq]
  dsimp only [U4, U3, U2, U1, U0, m4, m3, m2, m1, m0]
  rw [h7a]
  ring

private lemma branch1_sigma
    {a b c a1 a2 a3 a4 p1 p2 p3 p4 n : ℕ}
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp1_lo : 243 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 75 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) :
    (0 < n) ∧
    (∑ x ∈ n.divisors, x =
      124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) ∧
    (124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c <
      2 * (75 * 7 ^ a * 37 ^ b * 241 ^ c)) ∧
    (124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c * sigmaPE p1 a1 <
      2 * (75 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1)) ∧
    (124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (75 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1 * p2 ^ a2)) ∧
    (124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (75 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by
  have h3p : Nat.Prime 3 := by norm_num
  have h5p : Nat.Prime 5 := by norm_num
  have h7p : Nat.Prime 7 := by norm_num
  have h37p : Nat.Prime 37 := by norm_num
  have h241p : Nat.Prime 241 := by norm_num
  have hcop7 : Nat.Coprime 75 (7 ^ a) := (coprime_of_prime_gt h7p (by decide)).pow_right a
  have hcop37 : Nat.Coprime (75 * 7 ^ a) (37 ^ b) :=
    (coprime_of_prime_gt h37p (fun h => by
      rcases h37p.dvd_mul.mp h with h1 | h2
      · exact absurd h1 (by decide)
      · have := h37p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega)).pow_right b
  have hcop241 : Nat.Coprime (75 * 7 ^ a * 37 ^ b) (241 ^ c) :=
    (coprime_of_prime_gt h241p (not_dvd_75_7_37 h241p (by norm_num))).pow_right c
  have hcop1 : Nat.Coprime (75 * 7 ^ a * 37 ^ b * 241 ^ c) (p1 ^ a1) :=
    (coprime_of_prime_gt hp1 (not_dvd_75_7_37_241 hp1 hp1_lo)).pow_right a1
  have hcop2 : Nat.Coprime (75 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1) (p2 ^ a2) :=
    (coprime_of_prime_gt hp2 (fun h => by
      rcases hp2.dvd_mul.mp h with h1 | h2
      · exact not_dvd_75_7_37_241 hp2 (by omega) h1
      · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega)).pow_right a2
  have hcop3 : Nat.Coprime (75 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (coprime_of_prime_gt hp3 (fun h => by
      rcases hp3.dvd_mul.mp h with h1 | h2
      · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
        · exact not_dvd_75_7_37_241 hp3 (by omega) h1'
        · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
      · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega)).pow_right a3
  have hcop4 : Nat.Coprime (75 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (p4 ^ a4) :=
    (coprime_of_prime_gt hp4 (fun h => by
      rcases hp4.dvd_mul.mp h with h1 | h2
      · rcases hp4.dvd_mul.mp h1 with h1' | hp2d
        · rcases hp4.dvd_mul.mp h1' with h1'' | hp1d
          · exact not_dvd_75_7_37_241 hp4 (by omega) h1''
          · have := hp4.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
        · have := hp4.dvd_of_dvd_pow hp2d; have := Nat.le_of_dvd (by omega) this; omega
      · have := hp4.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega)).pow_right a4
  have hsig75 : ∑ x ∈ (75 : ℕ).divisors, x = 124 := by
    rw [show (75 : ℕ) = 3 ^ 1 * 5 ^ 2 by norm_num,
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 1) (5 ^ 2)),
      sum_divisors_prime_pow_eq_sigmaPE h3p 1,
      sum_divisors_prime_pow_eq_sigmaPE h5p 2]
    decide
  set M := 75 * 7 ^ a * 37 ^ b * 241 ^ c
  set A1 := M * p1 ^ a1
  set A2 := A1 * p2 ^ a2
  set A3 := A2 * p3 ^ a3
  have hsigM : ∑ x ∈ M.divisors, x = 124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c := by
    dsimp only [M]
    rw [sum_divisors_mul_coprime hcop241, sum_divisors_mul_coprime hcop37,
      sum_divisors_mul_coprime hcop7, hsig75,
      sum_divisors_prime_pow_eq_sigmaPE h7p a,
      sum_divisors_prime_pow_eq_sigmaPE h37p b,
      sum_divisors_prime_pow_eq_sigmaPE h241p c]
  have hsigA1 : ∑ x ∈ A1.divisors, x =
      124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c * sigmaPE p1 a1 := by
    dsimp only [A1]; rw [sum_divisors_mul_coprime hcop1, hsigM, sum_divisors_prime_pow_eq_sigmaPE hp1 a1]
  have hsigA2 : ∑ x ∈ A2.divisors, x =
      124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [A2]; rw [sum_divisors_mul_coprime hcop2, hsigA1, sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsigA3 : ∑ x ∈ A3.divisors, x =
      124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    dsimp only [A3]; rw [sum_divisors_mul_coprime hcop3, hsigA2, sum_divisors_prime_pow_eq_sigmaPE hp3 a3]
  have hsig_eq : ∑ x ∈ n.divisors, x =
      124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [hn_eq, sum_divisors_mul_coprime hcop4, hsigA3, sum_divisors_prime_pow_eq_sigmaPE hp4 a4]
  have hM_pos : 0 < M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))
  have hA1_pos : 0 < A1 := Nat.mul_pos hM_pos (Nat.pow_pos hp1.pos)
  have hA2_pos : 0 < A2 := Nat.mul_pos hA1_pos (Nat.pow_pos hp2.pos)
  have hA3_pos : 0 < A3 := Nat.mul_pos hA2_pos (Nat.pow_pos hp3.pos)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hA3_pos (Nat.pow_pos hp4.pos)
  have hp1_gt1 : 1 < p1 ^ a1 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha1)
  have hp2_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha2)
  have hp3_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
  have hp4_gt1 : 1 < p4 ^ a4 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha4)
  have hdef_of : ∀ {X SX Y : ℕ}, 0 < X → 1 < Y → n = X * Y → ∑ x ∈ X.divisors, x = SX → SX < 2 * X := by
    intro X SX Y hXpos hYgt hXY hSX
    have hXprop : X ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      exact ⟨⟨Y, hXY⟩, by rw [hXY]; exact lt_mul_of_one_lt_right hXpos hYgt⟩
    have h1 : ∑ x ∈ X.properDivisors, x < X := hdef X hXprop
    have h2 : ∑ x ∈ X.properDivisors, x + X = ∑ x ∈ X.divisors, x :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := X)).symm
    rw [hSX] at h2; omega
  have hY2 : 1 < p3 ^ a3 * p4 ^ a4 :=
    lt_of_lt_of_le hp3_gt1 (Nat.le_mul_of_pos_right _ (by omega))
  have hY1 : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    have h1 : 1 < p2 ^ a2 * p3 ^ a3 := lt_of_lt_of_le hp2_gt1 (Nat.le_mul_of_pos_right _ (by omega))
    exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (by omega))
  have hY0 : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    have h1 : 1 < p1 ^ a1 * p2 ^ a2 := lt_of_lt_of_le hp1_gt1 (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (by omega))
    exact lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right _ (by omega))
  have hdef0 := hdef_of hM_pos hY0 (by rw [hn_eq]; dsimp only [M]; ring) hsigM
  have hdef1 := hdef_of hA1_pos hY1 (by rw [hn_eq]; dsimp only [A1, M]; ring) hsigA1
  have hdef2 := hdef_of hA2_pos hY2 (by rw [hn_eq]; dsimp only [A2, A1, M]; ring) hsigA2
  have hdef3 := hdef_of hA3_pos hp4_gt1 hn_eq hsigA3
  exact ⟨hn_pos, hsig_eq, hdef0, hdef1, hdef2, hdef3⟩

private lemma branch1_a4_dispatch
    {p1 p2 p3 p4 Δ : ℕ}
    (hp1_247 : 247 ≤ p1) (hp1_mod : p1 % 6 = 1) (hp1_cand : candP p1 = true)
    (hp12 : p1 + 6 ≤ p2) (hp2_mod : p2 % 6 = 1) (hp2_cand : candP p2 = true)
    (hp23 : p2 + 6 ≤ p3) (hp3_mod : p3 % 6 = 1) (hp3_cand : candP p3 = true)
    (hp34 : p3 + 6 ≤ p4) (hp4_cand : candP p4 = true)
    (hd1 : SM1_4 * (p1 + 1) < 2 * (M1_4 * p1))
    (hd2 : SM1_4 * (p1 + 1) * (p2 + 1) < 2 * (M1_4 * p1 * p2))
    (hd3 : SM1_4 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M1_4 * p1 * p2 * p3))
    (hn_m : M1_4 * p1 * p2 * p3 * p4 < LIMIT)
    (hΔ_m : 2 * (M1_4 * p1 * p2 * p3 * p4) + Δ =
      SM1_4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hΔ_cases : Δ = 2 ∨ Δ = 14) : False := by
  have hab_m : 2 * (M1_4 * p1 * p2 * p3 * p4) <
      SM1_4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    rcases hΔ_cases with rfl | rfl <;> omega
  have hns4 : stop4 M1_4 SM1_4 p1 = false :=
    stop4_false_of_ab (by omega) hp12 hp23 hp34 hn_m hab_m
  have hp1_lt : p1 < 727 := by
    by_contra hge
    exact absurd (stop4_true_imp_ge (r := 727) (p := p1) (by norm_num) (by omega) cert_b1_a4_stop)
      (by rw [hns4]; decide)
  by_cases h1 : p1 < 283
  · exact contra_of_check3List (mem_candsStep6 hp1_247 (by omega) (by omega) hp1_cand) cert_b1_a4_s1
      hd1 hd2 hd3 (by omega) hp12 (by omega) hp2_cand hp23 (by omega) hp3_cand hp34 hp4_cand
      hn_m hΔ_m hΔ_cases
  · by_cases h2 : p1 < 313
    · exact contra_of_check3List (mem_candsStep6 (by omega) (by omega) (by omega) hp1_cand) cert_b1_a4_s2
        hd1 hd2 hd3 (by omega) hp12 (by omega) hp2_cand hp23 (by omega) hp3_cand hp34 hp4_cand
        hn_m hΔ_m hΔ_cases
    · by_cases h3 : p1 < 337
      · exact contra_of_check3List (mem_candsStep6 (by omega) (by omega) (by omega) hp1_cand) cert_b1_a4_s3
          hd1 hd2 hd3 (by omega) hp12 (by omega) hp2_cand hp23 (by omega) hp3_cand hp34 hp4_cand
          hn_m hΔ_m hΔ_cases
      · by_cases h4' : p1 < 373
        · exact contra_of_check3List (mem_candsStep6 (by omega) (by omega) (by omega) hp1_cand) cert_b1_a4_s4
            hd1 hd2 hd3 (by omega) hp12 (by omega) hp2_cand hp23 (by omega) hp3_cand hp34 hp4_cand
            hn_m hΔ_m hΔ_cases
        · by_cases h5' : p1 < 421
          · exact contra_of_check3List (mem_candsStep6 (by omega) (by omega) (by omega) hp1_cand) cert_b1_a4_s5
              hd1 hd2 hd3 (by omega) hp12 (by omega) hp2_cand hp23 (by omega) hp3_cand hp34 hp4_cand
              hn_m hΔ_m hΔ_cases
          · by_cases h6' : p1 < 463
            · exact contra_of_check3List (mem_candsStep6 (by omega) (by omega) (by omega) hp1_cand) cert_b1_a4_s6
                hd1 hd2 hd3 (by omega) hp12 (by omega) hp2_cand hp23 (by omega) hp3_cand hp34 hp4_cand
                hn_m hΔ_m hΔ_cases
            · exact contra_of_check3List (mem_candsStep6 (by omega) (by omega) (by omega) hp1_cand) cert_b1_a4_s7
                hd1 hd2 hd3 (by omega) hp12 (by omega) hp2_cand hp23 (by omega) hp3_cand hp34 hp4_cand
                hn_m hΔ_m hΔ_cases

private lemma branch1_contra
    {a b c a1 a2 a3 a4 p1 p2 p3 p4 n : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3) (hodd4 : Odd p4)
    (hp1_lo : 243 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 75 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) : False := by
  have hp2_lo : 245 ≤ p2 := by omega
  have hp3_lo : 247 ≤ p3 := by omega
  have hp4_lo : 249 ≤ p4 := by omega
  rcases branch1_sigma ha1 ha2 ha3 ha4 hp1 hp2 hp3 hp4 hp1_lo hp12 hp23 hp34 hn_eq hdef with
    ⟨hn_pos, hsig_eq, hdef0, hdef1, hdef2, hdef3⟩
  rcases branch1_goodCov ha hb hc ha1 ha2 ha3 ha4 hp1 hp2 hp3 hp4 hp1_lo hp12 hp23 hp34 hn_eq hn_lt with
    ⟨U, hcov, hUeq⟩
  have hab : 2 * n < ∑ x ∈ n.divisors, x := two_mul_lt_sum_divisors hw.1
  have hodd_n : Odd n := by
    rw [hn_eq]
    exact (((((((by decide : Odd 75).mul (odd_pow_of_odd (by decide : Odd 7))).mul
      (odd_pow_of_odd (by decide : Odd 37))).mul (odd_pow_of_odd (by decide : Odd 241))).mul
      (odd_pow_of_odd hodd1)).mul (odd_pow_of_odd hodd2)).mul (odd_pow_of_odd hodd3)).mul
      (odd_pow_of_odd hodd4)
  set S := 124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have h4 : 4 ∣ S := by
    dsimp only [S]
    refine ⟨31 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have hsig_lt : S * (p4 - 1) < 2 * p4 * n := by
    have hmul1 : sigmaPE p4 a4 * (p4 - 1) < p4 * p4 ^ a4 := by
      simpa [pow_succ'] using sigmaPE_mul_pred_lt (lt_of_lt_of_le (by norm_num) hp4_lo) a4
    have hA3_pos : 0 < 124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num)
        (sigmaPE_pos 7 a)) (sigmaPE_pos 37 b)) (sigmaPE_pos 241 c))
        (sigmaPE_pos p1 a1)) (sigmaPE_pos p2 a2)) (sigmaPE_pos p3 a3)
    calc S * (p4 - 1)
        = (124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (sigmaPE p4 a4 * (p4 - 1)) := by
            dsimp only [S]; ring
      _ < (124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE 241 c *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (p4 * p4 ^ a4) :=
          Nat.mul_lt_mul_of_pos_left hmul1 hA3_pos
      _ ≤ (2 * (75 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) * (p4 * p4 ^ a4) :=
          Nat.mul_le_mul_right _ (le_of_lt hdef3)
      _ = 2 * p4 * n := by rw [hn_eq]; ring
  rcases delta_2_or_14_of_goodCov hn_pos hp4_lo hsig_eq hcov hUeq h4 hodd_n
    hsig_lt (by rwa [hsig_eq] at hab) hw.2 with ⟨Δ, hΔ_eq, hΔ_cases⟩
  have h3n : 3 ∣ n := ⟨25 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩
  have h5n : 5 ∣ n := ⟨15 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩
  rcases not_dvd3_not_dvd5_of_delta hΔ_eq hΔ_cases h3n h5n with ⟨hnd3S, hnd5S⟩
  have hp1_le : 243 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (le_trans (by norm_num) hp1_lo) ha1)
  have hp2_le : 245 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (le_trans (by norm_num) hp2_lo) ha2)
  have hp3_le : 247 ≤ p3 ^ a3 := le_trans hp3_lo (base_le_pow (le_trans (by norm_num) hp3_lo) ha3)
  have hp4_le : 249 ≤ p4 ^ a4 := le_trans hp4_lo (base_le_pow (le_trans (by norm_num) hp4_lo) ha4)
  have h37b_ge : 37 ≤ 37 ^ b := base_le_pow (by norm_num) hb
  have h241c_ge : 241 ≤ 241 ^ c := base_le_pow (by norm_num) hc
  -- Step 1: `a = 4 ∨ a = 6`
  have ha7 : a < 7 := by
    by_contra hge
    have h7p : 7 ^ 7 ≤ 7 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hge)
    have hlb : 75 * 7 ^ 7 * 37 * 241 * 243 * 245 * 247 * 249 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7p) h37b_ge) h241c_ge)
        hp1_le) hp2_le) hp3_le) hp4_le
    have hlim : LIMIT ≤ 75 * 7 ^ 7 * 37 * 241 * 243 * 245 * 247 * 249 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  have hnd3_7 : ¬ 3 ∣ sigmaPE 7 a := fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 37 b * sigmaPE 241 c *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by dsimp only [S]; ring⟩)
  have hnd5_7 : ¬ 5 ∣ sigmaPE 7 a := fun hd => hnd5S (dvd_trans hd ⟨124 * sigmaPE 37 b * sigmaPE 241 c *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by dsimp only [S]; ring⟩)
  have ha_cases : a = 4 ∨ a = 6 := a_eq_4_or_6 ha ha7 hnd3_7 hnd5_7
  have ha4_ge : 4 ≤ a := by rcases ha_cases with rfl | rfl <;> norm_num
  have h7_4 : 7 ^ 4 ≤ 7 ^ a := Nat.pow_le_pow_right (by norm_num) ha4_ge
  -- Step 2: `b = 1`, `c = 1`, `a1 = a2 = a3 = a4 = 1`
  have hb3 : b < 3 := by
    by_contra hge
    have h37p : 37 ^ 3 ≤ 37 ^ b := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hge)
    have hlb : 75 * 7 ^ 4 * 37 ^ 3 * 241 * 243 * 245 * 247 * 249 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_4) h37p) h241c_ge)
        hp1_le) hp2_le) hp3_le) hp4_le
    have hlim : LIMIT ≤ 75 * 7 ^ 4 * 37 ^ 3 * 241 * 243 * 245 * 247 * 249 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  have hnd3_37 : ¬ 3 ∣ sigmaPE 37 b := fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 241 c *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by dsimp only [S]; ring⟩)
  have hb1 : b = 1 := b_eq_1 hb hb3 hnd3_37
  have hc1 : c = 1 := by
    by_contra hne
    have h241p : 241 ^ 2 ≤ 241 ^ c := Nat.pow_le_pow_right (by norm_num) (ge_two_of_ge_one_ne hc hne)
    have hlb : 75 * 7 ^ 4 * 37 * 241 ^ 2 * 243 * 245 * 247 * 249 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_4) h37b_ge) h241p)
        hp1_le) hp2_le) hp3_le) hp4_le
    have hlim : LIMIT ≤ 75 * 7 ^ 4 * 37 * 241 ^ 2 * 243 * 245 * 247 * 249 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  have ha1_eq : a1 = 1 := by
    by_contra hne
    have hsq : 243 ^ 2 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_lo 2)
        (Nat.pow_le_pow_right (le_trans (by norm_num) hp1_lo) (ge_two_of_ge_one_ne ha1 hne))
    have hlb : 75 * 7 ^ 4 * 37 * 241 * 243 ^ 2 * 245 * 247 * 249 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_4) h37b_ge) h241c_ge)
        hsq) hp2_le) hp3_le) hp4_le
    have hlim : LIMIT ≤ 75 * 7 ^ 4 * 37 * 241 * 243 ^ 2 * 245 * 247 * 249 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  have ha2_eq : a2 = 1 := by
    by_contra hne
    have hsq : 245 ^ 2 ≤ p2 ^ a2 :=
      le_trans (Nat.pow_le_pow_left hp2_lo 2)
        (Nat.pow_le_pow_right (le_trans (by norm_num) hp2_lo) (ge_two_of_ge_one_ne ha2 hne))
    have hlb : 75 * 7 ^ 4 * 37 * 241 * 243 * 245 ^ 2 * 247 * 249 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_4) h37b_ge) h241c_ge)
        hp1_le) hsq) hp3_le) hp4_le
    have hlim : LIMIT ≤ 75 * 7 ^ 4 * 37 * 241 * 243 * 245 ^ 2 * 247 * 249 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  have ha3_eq : a3 = 1 := by
    by_contra hne
    have hsq : 247 ^ 2 ≤ p3 ^ a3 :=
      le_trans (Nat.pow_le_pow_left hp3_lo 2)
        (Nat.pow_le_pow_right (le_trans (by norm_num) hp3_lo) (ge_two_of_ge_one_ne ha3 hne))
    have hlb : 75 * 7 ^ 4 * 37 * 241 * 243 * 245 * 247 ^ 2 * 249 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_4) h37b_ge) h241c_ge)
        hp1_le) hp2_le) hsq) hp4_le
    have hlim : LIMIT ≤ 75 * 7 ^ 4 * 37 * 241 * 243 * 245 * 247 ^ 2 * 249 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  have ha4_eq : a4 = 1 := by
    by_contra hne
    have hsq : 249 ^ 2 ≤ p4 ^ a4 :=
      le_trans (Nat.pow_le_pow_left hp4_lo 2)
        (Nat.pow_le_pow_right (le_trans (by norm_num) hp4_lo) (ge_two_of_ge_one_ne ha4 hne))
    have hlb : 75 * 7 ^ 4 * 37 * 241 * 243 * 245 * 247 * 249 ^ 2 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_4) h37b_ge) h241c_ge)
        hp1_le) hp2_le) hp3_le) hsq
    have hlim : LIMIT ≤ 75 * 7 ^ 4 * 37 * 241 * 243 * 245 * 247 * 249 ^ 2 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  -- Step 3: `candP` and stride-6 spacing
  subst hb1 hc1 ha1_eq ha2_eq ha3_eq ha4_eq
  have hsp1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE, add_comm]
  have hsp2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE, add_comm]
  have hsp3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE, add_comm]
  have hsp4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE, add_comm]
  have hS_simp : S = 124 * sigmaPE 7 a * sigmaPE 37 1 * sigmaPE 241 1 *
      (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    dsimp only [S]; rw [hsp1, hsp2, hsp3, hsp4]
  have hcand1 := candP_of_prime hp1 hp1_lo
    (fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * sigmaPE 241 1 * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hS_simp]; ring⟩))
    (fun hd => hnd5S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * sigmaPE 241 1 * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hS_simp]; ring⟩))
  have hcand2 := candP_of_prime hp2 (le_trans (by norm_num) hp2_lo)
    (fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * sigmaPE 241 1 * (p1 + 1) * (p3 + 1) * (p4 + 1), by rw [hS_simp]; ring⟩))
    (fun hd => hnd5S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * sigmaPE 241 1 * (p1 + 1) * (p3 + 1) * (p4 + 1), by rw [hS_simp]; ring⟩))
  have hcand3 := candP_of_prime hp3 (le_trans (by norm_num) hp3_lo)
    (fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * sigmaPE 241 1 * (p1 + 1) * (p2 + 1) * (p4 + 1), by rw [hS_simp]; ring⟩))
    (fun hd => hnd5S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * sigmaPE 241 1 * (p1 + 1) * (p2 + 1) * (p4 + 1), by rw [hS_simp]; ring⟩))
  have hcand4 := candP_of_prime hp4 (le_trans (by norm_num) hp4_lo)
    (fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * sigmaPE 241 1 * (p1 + 1) * (p2 + 1) * (p3 + 1), by rw [hS_simp]; ring⟩))
    (fun hd => hnd5S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * sigmaPE 241 1 * (p1 + 1) * (p2 + 1) * (p3 + 1), by rw [hS_simp]; ring⟩))
  have hp1_247 : 247 ≤ p1 := ge_247_of_ge_243_mod6 hp1_lo hcand1.2
  have hp12_6 : p1 + 6 ≤ p2 := add6_le_of_add2_mod6 hp12 hcand1.2 hcand2.2
  have hp23_6 : p2 + 6 ≤ p3 := add6_le_of_add2_mod6 hp23 hcand2.2 hcand3.2
  have hp34_6 : p3 + 6 ≤ p4 := add6_le_of_add2_mod6 hp34 hcand3.2 hcand4.2
  -- Step 4: Dispatch `a = 4` vs `a = 6` to certified shards
  rcases ha_cases with rfl | rfl
  · have hM_eq : 75 * 7 ^ 4 * 37 ^ 1 * 241 ^ 1 = M1_4 := by unfold M1_4; norm_num
    have hSM_eq : 124 * sigmaPE 7 4 * sigmaPE 37 1 * sigmaPE 241 1 = SM1_4 := by decide
    have hn_lt' : 75 * 7 ^ 4 * 37 ^ 1 * 241 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1 < LIMIT := by
      rw [← hn_eq]; exact hn_lt
    have hn_m : M1_4 * p1 * p2 * p3 * p4 < LIMIT := by
      rw [← hM_eq]; simpa [pow_one] using hn_lt'
    have hΔ_m : 2 * (M1_4 * p1 * p2 * p3 * p4) + Δ =
        SM1_4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
      rw [← hM_eq, ← hSM_eq, ← hS_simp]; simpa [pow_one, hn_eq] using hΔ_eq
    have hd1 : SM1_4 * (p1 + 1) < 2 * (M1_4 * p1) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1] using hdef1
    have hd2 : SM1_4 * (p1 + 1) * (p2 + 1) < 2 * (M1_4 * p1 * p2) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1, hsp2] using hdef2
    have hd3 : SM1_4 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M1_4 * p1 * p2 * p3) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1, hsp2, hsp3] using hdef3
    exact branch1_a4_dispatch hp1_247 hcand1.2 hcand1.1 hp12_6 hcand2.2 hcand2.1
      hp23_6 hcand3.2 hcand3.1 hp34_6 hcand4.1 hd1 hd2 hd3 hn_m hΔ_m hΔ_cases
  · have hM_eq : 75 * 7 ^ 6 * 37 ^ 1 * 241 ^ 1 = M1_6 := by unfold M1_6; norm_num
    have hSM_eq : 124 * sigmaPE 7 6 * sigmaPE 37 1 * sigmaPE 241 1 = SM1_6 := by decide
    have hn_lt' : 75 * 7 ^ 6 * 37 ^ 1 * 241 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1 < LIMIT := by
      rw [← hn_eq]; exact hn_lt
    have hn_m : M1_6 * p1 * p2 * p3 * p4 < LIMIT := by
      rw [← hM_eq]; simpa [pow_one] using hn_lt'
    have hΔ_m : 2 * (M1_6 * p1 * p2 * p3 * p4) + Δ =
        SM1_6 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
      rw [← hM_eq, ← hSM_eq, ← hS_simp]; simpa [pow_one, hn_eq] using hΔ_eq
    have hd0 : SM1_6 < 2 * M1_6 := by rw [← hM_eq, ← hSM_eq]; exact hdef0
    have hd1 : SM1_6 * (p1 + 1) < 2 * (M1_6 * p1) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1] using hdef1
    have hd2 : SM1_6 * (p1 + 1) * (p2 + 1) < 2 * (M1_6 * p1 * p2) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1, hsp2] using hdef2
    have hd3 : SM1_6 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M1_6 * p1 * p2 * p3) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1, hsp2, hsp3] using hdef3
    exact check4Tail_sound hd0 hd1 hd2 hd3 (by norm_num) hp1_247 hcand1.2 hcand1.1
      hp12_6 (by rw [hcand2.2, hcand1.2]) hcand2.1 hp23_6 (by rw [hcand3.2, hcand2.2]) hcand3.1
      hp34_6 hcand4.1 hn_m hΔ_m hΔ_cases cert_b1_a6

/- ### Part 7: Branch 2 (`[(3,1,true),(5,2,true),(7,2,false),(37,1,false)] 279 5 (10^21)`) -/

private lemma branch2_goodCov
    {a b a1 a2 a3 a4 a5 p1 p2 p3 p4 p5 n : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp1_lo : 279 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hn_eq : n = 75 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hn_lt : n < LIMIT) :
    ∃ U, GoodCov n.divisors U ∧ 3675 * U = 3375 * n := by
  have h7a_ge : 49 ≤ 7 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha)
  have h37b_ge : 37 ≤ 37 ^ b := base_le_pow (by norm_num) hb
  have hp1_le_pow : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
  have hp2_le_pow : p2 ≤ p2 ^ a2 := base_le_pow (by omega) ha2
  have hp3_le_pow : p3 ≤ p3 ^ a3 := base_le_pow (by omega) ha3
  have hp4_le_pow : p4 ≤ p4 ^ a4 := base_le_pow (by omega) ha4
  have hp5_le_pow : p5 ≤ p5 ^ a5 := base_le_pow (by omega) ha5
  have hM_ge : 135975 ≤ 75 * 7 ^ a * 37 ^ b := by
    calc 135975 = 75 * 49 * 37 := by norm_num
      _ ≤ 75 * 7 ^ a * 37 ^ b := Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7a_ge) h37b_ge
  have hp1_ub : p1 ≤ 3800 := by
    by_contra hgt
    have hge : 135975 * 3800 * 3800 * 3800 * 3800 * 3800 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge
        (le_trans (by omega) hp1_le_pow)) (le_trans (by omega) hp2_le_pow))
        (le_trans (by omega) hp3_le_pow)) (le_trans (by omega) hp4_le_pow))
        (le_trans (by omega) hp5_le_pow)
    have hlim : LIMIT ≤ 135975 * 3800 * 3800 * 3800 * 3800 * 3800 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hge) hn_lt
  have hp2_ub : p2 ≤ 13000 := by
    by_contra hgt
    have hge : 135975 * 279 * 13000 * 13000 * 13000 * 13000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge
        (le_trans hp1_lo hp1_le_pow)) (le_trans (by omega) hp2_le_pow))
        (le_trans (by omega) hp3_le_pow)) (le_trans (by omega) hp4_le_pow))
        (le_trans (by omega) hp5_le_pow)
    have hlim : LIMIT ≤ 135975 * 279 * 13000 * 13000 * 13000 * 13000 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hge) hn_lt
  have hp3_ub : p3 ≤ 46000 := by
    by_contra hgt
    have hge : 135975 * 279 * 281 * 46000 * 46000 * 46000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge
        (le_trans hp1_lo hp1_le_pow)) (le_trans (by omega) hp2_le_pow))
        (le_trans (by omega) hp3_le_pow)) (le_trans (by omega) hp4_le_pow))
        (le_trans (by omega) hp5_le_pow)
    have hlim : LIMIT ≤ 135975 * 279 * 281 * 46000 * 46000 * 46000 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hge) hn_lt
  have hp4_ub : p4 ≤ 580000 := by
    by_contra hgt
    have hge : 135975 * 279 * 281 * 283 * 580000 * 580000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge
        (le_trans hp1_lo hp1_le_pow)) (le_trans (by omega) hp2_le_pow))
        (le_trans (by omega) hp3_le_pow)) (le_trans (by omega) hp4_le_pow))
        (le_trans (by omega) hp5_le_pow)
    have hlim : LIMIT ≤ 135975 * 279 * 281 * 283 * 580000 * 580000 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hge) hn_lt
  have hp5_ub : p5 ≤ 1200000000 := by
    by_contra hgt
    have hge : 135975 * 279 * 281 * 283 * 285 * 1200000000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge
        (le_trans hp1_lo hp1_le_pow)) (le_trans (by omega) hp2_le_pow))
        (le_trans (by omega) hp3_le_pow)) (le_trans (by omega) hp4_le_pow))
        (le_trans (by omega) hp5_le_pow)
    have hlim : LIMIT ≤ 135975 * 279 * 281 * 283 * 285 * 1200000000 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hge) hn_lt
  set m0 := 75 * 7 ^ a * 37 ^ b
  set U0 := 3375 * 7 ^ (a - 2) * 37 ^ b
  have hm0_pos : 0 < m0 := Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
    (Nat.pow_pos (by norm_num))
  have hU0_ge : 124875 ≤ U0 := by
    have h1 : 1 ≤ 7 ^ (a - 2) := Nat.pow_pos (by norm_num)
    calc 124875 = 3375 * 1 * 37 := by norm_num
      _ ≤ 3375 * 7 ^ (a - 2) * 37 ^ b := Nat.mul_le_mul (Nat.mul_le_mul_left 3375 h1) h37b_ge
  have hcov0 : GoodCov m0.divisors U0 := goodCov_prefix_3675 ha hb
  have hcov1 : GoodCov (m0 * p1 ^ a1).divisors (U0 * p1 ^ a1) :=
    goodCov_mul_prime_pow hm0_pos hp1 (not_dvd_75_7_37 hp1 (by omega)) hcov0
      (le_trans (by omega : 18 + 18 * p1 ≤ 124875) hU0_ge) a1
  set m1 := m0 * p1 ^ a1
  set U1 := U0 * p1 ^ a1
  have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (Nat.pow_pos hp1.pos)
  have hU1_ge : 124875 * 279 ≤ U1 := Nat.mul_le_mul hU0_ge (le_trans hp1_lo hp1_le_pow)
  have hnd2 : ¬ p2 ∣ m1 := fun h => by
    rcases hp2.dvd_mul.mp h with h1 | h2
    · exact not_dvd_75_7_37 hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcov2 : GoodCov (m1 * p2 ^ a2).divisors (U1 * p2 ^ a2) :=
    goodCov_mul_prime_pow hm1_pos hp2 hnd2 hcov1
      (le_trans (by omega : 18 + 18 * p2 ≤ 124875 * 279) hU1_ge) a2
  set m2 := m1 * p2 ^ a2
  set U2 := U1 * p2 ^ a2
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos hp2.pos)
  have hU2_ge : 124875 * 279 * 281 ≤ U2 := Nat.mul_le_mul hU1_ge (le_trans (by omega) hp2_le_pow)
  have hnd3 : ¬ p3 ∣ m2 := fun h => by
    rcases hp3.dvd_mul.mp h with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · exact not_dvd_75_7_37 hp3 (by omega) h1'
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcov3 : GoodCov (m2 * p3 ^ a3).divisors (U2 * p3 ^ a3) :=
    goodCov_mul_prime_pow hm2_pos hp3 hnd3 hcov2
      (le_trans (by omega : 18 + 18 * p3 ≤ 124875 * 279 * 281) hU2_ge) a3
  set m3 := m2 * p3 ^ a3
  set U3 := U2 * p3 ^ a3
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos hp3.pos)
  have hU3_ge : 124875 * 279 * 281 * 283 ≤ U3 := Nat.mul_le_mul hU2_ge (le_trans (by omega) hp3_le_pow)
  have hnd4 : ¬ p4 ∣ m3 := fun h => by
    rcases hp4.dvd_mul.mp h with h1 | h2
    · rcases hp4.dvd_mul.mp h1 with h1' | hp2d
      · rcases hp4.dvd_mul.mp h1' with h1'' | hp1d
        · exact not_dvd_75_7_37 hp4 (by omega) h1''
        · have := hp4.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
      · have := hp4.dvd_of_dvd_pow hp2d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp4.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcov4 : GoodCov (m3 * p4 ^ a4).divisors (U3 * p4 ^ a4) :=
    goodCov_mul_prime_pow hm3_pos hp4 hnd4 hcov3
      (le_trans (by omega : 18 + 18 * p4 ≤ 124875 * 279 * 281 * 283) hU3_ge) a4
  set m4 := m3 * p4 ^ a4
  set U4 := U3 * p4 ^ a4
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (Nat.pow_pos hp4.pos)
  have hU4_ge : 124875 * 279 * 281 * 283 * 285 ≤ U4 :=
    Nat.mul_le_mul hU3_ge (le_trans (by omega) hp4_le_pow)
  have hnd5 : ¬ p5 ∣ m4 := fun h => by
    rcases hp5.dvd_mul.mp h with h1 | h2
    · rcases hp5.dvd_mul.mp h1 with h1' | hp3d
      · rcases hp5.dvd_mul.mp h1' with h1'' | hp2d
        · rcases hp5.dvd_mul.mp h1'' with h1''' | hp1d
          · exact not_dvd_75_7_37 hp5 (by omega) h1'''
          · have := hp5.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
        · have := hp5.dvd_of_dvd_pow hp2d; have := Nat.le_of_dvd (by omega) this; omega
      · have := hp5.dvd_of_dvd_pow hp3d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp5.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcov5 : GoodCov (m4 * p5 ^ a5).divisors (U4 * p5 ^ a5) :=
    goodCov_mul_prime_pow hm4_pos hp5 hnd5 hcov4
      (le_trans (by omega : 18 + 18 * p5 ≤ 124875 * 279 * 281 * 283 * 285) hU4_ge) a5
  have hm5_eq : m4 * p5 ^ a5 = n := by rw [hn_eq]
  rw [hm5_eq] at hcov5
  refine ⟨U4 * p5 ^ a5, hcov5, ?_⟩
  have h7a : 7 ^ a = 49 * 7 ^ (a - 2) := by
    have : a = (a - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  rw [hn_eq]
  dsimp only [U4, U3, U2, U1, U0, m4, m3, m2, m1, m0]
  rw [h7a]
  ring

private lemma branch2_sigma
    {a b a1 a2 a3 a4 a5 p1 p2 p3 p4 p5 n : ℕ}
    (_ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp1_lo : 279 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hn_eq : n = 75 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) :
    (0 < n) ∧
    (∑ x ∈ n.divisors, x =
      124 * sigmaPE 7 a * sigmaPE 37 b *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) ∧
    (124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE p1 a1 <
      2 * (75 * 7 ^ a * 37 ^ b * p1 ^ a1)) ∧
    (124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (75 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2)) ∧
    (124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (75 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) ∧
    (124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (75 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
  have h3p : Nat.Prime 3 := by norm_num
  have h5p : Nat.Prime 5 := by norm_num
  have h7p : Nat.Prime 7 := by norm_num
  have h37p : Nat.Prime 37 := by norm_num
  have hcop7 : Nat.Coprime 75 (7 ^ a) := (coprime_of_prime_gt h7p (by decide)).pow_right a
  have hcop37 : Nat.Coprime (75 * 7 ^ a) (37 ^ b) :=
    (coprime_of_prime_gt h37p (fun h => by
      rcases h37p.dvd_mul.mp h with h1 | h2
      · exact absurd h1 (by decide)
      · have := h37p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega)).pow_right b
  have hcop1 : Nat.Coprime (75 * 7 ^ a * 37 ^ b) (p1 ^ a1) :=
    (coprime_of_prime_gt hp1 (not_dvd_75_7_37 hp1 (by omega))).pow_right a1
  have hcop2 : Nat.Coprime (75 * 7 ^ a * 37 ^ b * p1 ^ a1) (p2 ^ a2) :=
    (coprime_of_prime_gt hp2 (fun h => by
      rcases hp2.dvd_mul.mp h with h1 | h2
      · exact not_dvd_75_7_37 hp2 (by omega) h1
      · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega)).pow_right a2
  have hcop3 : Nat.Coprime (75 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (coprime_of_prime_gt hp3 (fun h => by
      rcases hp3.dvd_mul.mp h with h1 | h2
      · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
        · exact not_dvd_75_7_37 hp3 (by omega) h1'
        · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
      · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega)).pow_right a3
  have hcop4 : Nat.Coprime (75 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (p4 ^ a4) :=
    (coprime_of_prime_gt hp4 (fun h => by
      rcases hp4.dvd_mul.mp h with h1 | h2
      · rcases hp4.dvd_mul.mp h1 with h1' | hp2d
        · rcases hp4.dvd_mul.mp h1' with h1'' | hp1d
          · exact not_dvd_75_7_37 hp4 (by omega) h1''
          · have := hp4.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
        · have := hp4.dvd_of_dvd_pow hp2d; have := Nat.le_of_dvd (by omega) this; omega
      · have := hp4.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega)).pow_right a4
  have hcop5 : Nat.Coprime (75 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (p5 ^ a5) :=
    (coprime_of_prime_gt hp5 (fun h => by
      rcases hp5.dvd_mul.mp h with h1 | h2
      · rcases hp5.dvd_mul.mp h1 with h1' | hp3d
        · rcases hp5.dvd_mul.mp h1' with h1'' | hp2d
          · rcases hp5.dvd_mul.mp h1'' with h1''' | hp1d
            · exact not_dvd_75_7_37 hp5 (by omega) h1'''
            · have := hp5.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
          · have := hp5.dvd_of_dvd_pow hp2d; have := Nat.le_of_dvd (by omega) this; omega
        · have := hp5.dvd_of_dvd_pow hp3d; have := Nat.le_of_dvd (by omega) this; omega
      · have := hp5.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega)).pow_right a5
  have hsig75 : ∑ x ∈ (75 : ℕ).divisors, x = 124 := by
    rw [show (75 : ℕ) = 3 ^ 1 * 5 ^ 2 by norm_num,
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 1) (5 ^ 2)),
      sum_divisors_prime_pow_eq_sigmaPE h3p 1,
      sum_divisors_prime_pow_eq_sigmaPE h5p 2]
    decide
  set M := 75 * 7 ^ a * 37 ^ b
  set A1 := M * p1 ^ a1
  set A2 := A1 * p2 ^ a2
  set A3 := A2 * p3 ^ a3
  set A4 := A3 * p4 ^ a4
  have hsigM : ∑ x ∈ M.divisors, x = 124 * sigmaPE 7 a * sigmaPE 37 b := by
    dsimp only [M]
    rw [sum_divisors_mul_coprime hcop37, sum_divisors_mul_coprime hcop7, hsig75,
      sum_divisors_prime_pow_eq_sigmaPE h7p a, sum_divisors_prime_pow_eq_sigmaPE h37p b]
  have hsigA1 : ∑ x ∈ A1.divisors, x = 124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE p1 a1 := by
    dsimp only [A1]; rw [sum_divisors_mul_coprime hcop1, hsigM, sum_divisors_prime_pow_eq_sigmaPE hp1 a1]
  have hsigA2 : ∑ x ∈ A2.divisors, x =
      124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [A2]; rw [sum_divisors_mul_coprime hcop2, hsigA1, sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsigA3 : ∑ x ∈ A3.divisors, x =
      124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    dsimp only [A3]; rw [sum_divisors_mul_coprime hcop3, hsigA2, sum_divisors_prime_pow_eq_sigmaPE hp3 a3]
  have hsigA4 : ∑ x ∈ A4.divisors, x =
      124 * sigmaPE 7 a * sigmaPE 37 b * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    dsimp only [A4]; rw [sum_divisors_mul_coprime hcop4, hsigA3, sum_divisors_prime_pow_eq_sigmaPE hp4 a4]
  have hsig_eq : ∑ x ∈ n.divisors, x =
      124 * sigmaPE 7 a * sigmaPE 37 b *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    rw [hn_eq, sum_divisors_mul_coprime hcop5, hsigA4, sum_divisors_prime_pow_eq_sigmaPE hp5 a5]
  have hM_pos : 0 < M :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))
  have hA1_pos : 0 < A1 := Nat.mul_pos hM_pos (Nat.pow_pos hp1.pos)
  have hA2_pos : 0 < A2 := Nat.mul_pos hA1_pos (Nat.pow_pos hp2.pos)
  have hA3_pos : 0 < A3 := Nat.mul_pos hA2_pos (Nat.pow_pos hp3.pos)
  have hA4_pos : 0 < A4 := Nat.mul_pos hA3_pos (Nat.pow_pos hp4.pos)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hA4_pos (Nat.pow_pos hp5.pos)
  have hp2_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha2)
  have hp3_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
  have hp4_gt1 : 1 < p4 ^ a4 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha4)
  have hp5_gt1 : 1 < p5 ^ a5 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha5)
  have hdef_of : ∀ {X SX Y : ℕ}, 0 < X → 1 < Y → n = X * Y → ∑ x ∈ X.divisors, x = SX → SX < 2 * X := by
    intro X SX Y hXpos hYgt hXY hSX
    have hXprop : X ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      exact ⟨⟨Y, hXY⟩, by rw [hXY]; exact lt_mul_of_one_lt_right hXpos hYgt⟩
    have h1 : ∑ x ∈ X.properDivisors, x < X := hdef X hXprop
    have h2 : ∑ x ∈ X.properDivisors, x + X = ∑ x ∈ X.divisors, x :=
      (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := X)).symm
    rw [hSX] at h2; omega
  have hY3 : 1 < p4 ^ a4 * p5 ^ a5 :=
    lt_of_lt_of_le hp4_gt1 (Nat.le_mul_of_pos_right _ (by omega))
  have hY2 : 1 < p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    have h1 : 1 < p3 ^ a3 * p4 ^ a4 := lt_of_lt_of_le hp3_gt1 (Nat.le_mul_of_pos_right _ (by omega))
    exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (by omega))
  have hY1 : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    have h1 : 1 < p2 ^ a2 * p3 ^ a3 := lt_of_lt_of_le hp2_gt1 (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (by omega))
    exact lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right _ (by omega))
  have hdef1 := hdef_of hA1_pos hY1 (by rw [hn_eq]; dsimp only [A1, M]; ring) hsigA1
  have hdef2 := hdef_of hA2_pos hY2 (by rw [hn_eq]; dsimp only [A2, A1, M]; ring) hsigA2
  have hdef3 := hdef_of hA3_pos hY3 (by rw [hn_eq]; dsimp only [A3, A2, A1, M]; ring) hsigA3
  have hdef4 := hdef_of hA4_pos hp5_gt1 hn_eq hsigA4
  exact ⟨hn_pos, hsig_eq, hdef1, hdef2, hdef3, hdef4⟩

private lemma branch2_a4_dispatch
    {p1 p2 p3 p4 p5 Δ : ℕ}
    (hp1_283 : 283 ≤ p1) (hp1_mod : p1 % 6 = 1) (hp1_cand : candP p1 = true)
    (hp12 : p1 + 6 ≤ p2) (hp2_mod : p2 % 6 = 1) (hp2_cand : candP p2 = true)
    (hp23 : p2 + 6 ≤ p3) (hp3_mod : p3 % 6 = 1) (hp3_cand : candP p3 = true)
    (hp34 : p3 + 6 ≤ p4) (hp4_mod : p4 % 6 = 1) (hp4_cand : candP p4 = true)
    (hp45 : p4 + 6 ≤ p5) (hp5_cand : candP p5 = true)
    (hd1 : SM2_4 * (p1 + 1) < 2 * (M2_4 * p1))
    (hd2 : SM2_4 * (p1 + 1) * (p2 + 1) < 2 * (M2_4 * p1 * p2))
    (hd3 : SM2_4 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M2_4 * p1 * p2 * p3))
    (hd4 : SM2_4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (M2_4 * p1 * p2 * p3 * p4))
    (hn_m : M2_4 * p1 * p2 * p3 * p4 * p5 < LIMIT)
    (hΔ_m : 2 * (M2_4 * p1 * p2 * p3 * p4 * p5) + Δ =
      SM2_4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
    (hΔ_cases : Δ = 2 ∨ Δ = 14) : False := by
  have hab_m : 2 * (M2_4 * p1 * p2 * p3 * p4 * p5) <
      SM2_4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
    rcases hΔ_cases with rfl | rfl <;> omega
  have hns5 : stop5 M2_4 SM2_4 p1 = false :=
    stop5_false_of_ab (by omega) hp12 hp23 hp34 hp45 hn_m hab_m
  have hp1_lt : p1 < 511 := by
    by_contra hge
    exact absurd (stop5_true_imp_ge (r := 511) (p := p1) (by norm_num) (by omega) cert_b2_a4_stop)
      (by rw [hns5]; decide)
  by_cases hhi : 367 ≤ p1
  · exact contra_of_check4List (mem_candsStep6 hhi (by omega) (by omega) hp1_cand) cert_b2_a4_hi
      hd1 hd2 hd3 hd4 (by omega) hp12 (by omega) hp2_cand hp23 (by omega) hp3_cand
      hp34 (by omega) hp4_cand hp45 hp5_cand hn_m hΔ_m hΔ_cases
  · have hmem : p1 ∈ candsStep6 283 14 := mem_candsStep6 hp1_283 (by omega) (by omega) hp1_cand
    rw [cert_b2_a4_lo_cands] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hp2_pos : 0 < p2 := by omega
    have hp3_mod2 : p3 % 6 = p2 % 6 := by omega
    have hp4_mod3 : p4 % 6 = p3 % 6 := by omega
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · -- `p1 = 283`
      clear hd1
      have hadd : (283 : ℕ) + 1 = 284 := rfl
      rw [hadd] at hd2 hd3 hd4 hΔ_m hab_m
      have hns4 : stop4 (M2_4 * 283) (SM2_4 * 284) p2 = false :=
        stop4_false_of_ab hp2_pos hp23 hp34 hp45 hn_m hab_m
      have hp2_lt : p2 < 655 := by
        by_contra hge
        exact absurd (stop4_true_imp_ge (r := 655) (p := p2) (by norm_num) (Nat.le_of_not_lt hge) cert_b2_283_stop)
          (by rw [hns4]; decide)
      by_cases s1 : p2 < 319
      · exact contra_of_check3List (mem_candsStep6 hp12 s1 hp2_mod hp2_cand) cert_b2_283_s1
          hd2 hd3 hd4 hp2_pos hp23 hp3_mod2 hp3_cand hp34 hp4_mod3 hp4_cand hp45 hp5_cand
          hn_m hΔ_m hΔ_cases
      · by_cases s2 : p2 < 367
        · exact contra_of_check3List (mem_candsStep6 (Nat.le_of_not_lt s1) s2 hp2_mod hp2_cand) cert_b2_283_s2
            hd2 hd3 hd4 hp2_pos hp23 hp3_mod2 hp3_cand hp34 hp4_mod3 hp4_cand hp45 hp5_cand
            hn_m hΔ_m hΔ_cases
        · by_cases s3 : p2 < 421
          · exact contra_of_check3List (mem_candsStep6 (Nat.le_of_not_lt s2) s3 hp2_mod hp2_cand) cert_b2_283_s3
              hd2 hd3 hd4 hp2_pos hp23 hp3_mod2 hp3_cand hp34 hp4_mod3 hp4_cand hp45 hp5_cand
              hn_m hΔ_m hΔ_cases
          · exact contra_of_check3List (mem_candsStep6 (Nat.le_of_not_lt s3) hp2_lt hp2_mod hp2_cand) cert_b2_283_s4
              hd2 hd3 hd4 hp2_pos hp23 hp3_mod2 hp3_cand hp34 hp4_mod3 hp4_cand hp45 hp5_cand
              hn_m hΔ_m hΔ_cases
    · -- `p1 = 307`
      clear hd1
      have hadd : (307 : ℕ) + 1 = 308 := rfl
      rw [hadd] at hd2 hd3 hd4 hΔ_m hab_m
      have hns4 : stop4 (M2_4 * 307) (SM2_4 * 308) p2 = false :=
        stop4_false_of_ab hp2_pos hp23 hp34 hp45 hn_m hab_m
      have hp2_lt : p2 < 625 := by
        by_contra hge
        exact absurd (stop4_true_imp_ge (r := 625) (p := p2) (by norm_num) (Nat.le_of_not_lt hge) cert_b2_307_stop)
          (by rw [hns4]; decide)
      by_cases s1 : p2 < 337
      · exact contra_of_check3List (mem_candsStep6 hp12 s1 hp2_mod hp2_cand) cert_b2_307_s1
          hd2 hd3 hd4 hp2_pos hp23 hp3_mod2 hp3_cand hp34 hp4_mod3 hp4_cand hp45 hp5_cand
          hn_m hΔ_m hΔ_cases
      · by_cases s2 : p2 < 421
        · exact contra_of_check3List (mem_candsStep6 (Nat.le_of_not_lt s1) s2 hp2_mod hp2_cand) cert_b2_307_s2
            hd2 hd3 hd4 hp2_pos hp23 hp3_mod2 hp3_cand hp34 hp4_mod3 hp4_cand hp45 hp5_cand
            hn_m hΔ_m hΔ_cases
        · exact contra_of_check3List (mem_candsStep6 (Nat.le_of_not_lt s2) hp2_lt hp2_mod hp2_cand) cert_b2_307_s3
            hd2 hd3 hd4 hp2_pos hp23 hp3_mod2 hp3_cand hp34 hp4_mod3 hp4_cand hp45 hp5_cand
            hn_m hΔ_m hΔ_cases
    · -- `p1 = 313`
      clear hd1
      have hadd : (313 : ℕ) + 1 = 314 := rfl
      rw [hadd] at hd2 hd3 hd4 hΔ_m hab_m
      have hns4 : stop4 (M2_4 * 313) (SM2_4 * 314) p2 = false :=
        stop4_false_of_ab hp2_pos hp23 hp34 hp45 hn_m hab_m
      have hp2_lt : p2 < 619 := by
        by_contra hge
        exact absurd (stop4_true_imp_ge (r := 619) (p := p2) (by norm_num) (Nat.le_of_not_lt hge) cert_b2_313_stop)
          (by rw [hns4]; decide)
      by_cases s1 : p2 < 373
      · exact contra_of_check3List (mem_candsStep6 hp12 s1 hp2_mod hp2_cand) cert_b2_313_s1
          hd2 hd3 hd4 hp2_pos hp23 hp3_mod2 hp3_cand hp34 hp4_mod3 hp4_cand hp45 hp5_cand
          hn_m hΔ_m hΔ_cases
      · exact contra_of_check3List (mem_candsStep6 (Nat.le_of_not_lt s1) hp2_lt hp2_mod hp2_cand) cert_b2_313_s2
          hd2 hd3 hd4 hp2_pos hp23 hp3_mod2 hp3_cand hp34 hp4_mod3 hp4_cand hp45 hp5_cand
          hn_m hΔ_m hΔ_cases
    · -- `p1 = 331`
      have hadd : (331 : ℕ) + 1 = 332 := rfl
      rw [hadd] at hd1 hd2 hd3 hd4 hΔ_m
      exact check4Tail_sound hd1 hd2 hd3 hd4 (by norm_num) hp12 hp2_mod hp2_cand
        hp23 hp3_mod2 hp3_cand hp34 hp4_mod3 hp4_cand hp45 hp5_cand hn_m hΔ_m hΔ_cases cert_b2_a4_331
    · -- `p1 = 337`
      have hadd : (337 : ℕ) + 1 = 338 := rfl
      rw [hadd] at hd1 hd2 hd3 hd4 hΔ_m
      exact check4Tail_sound hd1 hd2 hd3 hd4 (by norm_num) hp12 hp2_mod hp2_cand
        hp23 hp3_mod2 hp3_cand hp34 hp4_mod3 hp4_cand hp45 hp5_cand hn_m hΔ_m hΔ_cases cert_b2_a4_337
private lemma branch2_a6_dispatch
    {p1 p2 p3 p4 p5 Δ : ℕ}
    (hp1_283 : 283 ≤ p1) (hp1_mod : p1 % 6 = 1) (hp1_cand : candP p1 = true)
    (hp12 : p1 + 6 ≤ p2) (hp2_mod : p2 % 6 = 1) (hp2_cand : candP p2 = true)
    (hp23 : p2 + 6 ≤ p3) (hp3_mod : p3 % 6 = 1) (hp3_cand : candP p3 = true)
    (hp34 : p3 + 6 ≤ p4) (hp4_mod : p4 % 6 = 1) (hp4_cand : candP p4 = true)
    (hp45 : p4 + 6 ≤ p5) (hp5_cand : candP p5 = true)
    (hd1 : SM2_6 * (p1 + 1) < 2 * (M2_6 * p1))
    (hd2 : SM2_6 * (p1 + 1) * (p2 + 1) < 2 * (M2_6 * p1 * p2))
    (hd3 : SM2_6 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M2_6 * p1 * p2 * p3))
    (hd4 : SM2_6 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (M2_6 * p1 * p2 * p3 * p4))
    (hn_m : M2_6 * p1 * p2 * p3 * p4 * p5 < LIMIT)
    (hΔ_m : 2 * (M2_6 * p1 * p2 * p3 * p4 * p5) + Δ =
      SM2_6 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
    (hΔ_cases : Δ = 2 ∨ Δ = 14) : False := by
  have hab_m : 2 * (M2_6 * p1 * p2 * p3 * p4 * p5) <
      SM2_6 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
    rcases hΔ_cases with rfl | rfl <;> omega
  have hns5 : stop5 M2_6 SM2_6 p1 = false :=
    stop5_false_of_ab (by omega) hp12 hp23 hp34 hp45 hn_m hab_m
  have hp1_lt : p1 < 307 := by
    by_contra hge
    exact absurd (stop5_true_imp_ge (r := 307) (p := p1) (by norm_num) (by omega) cert_b2_a6_stop)
      (by rw [hns5]; decide)
  exact contra_of_check4List (mem_candsStep6 hp1_283 (by omega) (by omega) hp1_cand) cert_b2_a6_s1
    hd1 hd2 hd3 hd4 (by omega) hp12 (by omega) hp2_cand hp23 (by omega) hp3_cand
    hp34 (by omega) hp4_cand hp45 hp5_cand hn_m hΔ_m hΔ_cases

private lemma branch2_contra
    {a b a1 a2 a3 a4 a5 p1 p2 p3 p4 p5 n : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3) (hodd4 : Odd p4) (hodd5 : Odd p5)
    (hp1_lo : 279 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hn_eq : n = 75 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) : False := by
  have hp2_lo : 281 ≤ p2 := by omega
  have hp3_lo : 283 ≤ p3 := by omega
  have hp4_lo : 285 ≤ p4 := by omega
  have hp5_lo : 287 ≤ p5 := by omega
  rcases branch2_sigma ha1 ha2 ha3 ha4 ha5 hp1 hp2 hp3 hp4 hp5 hp1_lo hp12 hp23 hp34 hp45 hn_eq hdef with
    ⟨hn_pos, hsig_eq, hdef1, hdef2, hdef3, hdef4⟩
  rcases branch2_goodCov ha hb ha1 ha2 ha3 ha4 ha5 hp1 hp2 hp3 hp4 hp5 hp1_lo hp12 hp23 hp34 hp45 hn_eq hn_lt with
    ⟨U, hcov, hUeq⟩
  have hab : 2 * n < ∑ x ∈ n.divisors, x := two_mul_lt_sum_divisors hw.1
  have hodd_n : Odd n := by
    rw [hn_eq]
    exact (((((((by decide : Odd 75).mul (odd_pow_of_odd (by decide : Odd 7))).mul
      (odd_pow_of_odd (by decide : Odd 37))).mul (odd_pow_of_odd hodd1)).mul
      (odd_pow_of_odd hodd2)).mul (odd_pow_of_odd hodd3)).mul (odd_pow_of_odd hodd4)).mul
      (odd_pow_of_odd hodd5)
  set S := 124 * sigmaPE 7 a * sigmaPE 37 b *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
  have h4 : 4 ∣ S := by
    dsimp only [S]
    refine ⟨31 * sigmaPE 7 a * sigmaPE 37 b *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hsig_lt : S * (p5 - 1) < 2 * p5 * n := by
    have hmul1 : sigmaPE p5 a5 * (p5 - 1) < p5 * p5 ^ a5 := by
      simpa [pow_succ'] using sigmaPE_mul_pred_lt (lt_of_lt_of_le (by norm_num) hp5_lo) a5
    have hA4_pos : 0 < 124 * sigmaPE 7 a * sigmaPE 37 b *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num)
        (sigmaPE_pos 7 a)) (sigmaPE_pos 37 b)) (sigmaPE_pos p1 a1))
        (sigmaPE_pos p2 a2)) (sigmaPE_pos p3 a3)) (sigmaPE_pos p4 a4)
    calc S * (p5 - 1)
        = (124 * sigmaPE 7 a * sigmaPE 37 b *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (sigmaPE p5 a5 * (p5 - 1)) := by
            dsimp only [S]; ring
      _ < (124 * sigmaPE 7 a * sigmaPE 37 b *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (p5 * p5 ^ a5) :=
          Nat.mul_lt_mul_of_pos_left hmul1 hA4_pos
      _ ≤ (2 * (75 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * (p5 * p5 ^ a5) :=
          Nat.mul_le_mul_right _ (le_of_lt hdef4)
      _ = 2 * p5 * n := by rw [hn_eq]; ring
  rcases delta_2_or_14_of_goodCov hn_pos (le_trans (by norm_num) hp5_lo) hsig_eq hcov hUeq h4 hodd_n
    hsig_lt (by rwa [hsig_eq] at hab) hw.2 with ⟨Δ, hΔ_eq, hΔ_cases⟩
  have h3n : 3 ∣ n := ⟨25 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by rw [hn_eq]; ring⟩
  have h5n : 5 ∣ n := ⟨15 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by rw [hn_eq]; ring⟩
  rcases not_dvd3_not_dvd5_of_delta hΔ_eq hΔ_cases h3n h5n with ⟨hnd3S, hnd5S⟩
  have hp1_le : 279 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (le_trans (by norm_num) hp1_lo) ha1)
  have hp2_le : 281 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (le_trans (by norm_num) hp2_lo) ha2)
  have hp3_le : 283 ≤ p3 ^ a3 := le_trans hp3_lo (base_le_pow (le_trans (by norm_num) hp3_lo) ha3)
  have hp4_le : 285 ≤ p4 ^ a4 := le_trans hp4_lo (base_le_pow (le_trans (by norm_num) hp4_lo) ha4)
  have hp5_le : 287 ≤ p5 ^ a5 := le_trans hp5_lo (base_le_pow (le_trans (by norm_num) hp5_lo) ha5)
  have h37b_ge : 37 ≤ 37 ^ b := base_le_pow (by norm_num) hb
  -- Step 1: `a = 4 ∨ a = 6`
  have ha7 : a < 7 := by
    by_contra hge
    have h7p : 7 ^ 7 ≤ 7 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hge)
    have hlb : 75 * 7 ^ 7 * 37 * 279 * 281 * 283 * 285 * 287 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7p) h37b_ge)
        hp1_le) hp2_le) hp3_le) hp4_le) hp5_le
    have hlim : LIMIT ≤ 75 * 7 ^ 7 * 37 * 279 * 281 * 283 * 285 * 287 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  have hnd3_7 : ¬ 3 ∣ sigmaPE 7 a := fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 37 b *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by dsimp only [S]; ring⟩)
  have hnd5_7 : ¬ 5 ∣ sigmaPE 7 a := fun hd => hnd5S (dvd_trans hd ⟨124 * sigmaPE 37 b *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by dsimp only [S]; ring⟩)
  have ha_cases : a = 4 ∨ a = 6 := a_eq_4_or_6 ha ha7 hnd3_7 hnd5_7
  have ha4_ge : 4 ≤ a := by rcases ha_cases with rfl | rfl <;> norm_num
  have h7_4 : 7 ^ 4 ≤ 7 ^ a := Nat.pow_le_pow_right (by norm_num) ha4_ge
  -- Step 2: `b = 1`, `a1 = a2 = a3 = a4 = a5 = 1`
  have hb3 : b < 3 := by
    by_contra hge
    have h37p : 37 ^ 3 ≤ 37 ^ b := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hge)
    have hlb : 75 * 7 ^ 4 * 37 ^ 3 * 279 * 281 * 283 * 285 * 287 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_4) h37p)
        hp1_le) hp2_le) hp3_le) hp4_le) hp5_le
    have hlim : LIMIT ≤ 75 * 7 ^ 4 * 37 ^ 3 * 279 * 281 * 283 * 285 * 287 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  have hnd3_37 : ¬ 3 ∣ sigmaPE 37 b := fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 7 a *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by dsimp only [S]; ring⟩)
  have hb1 : b = 1 := b_eq_1 hb hb3 hnd3_37
  have ha1_eq : a1 = 1 := by
    by_contra hne
    have hsq : 279 ^ 2 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_lo 2)
        (Nat.pow_le_pow_right (le_trans (by norm_num) hp1_lo) (ge_two_of_ge_one_ne ha1 hne))
    have hlb : 75 * 7 ^ 4 * 37 * 279 ^ 2 * 281 * 283 * 285 * 287 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_4) h37b_ge)
        hsq) hp2_le) hp3_le) hp4_le) hp5_le
    have hlim : LIMIT ≤ 75 * 7 ^ 4 * 37 * 279 ^ 2 * 281 * 283 * 285 * 287 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  have ha2_eq : a2 = 1 := by
    by_contra hne
    have hsq : 281 ^ 2 ≤ p2 ^ a2 :=
      le_trans (Nat.pow_le_pow_left hp2_lo 2)
        (Nat.pow_le_pow_right (le_trans (by norm_num) hp2_lo) (ge_two_of_ge_one_ne ha2 hne))
    have hlb : 75 * 7 ^ 4 * 37 * 279 * 281 ^ 2 * 283 * 285 * 287 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_4) h37b_ge)
        hp1_le) hsq) hp3_le) hp4_le) hp5_le
    have hlim : LIMIT ≤ 75 * 7 ^ 4 * 37 * 279 * 281 ^ 2 * 283 * 285 * 287 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  have ha3_eq : a3 = 1 := by
    by_contra hne
    have hsq : 283 ^ 2 ≤ p3 ^ a3 :=
      le_trans (Nat.pow_le_pow_left hp3_lo 2)
        (Nat.pow_le_pow_right (le_trans (by norm_num) hp3_lo) (ge_two_of_ge_one_ne ha3 hne))
    have hlb : 75 * 7 ^ 4 * 37 * 279 * 281 * 283 ^ 2 * 285 * 287 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_4) h37b_ge)
        hp1_le) hp2_le) hsq) hp4_le) hp5_le
    have hlim : LIMIT ≤ 75 * 7 ^ 4 * 37 * 279 * 281 * 283 ^ 2 * 285 * 287 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  have ha4_eq : a4 = 1 := by
    by_contra hne
    have hsq : 285 ^ 2 ≤ p4 ^ a4 :=
      le_trans (Nat.pow_le_pow_left hp4_lo 2)
        (Nat.pow_le_pow_right (le_trans (by norm_num) hp4_lo) (ge_two_of_ge_one_ne ha4 hne))
    have hlb : 75 * 7 ^ 4 * 37 * 279 * 281 * 283 * 285 ^ 2 * 287 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_4) h37b_ge)
        hp1_le) hp2_le) hp3_le) hsq) hp5_le
    have hlim : LIMIT ≤ 75 * 7 ^ 4 * 37 * 279 * 281 * 283 * 285 ^ 2 * 287 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  have ha5_eq : a5 = 1 := by
    by_contra hne
    have hsq : 287 ^ 2 ≤ p5 ^ a5 :=
      le_trans (Nat.pow_le_pow_left hp5_lo 2)
        (Nat.pow_le_pow_right (le_trans (by norm_num) hp5_lo) (ge_two_of_ge_one_ne ha5 hne))
    have hlb : 75 * 7 ^ 4 * 37 * 279 * 281 * 283 * 285 * 287 ^ 2 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_4) h37b_ge)
        hp1_le) hp2_le) hp3_le) hp4_le) hsq
    have hlim : LIMIT ≤ 75 * 7 ^ 4 * 37 * 279 * 281 * 283 * 285 * 287 ^ 2 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hlb) hn_lt
  -- Step 3: `candP` and stride-6 spacing
  subst hb1 ha1_eq ha2_eq ha3_eq ha4_eq ha5_eq
  have hsp1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE, add_comm]
  have hsp2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE, add_comm]
  have hsp3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE, add_comm]
  have hsp4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE, add_comm]
  have hsp5 : sigmaPE p5 1 = p5 + 1 := by simp [sigmaPE, add_comm]
  have hS_simp : S = 124 * sigmaPE 7 a * sigmaPE 37 1 *
      (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
    dsimp only [S]; rw [hsp1, hsp2, hsp3, hsp4, hsp5]
  have hcand1 := candP_of_prime hp1 (le_trans (by norm_num) hp1_lo)
    (fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hS_simp]; ring⟩))
    (fun hd => hnd5S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hS_simp]; ring⟩))
  have hcand2 := candP_of_prime hp2 (le_trans (by norm_num) hp2_lo)
    (fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hS_simp]; ring⟩))
    (fun hd => hnd5S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hS_simp]; ring⟩))
  have hcand3 := candP_of_prime hp3 (le_trans (by norm_num) hp3_lo)
    (fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hS_simp]; ring⟩))
    (fun hd => hnd5S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hS_simp]; ring⟩))
  have hcand4 := candP_of_prime hp4 (le_trans (by norm_num) hp4_lo)
    (fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hS_simp]; ring⟩))
    (fun hd => hnd5S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hS_simp]; ring⟩))
  have hcand5 := candP_of_prime hp5 (le_trans (by norm_num) hp5_lo)
    (fun hd => hnd3S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hS_simp]; ring⟩))
    (fun hd => hnd5S (dvd_trans hd ⟨124 * sigmaPE 7 a * sigmaPE 37 1 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hS_simp]; ring⟩))
  have hp1_283 : 283 ≤ p1 := ge_283_of_ge_279_mod6 hp1_lo hcand1.2
  have hp12_6 : p1 + 6 ≤ p2 := add6_le_of_add2_mod6 hp12 hcand1.2 hcand2.2
  have hp23_6 : p2 + 6 ≤ p3 := add6_le_of_add2_mod6 hp23 hcand2.2 hcand3.2
  have hp34_6 : p3 + 6 ≤ p4 := add6_le_of_add2_mod6 hp34 hcand3.2 hcand4.2
  have hp45_6 : p4 + 6 ≤ p5 := add6_le_of_add2_mod6 hp45 hcand4.2 hcand5.2
  -- Step 4: Dispatch `a = 4` vs `a = 6`
  rcases ha_cases with rfl | rfl
  · have hM_eq : 75 * 7 ^ 4 * 37 ^ 1 = M2_4 := by unfold M2_4; norm_num
    have hSM_eq : 124 * sigmaPE 7 4 * sigmaPE 37 1 = SM2_4 := by decide
    have hn_lt' : 75 * 7 ^ 4 * 37 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1 * p5 ^ 1 < LIMIT := by
      rw [← hn_eq]; exact hn_lt
    have hn_m : M2_4 * p1 * p2 * p3 * p4 * p5 < LIMIT := by
      rw [← hM_eq]; simpa [pow_one] using hn_lt'
    have hΔ_m : 2 * (M2_4 * p1 * p2 * p3 * p4 * p5) + Δ =
        SM2_4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
      rw [← hM_eq, ← hSM_eq, ← hS_simp]; simpa [pow_one, hn_eq] using hΔ_eq
    have hd1 : SM2_4 * (p1 + 1) < 2 * (M2_4 * p1) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1] using hdef1
    have hd2 : SM2_4 * (p1 + 1) * (p2 + 1) < 2 * (M2_4 * p1 * p2) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1, hsp2] using hdef2
    have hd3 : SM2_4 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M2_4 * p1 * p2 * p3) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1, hsp2, hsp3] using hdef3
    have hd4 : SM2_4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (M2_4 * p1 * p2 * p3 * p4) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1, hsp2, hsp3, hsp4] using hdef4
    exact branch2_a4_dispatch hp1_283 hcand1.2 hcand1.1 hp12_6 hcand2.2 hcand2.1
      hp23_6 hcand3.2 hcand3.1 hp34_6 hcand4.2 hcand4.1 hp45_6 hcand5.1
      hd1 hd2 hd3 hd4 hn_m hΔ_m hΔ_cases
  · have hM_eq : 75 * 7 ^ 6 * 37 ^ 1 = M2_6 := by unfold M2_6; norm_num
    have hSM_eq : 124 * sigmaPE 7 6 * sigmaPE 37 1 = SM2_6 := by decide
    have hn_lt' : 75 * 7 ^ 6 * 37 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1 * p5 ^ 1 < LIMIT := by
      rw [← hn_eq]; exact hn_lt
    have hn_m : M2_6 * p1 * p2 * p3 * p4 * p5 < LIMIT := by
      rw [← hM_eq]; simpa [pow_one] using hn_lt'
    have hΔ_m : 2 * (M2_6 * p1 * p2 * p3 * p4 * p5) + Δ =
        SM2_6 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
      rw [← hM_eq, ← hSM_eq, ← hS_simp]; simpa [pow_one, hn_eq] using hΔ_eq
    have hd1 : SM2_6 * (p1 + 1) < 2 * (M2_6 * p1) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1] using hdef1
    have hd2 : SM2_6 * (p1 + 1) * (p2 + 1) < 2 * (M2_6 * p1 * p2) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1, hsp2] using hdef2
    have hd3 : SM2_6 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M2_6 * p1 * p2 * p3) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1, hsp2, hsp3] using hdef3
    have hd4 : SM2_6 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (M2_6 * p1 * p2 * p3 * p4) := by
      rw [← hM_eq, ← hSM_eq]; simpa [pow_one, hsp1, hsp2, hsp3, hsp4] using hdef4
    exact branch2_a6_dispatch hp1_283 hcand1.2 hcand1.1 hp12_6 hcand2.2 hcand2.1
      hp23_6 hcand3.2 hcand3.1 hp34_6 hcand4.2 hcand4.1 hp45_6 hcand5.1
      hd1 hd2 hd3 hd4 hn_m hΔ_m hΔ_cases

/- ### Part 8: Final `branch1` and `branch2` unpacking for `OMA.solution` -/

theorem branch1 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 2, true), (7, 2, false), (37, 1, false), (241, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 243) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p7, a⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p37, b⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p241, c⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  cases hxs with | cons hx3 h1 =>
  cases h1 with | cons hx5 h2 =>
  cases h2 with | cons hx7 h3 =>
  cases h3 with | cons hx37 h4 =>
  cases h4 with | cons hx241 _ =>
  rcases hx3 with ⟨_, rfl, _, he3⟩; have he3' : e3 = 1 := (he3 rfl).symm; subst he3'
  rcases hx5 with ⟨_, rfl, _, he5⟩; have he5' : e5 = 2 := (he5 rfl).symm; subst he5'
  rcases hx7 with ⟨_, rfl, ha, _⟩
  rcases hx37 with ⟨_, rfl, hb, _⟩
  rcases hx241 with ⟨_, rfl, hc, _⟩
  dsimp only at ha hb hc
  rcases ys with _ | ⟨⟨p1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p3', a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p4, a4⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3', hodd3, ha3, hp34, _, hp4, hodd4, ha4, _⟩
  have hn_eq : n = 75 * 7 ^ a * 37 ^ b * 241 ^ c * p1 ^ a1 * p2 ^ a2 * p3' ^ a3 * p4 ^ a4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  exact branch1_contra ha hb hc ha1 ha2 ha3 ha4 hp1 hp2 hp3' hp4 hodd1 hodd2 hodd3 hodd4
    hp1_lo hp12 hp23 hp34 hn_eq hn_lt hw hdef

theorem branch2 :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 1, true), (5, 2, true), (7, 2, false), (37, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 279) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p7, a⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p37, b⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  cases hxs with | cons hx3 h1 =>
  cases h1 with | cons hx5 h2 =>
  cases h2 with | cons hx7 h3 =>
  cases h3 with | cons hx37 _ =>
  rcases hx3 with ⟨_, rfl, _, he3⟩; have he3' : e3 = 1 := (he3 rfl).symm; subst he3'
  rcases hx5 with ⟨_, rfl, _, he5⟩; have he5' : e5 = 2 := (he5 rfl).symm; subst he5'
  rcases hx7 with ⟨_, rfl, ha, _⟩
  rcases hx37 with ⟨_, rfl, hb, _⟩
  dsimp only at ha hb
  rcases ys with _ | ⟨⟨p1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p3', a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p4, a4⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p5', a5⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3', hodd3, ha3,
    hp34, _, hp4, hodd4, ha4, hp45, _, hp5', hodd5, ha5, _⟩
  have hn_eq : n = 75 * 7 ^ a * 37 ^ b * p1 ^ a1 * p2 ^ a2 * p3' ^ a3 * p4 ^ a4 * p5' ^ a5 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  exact branch2_contra ha hb ha1 ha2 ha3 ha4 ha5 hp1 hp2 hp3' hp4 hp5'
    hodd1 hodd2 hodd3 hodd4 hodd5 hp1_lo hp12 hp23 hp34 hp45 hn_eq hn_lt hw hdef

end Erdos470Cutoff243_279H4_3675

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 :=
  ⟨Erdos470Cutoff243_279H4_3675.branch1, Erdos470Cutoff243_279H4_3675.branch2⟩
