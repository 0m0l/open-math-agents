import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
# Three-Tail Closure (`41, 47, 67` / cutoff `69`) on `3·5·13·19` (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1`:
`closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (41, 1, false), (47, 1, false), (67, 1, false)] 69 3 (10 ^ 21)`.

## Proof structure
1. **Part A (`3,705 = 3·5·13·19` `GoodCov` base and unique excess `Δ = 30`):**
   - Reuses `@bdolan02`'s verified `base3705_goodCov` (`[0, 2965] \ {2, 7, 10, 11, 12, 26, 30, 46, 49}`)
     and residue tables `res13_cover` (`285`, `B = 25`), `res19_cover` (`195`, `B = 68`).
   - Primality gives minimal tails `[71, 73, 79]`, with `M₅ ≥ 15·13·19·41·47·67 = 478,348,845`.
   - `branch_goodCov` lifts across `13^(a-1), 19^(b-1), 41^c, 47^d, 67^e, p₁^a₁ (≤ 12,890), p₂^a₂ (≤ 171,700), p₃^a₃ (≤ 404,350,000)`
     with `51·p + 48 ≤ U` at every step (≥ 96x margin on the final step).
   - `61 ≤ 79 ≤ p₃` gives `30 · Δ < n` ⇒ `isGap Δ = true`; `24 ∣ σ(n)`, `3 ∣ n`, `Odd n` uniquely isolate
     **`Δ = 30`** (`2n + 30 = σ(n)`), ruling out `r ∣ σ(n)` for `r ∈ {13, 19, 41, 47, 67, p₁, p₂, p₃}`.
2. **Part B (3-tail executable checker + 3 balanced `decide +kernel` shards):**
   - `checkP3` / `checkA2Loop` / `checkP2Blocks` (`1 × 64`) / `checkA1Loop` / `checkP1Blocks` (`1 × 64`) /
     `checkPrefix` / `checkExpE..A` exhaustively verify zero solutions across all `3,258` candidate `p₂` evaluations
     in 3 shards (`cert_a1`: `577`, `cert_a2`: `1,447`, `cert_a3p`: `1,234`).

## Attribution
- Erdős Problem #470 (`odd_weird_10_pow_21`), Wenjie Fang (2022), *Odd weird numbers*, `arXiv:2207.12906`.
- Defining reduction `parent 7e9ba7b244ada0f288e31a19579610b6bc676559` (main `7e53799a473ebde2d840e41385c78dc8bb5b42c0`).
- Reuses `@bdolan02`'s accepted `3,705` `GoodCov` base and sibling proofs (`...R1.H2.R1.H2.R1.H4`, `...R1.H4.R1.H3.R1.H3`, `...R1.H4.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1`, `...R1.H3.R1.H2.R1.H3.R1.H1`).
- Proof formalization of `H1`: `@bdolan02`.
-/

namespace Erdos470Cutoff69H1_3705

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE`, monotonicity, parity, and pseudoperfect helpers -/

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

private lemma two_dvd_sigmaPE_of_odd {p e : ℕ} (hp : Odd p) (he : Odd e) :
    2 ∣ sigmaPE p e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by rfl, sigmaPE_one]
    rcases hp with ⟨m, rfl⟩
    exact ⟨m + 1, by ring⟩
  | succ k ih =>
    have hstep : sigmaPE p (2 * (k + 1) + 1) =
        sigmaPE p (2 * k + 1) + p ^ (2 * k + 2) + p ^ (2 * k + 3) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, sigmaPE, sigmaPE]
    rw [hstep]
    have hodd1 : Odd (p ^ (2 * k + 2)) := hp.pow
    have hodd2 : Odd (p ^ (2 * k + 3)) := hp.pow
    rcases ih with ⟨a, ha⟩
    rcases hodd1 with ⟨b, hb⟩
    rcases hodd2 with ⟨c, hc⟩
    exact ⟨a + b + c + 1, by omega⟩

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

private def seed10List : List ℕ := [1, 3, 5, 13, 15, 19, 39, 57, 65, 95]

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




/- ### Part 3: Shared helpers, Part A (`GoodCov` lift and `σ(n) = 2 * n + 30`) -/

private lemma coprime_of_prime_gt {p m : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    Nat.Coprime m p :=
  (hp.coprime_iff_not_dvd.mpr hnd).symm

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

private lemma two_mul_lt_sum_divisors {n : ℕ} (hab : n.Abundant) :
    2 * n < ∑ d ∈ n.divisors, d := by
  have hprop : n < ∑ d ∈ n.properDivisors, d := hab
  have hsum : ∑ d ∈ n.properDivisors, d + n = ∑ d ∈ n.divisors, d :=
    (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)).symm
  omega

private lemma odd_pow_of_odd {p e : ℕ} (hp : Odd p) : Odd (p ^ e) := hp.pow

private lemma not_dvd_15_13_19 {p a b : ℕ} (hp : p.Prime) (hlo : 23 ≤ p) :
    ¬ p ∣ 15 * 13 ^ a * 19 ^ b := by
  intro hd
  rcases hp.dvd_mul.mp hd with h1 | h19
  · rcases hp.dvd_mul.mp h1 with h15 | h13
    · rcases hp.dvd_mul.mp (show p ∣ 3 * 5 from h15) with h3 | h5
      · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := hp.dvd_of_dvd_pow h13; have := Nat.le_of_dvd (by norm_num) this; omega
  · have := hp.dvd_of_dvd_pow h19; have := Nat.le_of_dvd (by norm_num) this; omega

private lemma not_dvd_prefix_5 {p a b c d e : ℕ}
    (hp : p.Prime) (hlo : 71 ≤ p) :
    ¬ p ∣ 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e := by
  intro hd
  rcases hp.dvd_mul.mp hd with h1 | h67
  · rcases hp.dvd_mul.mp h1 with h2 | h47
    · rcases hp.dvd_mul.mp h2 with h3 | h41
      · exact not_dvd_15_13_19 hp (by omega) h3
      · have := hp.dvd_of_dvd_pow h41; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp.dvd_of_dvd_pow h47; have := Nat.le_of_dvd (by norm_num) this; omega
  · have := hp.dvd_of_dvd_pow h67; have := Nat.le_of_dvd (by norm_num) this; omega

private lemma branch_goodCov
    {a b c d e a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_lo : 71 ≤ p1) (hp2_lo : 73 ≤ p2) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) :
    ∃ U, GoodCov n.divisors U ∧ 3705 * U = 2965 * n := by
  have h13p : Nat.Prime 13 := by norm_num
  have h19p : Nat.Prime 19 := by norm_num
  have h41p : Nat.Prime 41 := by norm_num
  have h47p : Nat.Prime 47 := by norm_num
  have h67p : Nat.Prime 67 := by norm_num
  have h13_ge : 13 ≤ 13 ^ a := base_le_pow (by norm_num) ha
  have h19_ge : 19 ≤ 19 ^ b := base_le_pow (by norm_num) hb
  have h41_ge : 41 ≤ 41 ^ c := base_le_pow (by norm_num) hc
  have h47_ge : 47 ≤ 47 ^ d := base_le_pow (by norm_num) hd
  have h67_ge : 67 ≤ 67 ^ e := base_le_pow (by norm_num) he
  have hp1_le_pow : p1 ≤ p1 ^ a1 := base_le_pow (by omega) ha1
  have hp2_le_pow : p2 ≤ p2 ^ a2 := base_le_pow (by omega) ha2
  have hp3_le_pow : p3 ≤ p3 ^ a3 := base_le_pow (by omega) ha3
  have hM5_ge : 478348845 ≤ 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e := by
    calc 478348845 = 15 * 13 * 19 * 41 * 47 * 67 := by norm_num
      _ ≤ 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 15 h13_ge) h19_ge) h41_ge) h47_ge) h67_ge
  have hp1_ub : p1 ≤ 12890 := by
    by_contra hgt
    have h1 : 12890 ≤ p1 := by omega
    have h2 : 12890 ≤ p2 := by omega
    have h3 : 12890 ≤ p3 := by omega
    have hge : 478348845 * 12890 * 12890 * 12890 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge
        (le_trans h1 hp1_le_pow)) (le_trans h2 hp2_le_pow)) (le_trans h3 hp3_le_pow)
    have hlim : LIMIT ≤ 478348845 * 12890 * 12890 * 12890 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hge) hn_lt
  have hp2_ub : p2 ≤ 171700 := by
    by_contra hgt
    have h2 : 171700 ≤ p2 := by omega
    have h3 : 171700 ≤ p3 := by omega
    have hge : 478348845 * 71 * 171700 * 171700 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge
        (le_trans hp1_lo hp1_le_pow)) (le_trans h2 hp2_le_pow)) (le_trans h3 hp3_le_pow)
    have hlim : LIMIT ≤ 478348845 * 71 * 171700 * 171700 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hge) hn_lt
  have hp3_ub : p3 ≤ 404350000 := by
    by_contra hgt
    have h3 : 404350000 ≤ p3 := by omega
    have hge : 478348845 * 71 * 73 * 404350000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge
        (le_trans hp1_lo hp1_le_pow)) (le_trans hp2_lo hp2_le_pow)) (le_trans h3 hp3_le_pow)
    have hlim : LIMIT ≤ 478348845 * 71 * 73 * 404350000 := by unfold LIMIT; norm_num
    exact not_lt_of_ge (le_trans hlim hge) hn_lt
  have hcov1 : GoodCov (3705 * 13 ^ (a - 1)).divisors (2965 * 13 ^ (a - 1)) :=
    goodCov_mul_res_pow (by norm_num) h13p (by decide : 285 ∣ 3705) (by decide : ¬ 13 ∣ 285)
      res13_cover base3705_goodCov (by norm_num) (a - 1)
  set m1 := 3705 * 13 ^ (a - 1)
  set U1 := 2965 * 13 ^ (a - 1)
  have hm1_pos : 0 < m1 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  have hU1_ge : 2965 ≤ U1 := Nat.le_mul_of_pos_right 2965 (Nat.pow_pos (by norm_num))
  have h195_dvd : 195 ∣ m1 := dvd_trans (by decide : 195 ∣ 3705) ⟨13 ^ (a - 1), rfl⟩
  have hcov2 : GoodCov (m1 * 19 ^ (b - 1)).divisors (U1 * 19 ^ (b - 1)) :=
    goodCov_mul_res_pow hm1_pos h19p h195_dvd (by decide : ¬ 19 ∣ 195)
      res19_cover hcov1 (le_trans (by norm_num) hU1_ge) (b - 1)
  have h13a : 13 ^ a = 13 * 13 ^ (a - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
  have h19b : 19 ^ b = 19 * 19 ^ (b - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  have hm2_eq : m1 * 19 ^ (b - 1) = 15 * 13 ^ a * 19 ^ b := by
    dsimp only [m1]; rw [h13a, h19b]; ring
  rw [hm2_eq] at hcov2
  set m2 := 15 * 13 ^ a * 19 ^ b
  set U2 := U1 * 19 ^ (b - 1)
  have hm2_pos : 0 < m2 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))
  have hU2_ge : 2965 ≤ U2 := le_trans hU1_ge (Nat.le_mul_of_pos_right U1 (Nat.pow_pos (by norm_num)))
  have hcov3 : GoodCov (m2 * 41 ^ c).divisors (U2 * 41 ^ c) :=
    goodCov_mul_prime_pow hm2_pos h41p (not_dvd_15_13_19 h41p (by norm_num)) hcov2
      (le_trans (by norm_num) hU2_ge) c
  set m3 := m2 * 41 ^ c
  set U3 := U2 * 41 ^ c
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos (by norm_num))
  have hU3_ge : 2965 * 41 ≤ U3 := Nat.mul_le_mul hU2_ge h41_ge
  have hnd47 : ¬ 47 ∣ m3 := fun h => by
    rcases h47p.dvd_mul.mp h with h1 | h2
    · exact not_dvd_15_13_19 h47p (by norm_num) h1
    · have := h47p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcov4 : GoodCov (m3 * 47 ^ d).divisors (U3 * 47 ^ d) :=
    goodCov_mul_prime_pow hm3_pos h47p hnd47 hcov3 (le_trans (by norm_num) hU3_ge) d
  set m4 := m3 * 47 ^ d
  set U4 := U3 * 47 ^ d
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (Nat.pow_pos (by norm_num))
  have hU4_ge : 2965 * 41 * 47 ≤ U4 := Nat.mul_le_mul hU3_ge h47_ge
  have hnd67 : ¬ 67 ∣ m4 := fun h => by
    rcases h67p.dvd_mul.mp h with h1 | h2
    · rcases h67p.dvd_mul.mp h1 with h1' | h41c
      · exact not_dvd_15_13_19 h67p (by norm_num) h1'
      · have := h67p.dvd_of_dvd_pow h41c; have := Nat.le_of_dvd (by norm_num) this; omega
    · have := h67p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega
  have hcov5 : GoodCov (m4 * 67 ^ e).divisors (U4 * 67 ^ e) :=
    goodCov_mul_prime_pow hm4_pos h67p hnd67 hcov4 (le_trans (by norm_num) hU4_ge) e
  set m5 := m4 * 67 ^ e
  set U5 := U4 * 67 ^ e
  have hm5_pos : 0 < m5 := Nat.mul_pos hm4_pos (Nat.pow_pos (by norm_num))
  have hU5_ge : 2965 * 41 * 47 * 67 ≤ U5 := Nat.mul_le_mul hU4_ge h67_ge
  have hcov6 : GoodCov (m5 * p1 ^ a1).divisors (U5 * p1 ^ a1) :=
    goodCov_mul_prime_pow hm5_pos hp1 (not_dvd_prefix_5 hp1 hp1_lo) hcov5
      (le_trans (by omega : 51 * p1 + 48 ≤ 2965 * 41 * 47 * 67) hU5_ge) a1
  set m6 := m5 * p1 ^ a1
  set U6 := U5 * p1 ^ a1
  have hm6_pos : 0 < m6 := Nat.mul_pos hm5_pos (Nat.pow_pos hp1.pos)
  have hU6_ge : 2965 * 41 * 47 * 67 * 71 ≤ U6 := Nat.mul_le_mul hU5_ge (le_trans hp1_lo hp1_le_pow)
  have hndp2 : ¬ p2 ∣ m6 := fun h => by
    rcases hp2.dvd_mul.mp h with h1 | h2
    · exact not_dvd_prefix_5 hp2 (by omega) h1
    · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcov7 : GoodCov (m6 * p2 ^ a2).divisors (U6 * p2 ^ a2) :=
    goodCov_mul_prime_pow hm6_pos hp2 hndp2 hcov6
      (le_trans (by omega : 51 * p2 + 48 ≤ 2965 * 41 * 47 * 67 * 71) hU6_ge) a2
  set m7 := m6 * p2 ^ a2
  set U7 := U6 * p2 ^ a2
  have hm7_pos : 0 < m7 := Nat.mul_pos hm6_pos (Nat.pow_pos hp2.pos)
  have hU7_ge : 2965 * 41 * 47 * 67 * 71 * 73 ≤ U7 := Nat.mul_le_mul hU6_ge (le_trans hp2_lo hp2_le_pow)
  have hndp3 : ¬ p3 ∣ m7 := fun h => by
    rcases hp3.dvd_mul.mp h with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · exact not_dvd_prefix_5 hp3 (by omega) h1'
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcov8 : GoodCov (m7 * p3 ^ a3).divisors (U7 * p3 ^ a3) :=
    goodCov_mul_prime_pow hm7_pos hp3 hndp3 hcov7
      (le_trans (by omega : 51 * p3 + 48 ≤ 2965 * 41 * 47 * 67 * 71 * 73) hU7_ge) a3
  have hm8_eq : m7 * p3 ^ a3 = n := by rw [hn_eq]
  rw [hm8_eq] at hcov8
  refine ⟨U7 * p3 ^ a3, hcov8, ?_⟩
  rw [hn_eq]
  dsimp only [U7, U6, U5, U4, U3, U2, U1, m7, m6, m5, m4, m3, m2]
  rw [h13a, h19b]
  ring

private lemma delta_le_U_3705 {s n U pLast : ℕ}
    (hpLast_lo : 61 ≤ pLast)
    (hsig_lt : s * (pLast - 1) < 2 * pLast * n)
    (hUeq : 3705 * U = 2965 * n)
    (hab : 2 * n < s) :
    s - 2 * n ≤ U ∧ s - 2 * n < n := by
  have hΔ_lt : (s - 2 * n) * (pLast - 1) < 2 * n := by
    have h1 : (s - 2 * n) * (pLast - 1) + 2 * n * (pLast - 1) = s * (pLast - 1) := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : 2 * n * (pLast - 1) + 2 * n = 2 * pLast * n := by
      have : 2 * n * (pLast - 1) + 2 * n = 2 * n * ((pLast - 1) + 1) := by ring
      rw [this, Nat.sub_add_cancel (by omega)]; ring
    omega
  have h60 : (s - 2 * n) * 60 < 2 * n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : 60 ≤ pLast - 1)) hΔ_lt
  have h30 : 30 * (s - 2 * n) < n := by clear hUeq; omega
  have hmul : 3705 * (s - 2 * n) ≤ 3705 * U := by
    rw [hUeq]
    have h1 : 3705 * (s - 2 * n) ≤ 2965 * (30 * (s - 2 * n)) := by
      have : 3705 * (s - 2 * n) ≤ (2965 * 30) * (s - 2 * n) :=
        Nat.mul_le_mul_right _ (by norm_num)
      rw [← mul_assoc]; exact this
    have h2 : 2965 * (30 * (s - 2 * n)) ≤ 2965 * n := Nat.mul_le_mul_left 2965 (le_of_lt h30)
    exact le_trans h1 h2
  exact ⟨Nat.le_of_mul_le_mul_left hmul (by norm_num), by clear hUeq; omega⟩

private lemma gap_eq_30 {Δ : ℕ} (hgap : isGap Δ = true) (hmod4 : Δ % 4 = 2) (h3 : 3 ∣ Δ) :
    Δ = 30 := by
  simp only [isGap, Bool.or_eq_true, beq_iff_eq] at hgap
  rcases h3 with ⟨k, hk⟩
  rcases hgap with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> omega

private lemma delta_eq_30_of_goodCov {n s U pLast : ℕ}
    (hn_pos : 0 < n) (hpLast_lo : 61 ≤ pLast)
    (hsig : ∑ d ∈ n.divisors, d = s)
    (hcov : GoodCov n.divisors U) (hUeq : 3705 * U = 2965 * n)
    (h24 : 24 ∣ s) (h3n : 3 ∣ n) (hodd : Odd n)
    (hsig_lt : s * (pLast - 1) < 2 * pLast * n)
    (hab : 2 * n < s) (hnp : ¬ n.Pseudoperfect) :
    2 * n + 30 = s := by
  rcases delta_le_U_3705 hpLast_lo hsig_lt hUeq hab with ⟨hΔ_le_U, hΔ_lt_n⟩
  have hgap : isGap (s - 2 * n) = true := by
    by_contra hng
    have hfalse : isGap (s - 2 * n) = false := Bool.eq_false_iff.mpr hng
    rcases hcov (s - 2 * n) hΔ_le_U hfalse with ⟨T, hTsub, hTsum⟩
    have hTprop : T ⊆ n.properDivisors := subset_properDivisors_of_sum_lt hTsub (by omega)
    exact hnp (pseudoperfect_of_sub_eq hn_pos (by rwa [hsig]) hTprop (by rw [hsig, hTsum]))
  have hmod4 : (s - 2 * n) % 4 = 2 := by
    rcases h24 with ⟨k, rfl⟩
    rcases hodd with ⟨m, rfl⟩
    omega
  have h3Δ : 3 ∣ (s - 2 * n) := by
    rcases h24 with ⟨k, rfl⟩
    rcases h3n with ⟨m, rfl⟩
    exact ⟨8 * k - 2 * m, by omega⟩
  have h30 : s - 2 * n = 30 := gap_eq_30 hgap hmod4 h3Δ
  omega

private lemma not_dvd_of_delta30 {s n r : ℕ}
    (hΔ : 2 * n + 30 = s) (hrn : r ∣ n) (hr30 : ¬ r ∣ 30) : ¬ r ∣ s := by
  intro hrs
  apply hr30
  have h2n : r ∣ 2 * n := dvd_mul_of_dvd_right hrn 2
  have : 30 = s - 2 * n := by omega
  rw [this]
  exact Nat.dvd_sub hrs h2n


/- ### Part 4: Three-tail executable checker and soundness -/

private def notDiv67 (p : ℕ) : Bool :=
  p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 && p % 13 != 0 &&
  p % 17 != 0 && p % 19 != 0 && p % 23 != 0 && p % 29 != 0 && p % 31 != 0 &&
  p % 37 != 0 && p % 41 != 0 && p % 43 != 0 && p % 47 != 0 && p % 53 != 0 &&
  p % 59 != 0 && p % 61 != 0 && p % 67 != 0

private lemma notDiv67_of_prime {p : ℕ} (hp : p.Prime) (hlo : 71 ≤ p) :
    notDiv67 p = true := by
  have hmod : ∀ q, 1 < q → q < p → p % q ≠ 0 := by
    intro q hq1 hq2 h0
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
  simp [notDiv67,
    hmod 3 (by norm_num) (by omega), hmod 5 (by norm_num) (by omega),
    hmod 7 (by norm_num) (by omega), hmod 11 (by norm_num) (by omega),
    hmod 13 (by norm_num) (by omega), hmod 17 (by norm_num) (by omega),
    hmod 19 (by norm_num) (by omega), hmod 23 (by norm_num) (by omega),
    hmod 29 (by norm_num) (by omega), hmod 31 (by norm_num) (by omega),
    hmod 37 (by norm_num) (by omega), hmod 41 (by norm_num) (by omega),
    hmod 43 (by norm_num) (by omega), hmod 47 (by norm_num) (by omega),
    hmod 53 (by norm_num) (by omega), hmod 59 (by norm_num) (by omega),
    hmod 61 (by norm_num) (by omega), hmod 67 (by norm_num) (by omega)]

private def badS (S : ℕ) : Bool :=
  S % 13 == 0 || S % 19 == 0 || S % 41 == 0 || S % 47 == 0 || S % 67 == 0

private lemma badS_false_of_not_dvd {S : ℕ}
    (h13 : ¬ 13 ∣ S) (h19 : ¬ 19 ∣ S) (h41 : ¬ 41 ∣ S) (h47 : ¬ 47 ∣ S) (h67 : ¬ 67 ∣ S) :
    badS S = false := by
  simp only [badS, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨⟨fun h => h13 (Nat.dvd_of_mod_eq_zero h),
    fun h => h19 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h41 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h47 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h67 (Nat.dvd_of_mod_eq_zero h)⟩

private def checkA3Hi (M2 SM2 p3 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, a3 =>
    let M3 := M2 * p3 ^ a3
    if LIMIT ≤ M3 then true
    else (2 * M3 + 30 != SM2 * sigmaPE p3 a3) && checkA3Hi M2 SM2 p3 fuel (a3 + 1)

private def checkP3 (M2 SM2 p2 : ℕ) : Bool :=
  if 2 * M2 ≤ SM2 then true
  else
    let D2 := 2 * M2 - SM2
    let ok1 :=
      if 30 < SM2 && (SM2 - 30) % D2 == 0 then
        let p3 := (SM2 - 30) / D2
        !(p2 + 2 ≤ p3 && M2 * p3 < LIMIT && notDiv67 p3 && !(badS (p3 + 1)) && SM2 % p3 != 0)
      else true
    let p3h := SM2 / D2 + 1
    let ok2 :=
      if p2 + 2 ≤ p3h && M2 * p3h * p3h < LIMIT then
        checkA3Hi M2 SM2 p3h 10 2
      else true
    ok1 && ok2

private def checkA2Loop (M1 SM1 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, a2 =>
    let M2 := M1 * p2 ^ a2
    if LIMIT ≤ M2 * (p2 + 2) then true
    else
      let s2 := sigmaPE p2 a2
      (if badS s2 || SM1 % p2 == 0 then true else checkP3 M2 (SM1 * s2) p2) &&
      checkA2Loop M1 SM1 p2 fuel (a2 + 1)

private def stopP2 (M1 SM1 p2 : ℕ) : Bool :=
  decide (SM1 * p2 * (p2 + 2) ≤ 2 * M1 * (p2 - 1) * (p2 + 1)) || decide (LIMIT ≤ M1 * p2 * (p2 + 2))

private def checkP2Block (M1 SM1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, p2 =>
    if stopP2 M1 SM1 p2 then true
    else (if notDiv67 p2 then checkA2Loop M1 SM1 p2 10 1 else true) &&
         checkP2Block M1 SM1 k (p2 + 2)

private def checkP2Blocks (M1 SM1 : ℕ) : ℕ → ℕ → Bool
  | 0, p2 => stopP2 M1 SM1 p2
  | b + 1, p2 =>
    if stopP2 M1 SM1 p2 then true
    else checkP2Block M1 SM1 64 p2 && checkP2Blocks M1 SM1 b (p2 + 128)

private def checkP2Range (M1 SM1 p1 : ℕ) : Bool :=
  if 2 * M1 ≤ SM1 then true
  else
    let d0 := SM1 / (2 * M1 - SM1) + 1
    let lo0 := if d0 < p1 + 2 then p1 + 2 else d0
    let lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
    checkP2Blocks M1 SM1 1 lo

private def checkA1Loop (M SM p1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, a1 =>
    let M1 := M * p1 ^ a1
    if LIMIT ≤ M1 * (p1 + 2) * (p1 + 4) then true
    else
      let s1 := sigmaPE p1 a1
      (if badS s1 || SM % p1 == 0 then true else checkP2Range M1 (SM * s1) p1) &&
      checkA1Loop M SM p1 fuel (a1 + 1)

private def stopP1 (M SM p1 : ℕ) : Bool :=
  decide (SM * p1 * (p1 + 2) * (p1 + 4) ≤ 2 * M * (p1 - 1) * (p1 + 1) * (p1 + 3)) ||
  decide (LIMIT ≤ M * p1 * (p1 + 2) * (p1 + 4))

private def checkP1Block (M SM : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, p1 =>
    if stopP1 M SM p1 then true
    else (if notDiv67 p1 then checkA1Loop M SM p1 10 1 else true) &&
         checkP1Block M SM k (p1 + 2)

private def checkP1Blocks (M SM : ℕ) : ℕ → ℕ → Bool
  | 0, p1 => stopP1 M SM p1
  | b + 1, p1 =>
    if stopP1 M SM p1 then true
    else checkP1Block M SM 64 p1 && checkP1Blocks M SM b (p1 + 128)

private def checkPrefix (M SM : ℕ) : Bool :=
  if 2 * M ≤ SM then true
  else
    let d0 := SM / (2 * M - SM) + 1
    let lo0 := if d0 < 71 then 71 else d0
    let lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
    checkP1Blocks M SM 1 lo

private def checkExpE (Md SMd : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let Me := Md * 67 ^ e
    if LIMIT ≤ Me * (71 * 73 * 79) then true
    else
      let se := sigmaPE 67 e
      (if badS se then true else checkPrefix Me (SMd * se)) &&
      checkExpE Md SMd fuel (e + 1)

private def checkExpD (Mc SMc : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    let Md := Mc * 47 ^ d
    if LIMIT ≤ Md * (67 * 71 * 73 * 79) then true
    else
      let sd := sigmaPE 47 d
      (if badS sd then true else checkExpE Md (SMc * sd) 10 1) &&
      checkExpD Mc SMc fuel (d + 1)

private def checkExpC (Mb SMb : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, c =>
    let Mc := Mb * 41 ^ c
    if LIMIT ≤ Mc * (47 * 67 * 71 * 73 * 79) then true
    else
      let sc := sigmaPE 41 c
      (if badS sc then true else checkExpD Mc (SMb * sc) 10 1) &&
      checkExpC Mb SMb fuel (c + 1)

private def checkExpB (Ma SMa : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b =>
    let Mb := Ma * 19 ^ b
    if LIMIT ≤ Mb * (41 * 47 * 67 * 71 * 73 * 79) then true
    else
      let sb := sigmaPE 19 b
      (if badS sb then true else checkExpC Mb (SMa * sb) 10 1) &&
      checkExpB Ma SMa fuel (b + 1)

private def checkExpA : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, a =>
    let Ma := 15 * 13 ^ a
    if LIMIT ≤ Ma * (19 * 41 * 47 * 67 * 71 * 73 * 79) then true
    else
      let sa := sigmaPE 13 a
      (if badS sa then true else checkExpB Ma (24 * sa) 10 1) &&
      checkExpA fuel (a + 1)

/- #### Soundness lemmas for Part B -/

private lemma p_ge_of_deficient {M SM p : ℕ}
    (hDefM : SM < 2 * M) (hDefMp : SM * (p + 1) < 2 * M * p) :
    SM / (2 * M - SM) + 1 ≤ p := by
  set D := 2 * M - SM
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hlt : SM < D * p := by
    have h1 : D * p + SM * p = 2 * M * p := by
      dsimp only [D]; rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : SM * (p + 1) = SM * p + SM := by ring
    omega
  have hdiv : D * (SM / D) ≤ SM := Nat.mul_div_le SM D
  have hq_lt : SM / D < p := by
    by_contra hge
    have : D * p ≤ D * (SM / D) := Nat.mul_le_mul_left D (by omega)
    omega
  omega

private lemma p3_eq_div_add_one {M2 SM2 p3 a3 : ℕ}
    (hDef2 : SM2 < 2 * M2) (hp3_gt1 : 1 < p3)
    (hDef_prev : SM2 * (p3 + 1) < 2 * M2 * p3)
    (hab : 2 * (M2 * p3 ^ a3) < SM2 * sigmaPE p3 a3) :
    p3 = SM2 / (2 * M2 - SM2) + 1 := by
  set D := 2 * M2 - SM2
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hlo : SM2 / D + 1 ≤ p3 := p_ge_of_deficient hDef2 hDef_prev
  have hmul_ab : 2 * M2 * (p3 - 1) < SM2 * p3 := by
    have hsig_lt : sigmaPE p3 a3 * (p3 - 1) < p3 * p3 ^ a3 := by
      simpa [pow_succ'] using sigmaPE_mul_pred_lt hp3_gt1 a3
    have hSM2_pos : 0 < SM2 := by
      by_contra h0; simp [show SM2 = 0 by omega] at hab
    have h1 : 2 * M2 * (p3 - 1) * p3 ^ a3 < SM2 * p3 * p3 ^ a3 := by
      calc 2 * M2 * (p3 - 1) * p3 ^ a3
          = 2 * (M2 * p3 ^ a3) * (p3 - 1) := by ring
        _ < SM2 * sigmaPE p3 a3 * (p3 - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = SM2 * (sigmaPE p3 a3 * (p3 - 1)) := by ring
        _ < SM2 * (p3 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_left hsig_lt hSM2_pos
        _ = SM2 * p3 * p3 ^ a3 := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hDp_lt : D * p3 < 2 * M2 := by
    have h1 : D * p3 + SM2 * p3 = 2 * M2 * p3 := by
      dsimp only [D]; rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : 2 * M2 * (p3 - 1) + 2 * M2 = 2 * M2 * p3 := by
      have : 2 * M2 * (p3 - 1) + 2 * M2 = 2 * M2 * ((p3 - 1) + 1) := by ring
      rw [this, Nat.sub_add_cancel (by omega)]
    omega
  have hdiv_ub : SM2 < D * (SM2 / D + 1) := by
    have h1 := Nat.div_add_mod SM2 D
    have h2 := Nat.mod_lt SM2 hD_pos
    have h3 : D * (SM2 / D + 1) = D * (SM2 / D) + D := by ring
    omega
  have h2M_lt : 2 * M2 < D * (SM2 / D + 2) := by
    have h1 : D * (SM2 / D + 2) = D * (SM2 / D + 1) + D := by ring
    have h2 : 2 * M2 = SM2 + D := by dsimp only [D]; omega
    omega
  have hhi : p3 < SM2 / D + 2 := by
    by_contra hge
    have : D * (SM2 / D + 2) ≤ D * p3 := Nat.mul_le_mul_left D (by omega)
    omega
  omega

private lemma checkA3Hi_sound {M2 SM2 p3 a3 : ℕ}
    (hp3 : 1 ≤ p3) (hsz : M2 * p3 ^ a3 < LIMIT)
    (hΔ : 2 * (M2 * p3 ^ a3) + 30 = SM2 * sigmaPE p3 a3) :
    ∀ fuel k, k ≤ a3 → checkA3Hi M2 SM2 p3 fuel k = true → False := by
  intro fuel
  induction fuel with
  | zero => intro k _ hchk; simp [checkA3Hi] at hchk
  | succ m ih =>
    intro k hka hchk
    unfold checkA3Hi at hchk
    dsimp only at hchk
    by_cases hlim : LIMIT ≤ M2 * p3 ^ k
    · have hle : M2 * p3 ^ k ≤ M2 * p3 ^ a3 :=
        Nat.mul_le_mul_left M2 (Nat.pow_le_pow_right hp3 hka)
      exact not_lt_of_ge (le_trans hlim hle) hsz
    · rw [if_neg hlim] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases heq : k = a3
      · subst heq; have hne := hchk.1; simp [hΔ] at hne
      · exact ih (k + 1) (by omega) hchk.2

private lemma checkP3_sound {M2 SM2 p2 p3 a3 : ℕ}
    (hDef2 : SM2 < 2 * M2) (ha3 : 1 ≤ a3) (hp3_gt1 : 1 < p3)
    (hp23 : p2 + 2 ≤ p3) (hndQ : notDiv67 p3 = true)
    (hbad3 : a3 = 1 → badS (p3 + 1) = false) (hndp3 : ¬ p3 ∣ SM2)
    (hDef_prev : 2 ≤ a3 → SM2 * (p3 + 1) < 2 * M2 * p3)
    (hsz : M2 * p3 ^ a3 < LIMIT)
    (hΔ : 2 * (M2 * p3 ^ a3) + 30 = SM2 * sigmaPE p3 a3)
    (hchk : checkP3 M2 SM2 p2 = true) : False := by
  unfold checkP3 at hchk
  rw [if_neg (by omega : ¬ 2 * M2 ≤ SM2)] at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hok1, hok2⟩
  set D2 := 2 * M2 - SM2
  have hD2_pos : 0 < D2 := by dsimp only [D2]; omega
  by_cases ha3_one : a3 = 1
  · subst ha3_one
    have hsp : sigmaPE p3 1 = p3 + 1 := sigmaPE_one p3
    rw [pow_one] at hsz hΔ
    rw [hsp] at hΔ
    have hDp : D2 * p3 + 30 = SM2 := by
      have h1 : D2 * p3 + SM2 * p3 = 2 * M2 * p3 := by
        dsimp only [D2]; rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : SM2 * (p3 + 1) = SM2 * p3 + SM2 := by ring
      have h3 : 2 * (M2 * p3) = 2 * M2 * p3 := by ring
      omega
    have h30_lt : 30 < SM2 := by
      have : 0 < D2 * p3 := Nat.mul_pos hD2_pos (by omega)
      omega
    have hsub : SM2 - 30 = D2 * p3 := by omega
    have hmod : (SM2 - 30) % D2 = 0 := by rw [hsub, Nat.mul_mod_right]
    have hdiv : (SM2 - 30) / D2 = p3 := by rw [hsub, Nat.mul_div_cancel_left p3 hD2_pos]
    have hcond : decide (30 < SM2) = true ∧ ((SM2 - 30) % D2 == 0) = true := by
      simp [h30_lt, hmod]
    rw [if_pos hcond] at hok1
    rw [hdiv] at hok1
    have hmodp3 : SM2 % p3 ≠ 0 := fun h => hndp3 (Nat.dvd_of_mod_eq_zero h)
    have htrue : (decide (p2 + 2 ≤ p3) && decide (M2 * p3 < LIMIT) && notDiv67 p3 &&
        !(badS (p3 + 1)) && (SM2 % p3 != 0)) = true := by
      simp [hp23, hsz, hndQ, hbad3 rfl, hmodp3]
    rw [htrue] at hok1
    simp at hok1
  · have ha3_ge2 : 2 ≤ a3 := by omega
    have hab : 2 * (M2 * p3 ^ a3) < SM2 * sigmaPE p3 a3 := by omega
    have hp3_eq : p3 = SM2 / D2 + 1 := p3_eq_div_add_one hDef2 hp3_gt1 (hDef_prev ha3_ge2) hab
    have hsq_lt : M2 * p3 * p3 < LIMIT := by
      have hle : p3 * p3 ≤ p3 ^ a3 := by
        calc p3 * p3 = p3 ^ 2 := by ring
          _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_ge2
      exact lt_of_le_of_lt (by rw [mul_assoc]; exact Nat.mul_le_mul_left M2 hle) hsz
    have hcond : decide (p2 + 2 ≤ SM2 / D2 + 1) = true ∧
        decide (M2 * (SM2 / D2 + 1) * (SM2 / D2 + 1) < LIMIT) = true := by
      rw [← hp3_eq]; simp [hp23, hsq_lt]
    rw [if_pos hcond] at hok2
    rw [← hp3_eq] at hok2
    exact checkA3Hi_sound (by omega) hsz hΔ 10 2 ha3_ge2 hok2

private lemma checkA2Loop_sound {M1 SM1 p2 a2 p3 a3 : ℕ}
    (hp2_pos : 1 ≤ p2) (hp3_gt1 : 1 < p3) (hp23 : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hDef2 : SM1 * sigmaPE p2 a2 < 2 * (M1 * p2 ^ a2))
    (hbad2 : badS (sigmaPE p2 a2) = false) (hndp2 : ¬ p2 ∣ SM1)
    (hndQ_3 : notDiv67 p3 = true) (hbad3 : a3 = 1 → badS (p3 + 1) = false)
    (hndp3 : ¬ p3 ∣ SM1 * sigmaPE p2 a2)
    (hDef_prev : 2 ≤ a3 → SM1 * sigmaPE p2 a2 * (p3 + 1) < 2 * (M1 * p2 ^ a2) * p3)
    (hsz : M1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hΔ : 2 * (M1 * p2 ^ a2 * p3 ^ a3) + 30 = SM1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    ∀ fuel k, k ≤ a2 → checkA2Loop M1 SM1 p2 fuel k = true → False := by
  intro fuel
  induction fuel with
  | zero => intro k _ hchk; simp [checkA2Loop] at hchk
  | succ m ih =>
    intro k hka hchk
    unfold checkA2Loop at hchk
    dsimp only at hchk
    by_cases hlim : LIMIT ≤ M1 * p2 ^ k * (p2 + 2)
    · have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (base_le_pow (by omega) ha3)
      have hle : M1 * p2 ^ k * (p2 + 2) ≤ M1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M1 (Nat.pow_le_pow_right hp2_pos hka)) hp3_ge
      exact not_lt_of_ge (le_trans hlim hle) hsz
    · rw [if_neg hlim] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases heq : k = a2
      · subst heq
        have hmodp2 : SM1 % p2 ≠ 0 := fun h => hndp2 (Nat.dvd_of_mod_eq_zero h)
        have hfalse : (badS (sigmaPE p2 k) || (SM1 % p2 == 0)) = false := by
          simp [hbad2, hmodp2]
        have h1 := hchk.1
        rw [hfalse, if_neg (by decide)] at h1
        exact checkP3_sound hDef2 ha3 hp3_gt1 hp23 hndQ_3 hbad3 hndp3 hDef_prev hsz hΔ h1
      · exact ih (k + 1) (by omega) hchk.2

private lemma ratio_mono_step {a b : ℕ} (hab : a ≤ b) : a * (b + 1) ≤ b * (a + 1) := by
  nlinarith

private lemma pred_mono_step {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : (a - 1) * b ≤ (b - 1) * a := by
  have h1 : (a - 1) * b + b = a * b := by rw [← add_one_mul, Nat.sub_add_cancel ha]
  have h2 : (b - 1) * a + a = b * a := by rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
  have h3 : a * b = b * a := mul_comm a b
  omega

private lemma stopP2_true_imp_ge {M1 SM1 r p : ℕ} (hr : 1 < r) (hrp : r ≤ p)
    (h : stopP2 M1 SM1 r = true) : stopP2 M1 SM1 p = true := by
  simp only [stopP2, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h1 | h2
  · left
    have ha := pred_mono_step (by omega) hrp
    have hb := ratio_mono_step (a := r + 1) (b := p + 1) (by omega)
    have hprod : ((r - 1) * (r + 1)) * (p * (p + 2)) ≤ ((p - 1) * (p + 1)) * (r * (r + 2)) := by
      have := Nat.mul_le_mul ha hb; linarith
    have hmul : SM1 * p * (p + 2) * ((r - 1) * (r + 1)) ≤
        2 * M1 * (p - 1) * (p + 1) * ((r - 1) * (r + 1)) := by
      calc SM1 * p * (p + 2) * ((r - 1) * (r + 1))
          = SM1 * (((r - 1) * (r + 1)) * (p * (p + 2))) := by ring
        _ ≤ SM1 * (((p - 1) * (p + 1)) * (r * (r + 2))) := Nat.mul_le_mul_left SM1 hprod
        _ = (SM1 * r * (r + 2)) * ((p - 1) * (p + 1)) := by ring
        _ ≤ (2 * M1 * (r - 1) * (r + 1)) * ((p - 1) * (p + 1)) := Nat.mul_le_mul_right _ h1
        _ = 2 * M1 * (p - 1) * (p + 1) * ((r - 1) * (r + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (by omega) (by omega))
  · right
    exact le_trans h2 (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hrp) (by omega))

private lemma stopP2_false_of_ab {M1 SM1 p2 a2 p3 a3 : ℕ}
    (hp2 : 1 < p2) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (hp23 : p2 + 2 ≤ p3)
    (hsz : M1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hab : 2 * (M1 * p2 ^ a2 * p3 ^ a3) < SM1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    stopP2 M1 SM1 p2 = false := by
  have hsz1 : M1 * p2 * (p2 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M1 (base_le_pow (by omega) ha2))
      (le_trans hp23 (base_le_pow (by omega) ha3))) hsz
  have hr1 : sigmaPE p2 a2 * (p2 - 1) < p2 * p2 ^ a2 := by
    simpa [pow_succ'] using sigmaPE_mul_pred_lt hp2 a2
  have hr2 : sigmaPE p3 a3 * (p2 + 1) < (p2 + 2) * p3 ^ a3 := by
    simpa using sigmaPE_ratio_lt_of_ge (by omega : 1 < p2 + 2) hp23 a3
  have hSM1_pos : 0 < SM1 := by
    by_contra h0; simp [show SM1 = 0 by omega] at hab
  have hab1 : 2 * M1 * (p2 - 1) * (p2 + 1) < SM1 * p2 * (p2 + 2) := by
    have hmul : 2 * M1 * (p2 - 1) * (p2 + 1) * (p2 ^ a2 * p3 ^ a3) <
        SM1 * p2 * (p2 + 2) * (p2 ^ a2 * p3 ^ a3) := by
      calc 2 * M1 * (p2 - 1) * (p2 + 1) * (p2 ^ a2 * p3 ^ a3)
          = 2 * (M1 * p2 ^ a2 * p3 ^ a3) * ((p2 - 1) * (p2 + 1)) := by ring
        _ < SM1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((p2 - 1) * (p2 + 1)) :=
            Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega) (by omega))
        _ = SM1 * ((sigmaPE p2 a2 * (p2 - 1)) * (sigmaPE p3 a3 * (p2 + 1))) := by ring
        _ < SM1 * ((p2 * p2 ^ a2) * ((p2 + 2) * p3 ^ a3)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hr1 hr2) hSM1_pos
        _ = SM1 * p2 * (p2 + 2) * (p2 ^ a2 * p3 ^ a3) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  simp only [stopP2, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨by omega, by omega⟩

private lemma checkP2Block_sound {M1 SM1 k lo p2 : ℕ}
    (hlo : 1 < lo) (hge : lo ≤ p2) (hlt : p2 < lo + 2 * k) (hmod : p2 % 2 = lo % 2)
    (hchk : checkP2Block M1 SM1 k lo = true)
    (hns : stopP2 M1 SM1 p2 = false) (hndQ : notDiv67 p2 = true) :
    checkA2Loop M1 SM1 p2 10 1 = true := by
  induction k generalizing lo with
  | zero => omega
  | succ m ih =>
    unfold checkP2Block at hchk
    by_cases hs : stopP2 M1 SM1 lo = true
    · exact absurd (stopP2_true_imp_ge hlo hge hs) (by rw [hns]; decide)
    · rw [if_neg hs] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases heq : p2 = lo
      · subst heq; rw [if_pos hndQ] at hchk; exact hchk.1
      · exact ih (by omega) (by omega) (by omega) (by omega) hchk.2

private lemma checkP2Blocks_sound {M1 SM1 b lo p2 : ℕ}
    (hlo : 1 < lo) (hge : lo ≤ p2) (hmod : p2 % 2 = lo % 2)
    (hchk : checkP2Blocks M1 SM1 b lo = true)
    (hns : stopP2 M1 SM1 p2 = false) (hndQ : notDiv67 p2 = true) :
    checkA2Loop M1 SM1 p2 10 1 = true := by
  induction b generalizing lo with
  | zero =>
    unfold checkP2Blocks at hchk
    exact absurd (stopP2_true_imp_ge hlo hge hchk) (by rw [hns]; decide)
  | succ m ih =>
    unfold checkP2Blocks at hchk
    by_cases hs : stopP2 M1 SM1 lo = true
    · exact absurd (stopP2_true_imp_ge hlo hge hs) (by rw [hns]; decide)
    · rw [if_neg hs] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hlt : p2 < lo + 128
      · exact checkP2Block_sound hlo hge hlt hmod hchk.1 hns hndQ
      · exact ih (by omega) (by omega) (by omega) hchk.2

private lemma checkP2Range_sound {M1 SM1 p1 p2 a2 p3 a3 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hodd2 : Odd p2) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (hp23 : p2 + 2 ≤ p3)
    (hDef1 : SM1 < 2 * M1) (hDef1_p2 : SM1 * (p2 + 1) < 2 * M1 * p2)
    (hDef2 : SM1 * sigmaPE p2 a2 < 2 * (M1 * p2 ^ a2))
    (hndQ_2 : notDiv67 p2 = true) (hbad2 : badS (sigmaPE p2 a2) = false) (hndp2 : ¬ p2 ∣ SM1)
    (hndQ_3 : notDiv67 p3 = true) (hbad3 : a3 = 1 → badS (p3 + 1) = false) (hndp3 : ¬ p3 ∣ SM1 * sigmaPE p2 a2)
    (hDef_prev : 2 ≤ a3 → SM1 * sigmaPE p2 a2 * (p3 + 1) < 2 * (M1 * p2 ^ a2) * p3)
    (hsz : M1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hΔ : 2 * (M1 * p2 ^ a2 * p3 ^ a3) + 30 = SM1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hchk : checkP2Range M1 SM1 p1 = true) : False := by
  unfold checkP2Range at hchk
  rw [if_neg (by omega : ¬ 2 * M1 ≤ SM1)] at hchk
  dsimp only at hchk
  set d0 := SM1 / (2 * M1 - SM1) + 1
  set lo0 := if d0 < p1 + 2 then p1 + 2 else d0
  set lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
  have hd0_le : d0 ≤ p2 := p_ge_of_deficient hDef1 hDef1_p2
  have hlo0_le : lo0 ≤ p2 := by dsimp only [lo0]; split_ifs <;> omega
  have hp2_mod : p2 % 2 = 1 := Nat.odd_iff.mp hodd2
  have hlo_gt1 : 1 < lo := by dsimp only [lo, lo0]; split_ifs <;> omega
  have hlo_le : lo ≤ p2 := by
    dsimp only [lo]
    by_cases h0 : (lo0 % 2 == 0) = true
    · rw [if_pos h0]; simp only [beq_iff_eq] at h0; omega
    · rw [if_neg h0]; exact hlo0_le
  have hlo_mod : p2 % 2 = lo % 2 := by
    dsimp only [lo]
    by_cases h0 : (lo0 % 2 == 0) = true
    · rw [if_pos h0]; simp only [beq_iff_eq] at h0; omega
    · rw [if_neg h0]; simp only [beq_iff_eq] at h0; omega
  have hns : stopP2 M1 SM1 p2 = false :=
    stopP2_false_of_ab (by omega) ha2 ha3 hp23 hsz (by omega)
  have ha2_chk := checkP2Blocks_sound hlo_gt1 hlo_le hlo_mod hchk hns hndQ_2
  exact checkA2Loop_sound (by omega) (by omega) hp23 ha3 hDef2 hbad2 hndp2 hndQ_3 hbad3 hndp3
    hDef_prev hsz hΔ 10 1 ha2 ha2_chk

private lemma checkA1Loop_sound {M SM p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1_pos : 1 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hodd2 : Odd p2)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (hp23 : p2 + 2 ≤ p3)
    (hDef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hDef1_p2 : SM * sigmaPE p1 a1 * (p2 + 1) < 2 * (M * p1 ^ a1) * p2)
    (hDef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hbad1 : badS (sigmaPE p1 a1) = false) (hndp1 : ¬ p1 ∣ SM)
    (hndQ_2 : notDiv67 p2 = true) (hbad2 : badS (sigmaPE p2 a2) = false) (hndp2 : ¬ p2 ∣ SM * sigmaPE p1 a1)
    (hndQ_3 : notDiv67 p3 = true) (hbad3 : a3 = 1 → badS (p3 + 1) = false)
    (hndp3 : ¬ p3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hDef_prev : 2 ≤ a3 → SM * sigmaPE p1 a1 * sigmaPE p2 a2 * (p3 + 1) < 2 * (M * p1 ^ a1 * p2 ^ a2) * p3)
    (hsz : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hΔ : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 30 = SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    ∀ fuel k, k ≤ a1 → checkA1Loop M SM p1 fuel k = true → False := by
  intro fuel
  induction fuel with
  | zero => intro k _ hchk; simp [checkA1Loop] at hchk
  | succ m ih =>
    intro k hka hchk
    unfold checkA1Loop at hchk
    dsimp only at hchk
    by_cases hlim : LIMIT ≤ M * p1 ^ k * (p1 + 2) * (p1 + 4)
    · have hp2_ge : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (base_le_pow (by omega) ha2)
      have hp3_ge : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega) (base_le_pow (by omega) ha3)
      have hle : M * p1 ^ k * (p1 + 2) * (p1 + 4) ≤ M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hp1_pos hka)) hp2_ge) hp3_ge
      exact not_lt_of_ge (le_trans hlim hle) hsz
    · rw [if_neg hlim] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases heq : k = a1
      · subst heq
        have hmodp1 : SM % p1 ≠ 0 := fun h => hndp1 (Nat.dvd_of_mod_eq_zero h)
        have hfalse : (badS (sigmaPE p1 k) || (SM % p1 == 0)) = false := by
          simp [hbad1, hmodp1]
        have h1 := hchk.1
        rw [hfalse, if_neg (by decide)] at h1
        exact checkP2Range_sound hp12 hodd2 ha2 ha3 hp23 hDef1 hDef1_p2 hDef2
          hndQ_2 hbad2 hndp2 hndQ_3 hbad3 hndp3 hDef_prev hsz hΔ h1
      · exact ih (k + 1) (by omega) hchk.2

private lemma stopP1_true_imp_ge {M SM r p : ℕ} (hr : 1 < r) (hrp : r ≤ p)
    (h : stopP1 M SM r = true) : stopP1 M SM p = true := by
  simp only [stopP1, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h1 | h2
  · left
    have ha := pred_mono_step (by omega) hrp
    have hb := ratio_mono_step (a := r + 1) (b := p + 1) (by omega)
    have hc := ratio_mono_step (a := r + 3) (b := p + 3) (by omega)
    have hprod : ((r - 1) * (r + 1) * (r + 3)) * (p * (p + 2) * (p + 4)) ≤
        ((p - 1) * (p + 1) * (p + 3)) * (r * (r + 2) * (r + 4)) := by
      have hab := Nat.mul_le_mul ha hb
      have habc := Nat.mul_le_mul hab hc
      linarith
    have hmul : SM * p * (p + 2) * (p + 4) * ((r - 1) * (r + 1) * (r + 3)) ≤
        2 * M * (p - 1) * (p + 1) * (p + 3) * ((r - 1) * (r + 1) * (r + 3)) := by
      calc SM * p * (p + 2) * (p + 4) * ((r - 1) * (r + 1) * (r + 3))
          = SM * (((r - 1) * (r + 1) * (r + 3)) * (p * (p + 2) * (p + 4))) := by ring
        _ ≤ SM * (((p - 1) * (p + 1) * (p + 3)) * (r * (r + 2) * (r + 4))) :=
            Nat.mul_le_mul_left SM hprod
        _ = (SM * r * (r + 2) * (r + 4)) * ((p - 1) * (p + 1) * (p + 3)) := by ring
        _ ≤ (2 * M * (r - 1) * (r + 1) * (r + 3)) * ((p - 1) * (p + 1) * (p + 3)) :=
            Nat.mul_le_mul_right _ h1
        _ = 2 * M * (p - 1) * (p + 1) * (p + 3) * ((r - 1) * (r + 1) * (r + 3)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  · right
    exact le_trans h2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hrp) (by omega)) (by omega))

private lemma stopP1_false_of_ab {M SM p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 1 < p1) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hsz : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hab : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    stopP1 M SM p1 = false := by
  have hp13 : p1 + 4 ≤ p3 := by omega
  have hsz1 : M * p1 * (p1 + 2) * (p1 + 4) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M (base_le_pow (by omega) ha1))
      (le_trans hp12 (base_le_pow (by omega) ha2))) (le_trans hp13 (base_le_pow (by omega) ha3))) hsz
  have hr1 : sigmaPE p1 a1 * (p1 - 1) < p1 * p1 ^ a1 := by
    simpa [pow_succ'] using sigmaPE_mul_pred_lt hp1 a1
  have hr2 : sigmaPE p2 a2 * (p1 + 1) < (p1 + 2) * p2 ^ a2 := by
    simpa using sigmaPE_ratio_lt_of_ge (by omega : 1 < p1 + 2) hp12 a2
  have hr3 : sigmaPE p3 a3 * (p1 + 3) < (p1 + 4) * p3 ^ a3 := by
    simpa using sigmaPE_ratio_lt_of_ge (by omega : 1 < p1 + 4) hp13 a3
  have hSM_pos : 0 < SM := by
    by_contra h0; simp [show SM = 0 by omega] at hab
  have hab1 : 2 * M * (p1 - 1) * (p1 + 1) * (p1 + 3) < SM * p1 * (p1 + 2) * (p1 + 4) := by
    have hmul : 2 * M * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
        SM * p1 * (p1 + 2) * (p1 + 4) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      calc 2 * M * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
          = 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * ((p1 - 1) * (p1 + 1) * (p1 + 3)) := by ring
        _ < SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * ((p1 - 1) * (p1 + 1) * (p1 + 3)) :=
            Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        _ = SM * (((sigmaPE p1 a1 * (p1 - 1)) * (sigmaPE p2 a2 * (p1 + 1))) * (sigmaPE p3 a3 * (p1 + 3))) := by ring
        _ < SM * (((p1 * p1 ^ a1) * ((p1 + 2) * p2 ^ a2)) * ((p1 + 4) * p3 ^ a3)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hr1 hr2) hr3) hSM_pos
        _ = SM * p1 * (p1 + 2) * (p1 + 4) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  simp only [stopP1, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨by omega, by omega⟩

private lemma checkP1Block_sound {M SM k lo p1 : ℕ}
    (hlo : 1 < lo) (hge : lo ≤ p1) (hlt : p1 < lo + 2 * k) (hmod : p1 % 2 = lo % 2)
    (hchk : checkP1Block M SM k lo = true)
    (hns : stopP1 M SM p1 = false) (hndQ : notDiv67 p1 = true) :
    checkA1Loop M SM p1 10 1 = true := by
  induction k generalizing lo with
  | zero => omega
  | succ m ih =>
    unfold checkP1Block at hchk
    by_cases hs : stopP1 M SM lo = true
    · exact absurd (stopP1_true_imp_ge hlo hge hs) (by rw [hns]; decide)
    · rw [if_neg hs] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases heq : p1 = lo
      · subst heq; rw [if_pos hndQ] at hchk; exact hchk.1
      · exact ih (by omega) (by omega) (by omega) (by omega) hchk.2

private lemma checkP1Blocks_sound {M SM b lo p1 : ℕ}
    (hlo : 1 < lo) (hge : lo ≤ p1) (hmod : p1 % 2 = lo % 2)
    (hchk : checkP1Blocks M SM b lo = true)
    (hns : stopP1 M SM p1 = false) (hndQ : notDiv67 p1 = true) :
    checkA1Loop M SM p1 10 1 = true := by
  induction b generalizing lo with
  | zero =>
    unfold checkP1Blocks at hchk
    exact absurd (stopP1_true_imp_ge hlo hge hchk) (by rw [hns]; decide)
  | succ m ih =>
    unfold checkP1Blocks at hchk
    by_cases hs : stopP1 M SM lo = true
    · exact absurd (stopP1_true_imp_ge hlo hge hs) (by rw [hns]; decide)
    · rw [if_neg hs] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hlt : p1 < lo + 128
      · exact checkP1Block_sound hlo hge hlt hmod hchk.1 hns hndQ
      · exact ih (by omega) (by omega) (by omega) hchk.2


private lemma checkPrefix_sound {M SM p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1_lo : 71 ≤ p1) (hodd1 : Odd p1) (hodd2 : Odd p2)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hDef0 : SM < 2 * M) (hDef0_p1 : SM * (p1 + 1) < 2 * M * p1)
    (hDef1 : SM * sigmaPE p1 a1 < 2 * (M * p1 ^ a1))
    (hDef1_p2 : SM * sigmaPE p1 a1 * (p2 + 1) < 2 * (M * p1 ^ a1) * p2)
    (hDef2 : SM * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hndQ_1 : notDiv67 p1 = true) (hbad1 : badS (sigmaPE p1 a1) = false) (hndp1 : ¬ p1 ∣ SM)
    (hndQ_2 : notDiv67 p2 = true) (hbad2 : badS (sigmaPE p2 a2) = false) (hndp2 : ¬ p2 ∣ SM * sigmaPE p1 a1)
    (hndQ_3 : notDiv67 p3 = true) (hbad3 : a3 = 1 → badS (p3 + 1) = false)
    (hndp3 : ¬ p3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2)
    (hDef_prev : 2 ≤ a3 → SM * sigmaPE p1 a1 * sigmaPE p2 a2 * (p3 + 1) < 2 * (M * p1 ^ a1 * p2 ^ a2) * p3)
    (hsz : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hΔ : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 30 = SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hchk : checkPrefix M SM = true) : False := by
  unfold checkPrefix at hchk
  rw [if_neg (by omega : ¬ 2 * M ≤ SM)] at hchk
  dsimp only at hchk
  set d0 := SM / (2 * M - SM) + 1
  set lo0 := if d0 < 71 then 71 else d0
  set lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
  have hd0_le : d0 ≤ p1 := p_ge_of_deficient hDef0 hDef0_p1
  have hlo0_le : lo0 ≤ p1 := by dsimp only [lo0]; split_ifs <;> omega
  have hp1_mod : p1 % 2 = 1 := Nat.odd_iff.mp hodd1
  have hlo_gt1 : 1 < lo := by dsimp only [lo, lo0]; split_ifs <;> omega
  have hlo_le : lo ≤ p1 := by
    dsimp only [lo]
    by_cases h0 : (lo0 % 2 == 0) = true
    · rw [if_pos h0]; simp only [beq_iff_eq] at h0; omega
    · rw [if_neg h0]; exact hlo0_le
  have hlo_mod : p1 % 2 = lo % 2 := by
    dsimp only [lo]
    by_cases h0 : (lo0 % 2 == 0) = true
    · rw [if_pos h0]; simp only [beq_iff_eq] at h0; omega
    · rw [if_neg h0]; simp only [beq_iff_eq] at h0; omega
  have hns : stopP1 M SM p1 = false :=
    stopP1_false_of_ab (by omega) ha1 ha2 ha3 hp12 hp23 hsz (by omega)
  have ha1_chk := checkP1Blocks_sound hlo_gt1 hlo_le hlo_mod hchk hns hndQ_1
  exact checkA1Loop_sound (by omega) hp12 hodd2 ha2 ha3 hp23 hDef1 hDef1_p2 hDef2
    hbad1 hndp1 hndQ_2 hbad2 hndp2 hndQ_3 hbad3 hndp3 hDef_prev hsz hΔ 10 1 ha1 ha1_chk

private lemma checkExpE_sound {Md SMd e : ℕ}
    (hbade : badS (sigmaPE 67 e) = false)
    (hsz : Md * 67 ^ e * (71 * 73 * 79) < LIMIT)
    (hfail : checkPrefix (Md * 67 ^ e) (SMd * sigmaPE 67 e) = true → False) :
    ∀ fuel k, k ≤ e → checkExpE Md SMd fuel k = true → False := by
  intro fuel; induction fuel with
  | zero => intro k _ h; simp [checkExpE] at h
  | succ m ih =>
    intro k hke hchk
    unfold checkExpE at hchk; dsimp only at hchk
    by_cases hlim : LIMIT ≤ Md * 67 ^ k * (71 * 73 * 79)
    · have hle : Md * 67 ^ k * (71 * 73 * 79) ≤ Md * 67 ^ e * (71 * 73 * 79) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Md (Nat.pow_le_pow_right (by norm_num) hke))
      exact not_lt_of_ge (le_trans hlim hle) hsz
    · rw [if_neg hlim] at hchk; simp only [Bool.and_eq_true] at hchk
      by_cases heq : k = e
      · subst heq; have h1 := hchk.1; rw [hbade, if_neg (by decide)] at h1; exact hfail h1
      · exact ih (k + 1) (by omega) hchk.2

private lemma checkExpD_sound {Mc SMc d : ℕ}
    (hbadd : badS (sigmaPE 47 d) = false)
    (hsz : Mc * 47 ^ d * (67 * 71 * 73 * 79) < LIMIT)
    (hfail : checkExpE (Mc * 47 ^ d) (SMc * sigmaPE 47 d) 10 1 = true → False) :
    ∀ fuel k, k ≤ d → checkExpD Mc SMc fuel k = true → False := by
  intro fuel; induction fuel with
  | zero => intro k _ h; simp [checkExpD] at h
  | succ m ih =>
    intro k hkd hchk
    unfold checkExpD at hchk; dsimp only at hchk
    by_cases hlim : LIMIT ≤ Mc * 47 ^ k * (67 * 71 * 73 * 79)
    · have hle : Mc * 47 ^ k * (67 * 71 * 73 * 79) ≤ Mc * 47 ^ d * (67 * 71 * 73 * 79) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Mc (Nat.pow_le_pow_right (by norm_num) hkd))
      exact not_lt_of_ge (le_trans hlim hle) hsz
    · rw [if_neg hlim] at hchk; simp only [Bool.and_eq_true] at hchk
      by_cases heq : k = d
      · subst heq; have h1 := hchk.1; rw [hbadd, if_neg (by decide)] at h1; exact hfail h1
      · exact ih (k + 1) (by omega) hchk.2

private lemma checkExpC_sound {Mb SMb c : ℕ}
    (hbadc : badS (sigmaPE 41 c) = false)
    (hsz : Mb * 41 ^ c * (47 * 67 * 71 * 73 * 79) < LIMIT)
    (hfail : checkExpD (Mb * 41 ^ c) (SMb * sigmaPE 41 c) 10 1 = true → False) :
    ∀ fuel k, k ≤ c → checkExpC Mb SMb fuel k = true → False := by
  intro fuel; induction fuel with
  | zero => intro k _ h; simp [checkExpC] at h
  | succ m ih =>
    intro k hkc hchk
    unfold checkExpC at hchk; dsimp only at hchk
    by_cases hlim : LIMIT ≤ Mb * 41 ^ k * (47 * 67 * 71 * 73 * 79)
    · have hle : Mb * 41 ^ k * (47 * 67 * 71 * 73 * 79) ≤ Mb * 41 ^ c * (47 * 67 * 71 * 73 * 79) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Mb (Nat.pow_le_pow_right (by norm_num) hkc))
      exact not_lt_of_ge (le_trans hlim hle) hsz
    · rw [if_neg hlim] at hchk; simp only [Bool.and_eq_true] at hchk
      by_cases heq : k = c
      · subst heq; have h1 := hchk.1; rw [hbadc, if_neg (by decide)] at h1; exact hfail h1
      · exact ih (k + 1) (by omega) hchk.2

private lemma checkExpB_sound {Ma SMa b : ℕ}
    (hbadb : badS (sigmaPE 19 b) = false)
    (hsz : Ma * 19 ^ b * (41 * 47 * 67 * 71 * 73 * 79) < LIMIT)
    (hfail : checkExpC (Ma * 19 ^ b) (SMa * sigmaPE 19 b) 10 1 = true → False) :
    ∀ fuel k, k ≤ b → checkExpB Ma SMa fuel k = true → False := by
  intro fuel; induction fuel with
  | zero => intro k _ h; simp [checkExpB] at h
  | succ m ih =>
    intro k hkb hchk
    unfold checkExpB at hchk; dsimp only at hchk
    by_cases hlim : LIMIT ≤ Ma * 19 ^ k * (41 * 47 * 67 * 71 * 73 * 79)
    · have hle : Ma * 19 ^ k * (41 * 47 * 67 * 71 * 73 * 79) ≤
          Ma * 19 ^ b * (41 * 47 * 67 * 71 * 73 * 79) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Ma (Nat.pow_le_pow_right (by norm_num) hkb))
      exact not_lt_of_ge (le_trans hlim hle) hsz
    · rw [if_neg hlim] at hchk; simp only [Bool.and_eq_true] at hchk
      by_cases heq : k = b
      · subst heq; have h1 := hchk.1; rw [hbadb, if_neg (by decide)] at h1; exact hfail h1
      · exact ih (k + 1) (by omega) hchk.2

private lemma checkExpA_sound {a : ℕ}
    (hbada : badS (sigmaPE 13 a) = false)
    (hsz : 15 * 13 ^ a * (19 * 41 * 47 * 67 * 71 * 73 * 79) < LIMIT)
    (hfail : checkExpB (15 * 13 ^ a) (24 * sigmaPE 13 a) 10 1 = true → False) :
    ∀ fuel k, k ≤ a → checkExpA fuel k = true → False := by
  intro fuel; induction fuel with
  | zero => intro k _ h; simp [checkExpA] at h
  | succ m ih =>
    intro k hka hchk
    unfold checkExpA at hchk; dsimp only at hchk
    by_cases hlim : LIMIT ≤ 15 * 13 ^ k * (19 * 41 * 47 * 67 * 71 * 73 * 79)
    · have hle : 15 * 13 ^ k * (19 * 41 * 47 * 67 * 71 * 73 * 79) ≤
          15 * 13 ^ a * (19 * 41 * 47 * 67 * 71 * 73 * 79) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_right (by norm_num) hka))
      exact not_lt_of_ge (le_trans hlim hle) hsz
    · rw [if_neg hlim] at hchk; simp only [Bool.and_eq_true] at hchk
      by_cases heq : k = a
      · subst heq; have h1 := hchk.1; rw [hbada, if_neg (by decide)] at h1; exact hfail h1
      · exact ih (k + 1) (by omega) hchk.2

/- ### Part 5: 3 balanced `decide +kernel` shards (`3,258` total `cand_p2` steps) -/

private lemma cert_a1 :
    checkExpB (15 * 13 ^ 1) (24 * sigmaPE 13 1) 10 1 = true := by decide +kernel
private lemma cert_a2 :
    checkExpB (15 * 13 ^ 2) (24 * sigmaPE 13 2) 10 1 = true := by decide +kernel
private lemma cert_a3p :
    checkExpA 10 3 = true := by decide +kernel

/- ### Part 6: `branch_sigma` and `branch_contra` -/

private lemma branch_sigma
    {a b c d e a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_lo : 71 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) :
    (0 < n) ∧
    (∑ x ∈ n.divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) ∧
    (24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e <
      2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e)) ∧
    (24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e * sigmaPE p1 a1 <
      2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1)) ∧
    (24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
        sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1 * p2 ^ a2)) ∧
    (2 ≤ a3 →
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
        sigmaPE p1 a1 * sigmaPE p2 a2 * (p3 + 1) <
      2 * (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1 * p2 ^ a2) * p3) := by
  have h3p : Nat.Prime 3 := by norm_num
  have h5p : Nat.Prime 5 := by norm_num
  have h13p : Nat.Prime 13 := by norm_num
  have h19p : Nat.Prime 19 := by norm_num
  have h41p : Nat.Prime 41 := by norm_num
  have h47p : Nat.Prime 47 := by norm_num
  have h67p : Nat.Prime 67 := by norm_num
  have hcop13 : Nat.Coprime 15 (13 ^ a) := (coprime_of_prime_gt h13p (by decide)).pow_right a
  have hcop19 : Nat.Coprime (15 * 13 ^ a) (19 ^ b) :=
    (coprime_of_prime_gt h19p (fun h => by
      rcases h19p.dvd_mul.mp h with h1 | h2
      · exact absurd h1 (by decide)
      · have := h19p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega)).pow_right b
  have hcop41 : Nat.Coprime (15 * 13 ^ a * 19 ^ b) (41 ^ c) :=
    (coprime_of_prime_gt h41p (not_dvd_15_13_19 h41p (by norm_num))).pow_right c
  have hcop47 : Nat.Coprime (15 * 13 ^ a * 19 ^ b * 41 ^ c) (47 ^ d) :=
    (coprime_of_prime_gt h47p (fun h => by
      rcases h47p.dvd_mul.mp h with h1 | h2
      · exact not_dvd_15_13_19 h47p (by norm_num) h1
      · have := h47p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega)).pow_right d
  have hcop67 : Nat.Coprime (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d) (67 ^ e) :=
    (coprime_of_prime_gt h67p (fun h => by
      rcases h67p.dvd_mul.mp h with h1 | h2
      · rcases h67p.dvd_mul.mp h1 with h1' | h41c
        · exact not_dvd_15_13_19 h67p (by norm_num) h1'
        · have := h67p.dvd_of_dvd_pow h41c; have := Nat.le_of_dvd (by norm_num) this; omega
      · have := h67p.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by norm_num) this; omega)).pow_right e
  have hcop1 : Nat.Coprime (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e) (p1 ^ a1) :=
    (coprime_of_prime_gt hp1 (not_dvd_prefix_5 hp1 hp1_lo)).pow_right a1
  have hcop2 : Nat.Coprime (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1) (p2 ^ a2) :=
    (coprime_of_prime_gt hp2 (fun h => by
      rcases hp2.dvd_mul.mp h with h1 | h2
      · exact not_dvd_prefix_5 hp2 (by omega) h1
      · have := hp2.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega)).pow_right a2
  have hndp3_M2 : ¬ p3 ∣ (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1 * p2 ^ a2) := fun h => by
    rcases hp3.dvd_mul.mp h with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1' | hp1d
      · exact not_dvd_prefix_5 hp3 (by omega) h1'
      · have := hp3.dvd_of_dvd_pow hp1d; have := Nat.le_of_dvd (by omega) this; omega
    · have := hp3.dvd_of_dvd_pow h2; have := Nat.le_of_dvd (by omega) this; omega
  have hcop3 : Nat.Coprime (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) :=
    (coprime_of_prime_gt hp3 hndp3_M2).pow_right a3
  have hsig15 : ∑ x ∈ (15 : ℕ).divisors, x = 24 := by
    rw [show (15 : ℕ) = 3 ^ 1 * 5 ^ 1 by norm_num,
      sum_divisors_mul_coprime (by norm_num : Nat.Coprime (3 ^ 1) (5 ^ 1)),
      sum_divisors_prime_pow_eq_sigmaPE h3p 1, sum_divisors_prime_pow_eq_sigmaPE h5p 1]
    decide
  set M := 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e
  set A1 := M * p1 ^ a1
  set A2 := A1 * p2 ^ a2
  have hsigM : ∑ x ∈ M.divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e := by
    dsimp only [M]
    rw [sum_divisors_mul_coprime hcop67, sum_divisors_mul_coprime hcop47,
      sum_divisors_mul_coprime hcop41, sum_divisors_mul_coprime hcop19,
      sum_divisors_mul_coprime hcop13, hsig15,
      sum_divisors_prime_pow_eq_sigmaPE h13p a, sum_divisors_prime_pow_eq_sigmaPE h19p b,
      sum_divisors_prime_pow_eq_sigmaPE h41p c, sum_divisors_prime_pow_eq_sigmaPE h47p d,
      sum_divisors_prime_pow_eq_sigmaPE h67p e]
  have hsigA1 : ∑ x ∈ A1.divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e * sigmaPE p1 a1 := by
    dsimp only [A1]; rw [sum_divisors_mul_coprime hcop1, hsigM, sum_divisors_prime_pow_eq_sigmaPE hp1 a1]
  have hsigA2 : ∑ x ∈ A2.divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
        sigmaPE p1 a1 * sigmaPE p2 a2 := by
    dsimp only [A2]; rw [sum_divisors_mul_coprime hcop2, hsigA1, sum_divisors_prime_pow_eq_sigmaPE hp2 a2]
  have hsig_eq : ∑ x ∈ n.divisors, x =
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hn_eq, sum_divisors_mul_coprime hcop3, hsigA2, sum_divisors_prime_pow_eq_sigmaPE hp3 a3]
  have hM_pos : 0 < M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num)
      (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))
  have hA1_pos : 0 < A1 := Nat.mul_pos hM_pos (Nat.pow_pos hp1.pos)
  have hA2_pos : 0 < A2 := Nat.mul_pos hA1_pos (Nat.pow_pos hp2.pos)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hA2_pos (Nat.pow_pos hp3.pos)
  have hdef_of : ∀ {d k s : ℕ}, 0 < d → 1 < k → n = d * k → ∑ x ∈ d.divisors, x = s → s < 2 * d := by
    intro d k s hd_pos hk_gt1 hmul hsd
    have hd_lt : d < n := by
      calc d = d * 1 := (mul_one d).symm
        _ < d * k := Nat.mul_lt_mul_of_pos_left hk_gt1 hd_pos
        _ = n := hmul.symm
    have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨k, hmul⟩, hd_lt⟩
    have hdd : d.Deficient := hdef d hmem
    have hprop : ∑ x ∈ d.properDivisors, x < d := hdd
    have hsum : ∑ x ∈ d.properDivisors, x + d = s := by
      rw [← hsd]; exact (Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)).symm
    omega
  have hp1_gt1 : 1 < p1 ^ a1 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha1)
  have hp2_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha2)
  have hp3_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega) (base_le_pow (by omega) ha3)
  have hdef0 : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e < 2 * M :=
    hdef_of hM_pos
      (lt_of_lt_of_le hp1_gt1 (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (n := a2) hp2.pos) (Nat.pow_pos (n := a3) hp3.pos))))
      (by rw [hn_eq]; dsimp only [A2, A1, M]; ring) hsigM
  have hdef1 : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
      sigmaPE p1 a1 < 2 * A1 :=
    hdef_of hA1_pos (lt_of_lt_of_le hp2_gt1 (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := a3) hp3.pos)))
      (by rw [hn_eq]; dsimp only [A2, A1, M]; ring) hsigA1
  have hdef2 : 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
      sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * A2 :=
    hdef_of hA2_pos hp3_gt1 (by rw [hn_eq]) hsigA2
  have hdef_prev : 2 ≤ a3 →
      24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
        sigmaPE p1 a1 * sigmaPE p2 a2 * (p3 + 1) < 2 * A2 * p3 := by
    intro ha3_ge2
    have hcop_prev : Nat.Coprime A2 (p3 ^ (a3 - 1)) :=
      (coprime_of_prime_gt hp3 hndp3_M2).pow_right (a3 - 1)
    have hsig_prev : ∑ x ∈ (A2 * p3 ^ (a3 - 1)).divisors, x =
        24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 (a3 - 1) := by
      rw [sum_divisors_mul_coprime hcop_prev, hsigA2, sum_divisors_prime_pow_eq_sigmaPE hp3 (a3 - 1)]
    have hn_prev : n = (A2 * p3 ^ (a3 - 1)) * p3 := by
      have hp3a : p3 ^ a3 = p3 ^ (a3 - 1) * p3 := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a3), pow_succ]
      rw [hn_eq, hp3a]; dsimp only [A2, A1, M]; ring
    have hlt_prev := hdef_of (Nat.mul_pos hA2_pos (Nat.pow_pos hp3.pos)) (by omega : 1 < p3)
      hn_prev hsig_prev
    have hle_sig : (p3 + 1) * p3 ^ (a3 - 2) ≤ sigmaPE p3 (a3 - 1) := by
      simpa [show a3 - 1 - 1 = a3 - 2 by omega] using
        (add_one_mul_pow_le_sigmaPE (p := p3) (e := a3 - 1) (by omega))
    have hp3_pow : p3 ^ (a3 - 1) = p3 * p3 ^ (a3 - 2) := by
      conv_lhs => rw [show a3 - 1 = (a3 - 2) + 1 by omega, pow_succ']
    have hmul_lt :
        (24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
          sigmaPE p1 a1 * sigmaPE p2 a2) * (p3 + 1) * p3 ^ (a3 - 2) <
        (2 * A2 * p3) * p3 ^ (a3 - 2) := by
      calc (24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
              sigmaPE p1 a1 * sigmaPE p2 a2) * (p3 + 1) * p3 ^ (a3 - 2)
          = (24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
              sigmaPE p1 a1 * sigmaPE p2 a2) * ((p3 + 1) * p3 ^ (a3 - 2)) := by ring
        _ ≤ (24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
              sigmaPE p1 a1 * sigmaPE p2 a2) * sigmaPE p3 (a3 - 1) := Nat.mul_le_mul_left _ hle_sig
        _ < 2 * (A2 * p3 ^ (a3 - 1)) := hlt_prev
        _ = (2 * A2 * p3) * p3 ^ (a3 - 2) := by rw [hp3_pow]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  exact ⟨hn_pos, hsig_eq, hdef0, hdef1, hdef2, hdef_prev⟩

private lemma branch_contra
    {a b c d e a1 a2 a3 p1 p2 p3 n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hodd1 : Odd p1) (hodd2 : Odd p2) (hodd3 : Odd p3)
    (hp1_lo : 71 ≤ p1) (hp2_lo : 73 ≤ p2) (hp3_lo : 79 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < LIMIT) (hw : n.Weird)
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) : False := by
  rcases branch_sigma ha1 ha2 ha3 hp1 hp2 hp3 hp1_lo hp12 hp23 hn_eq hdef with
    ⟨hn_pos, hsig_eq, hdef0, hdef1, hdef2, hdef_prev⟩
  rcases branch_goodCov ha hb hc hd he ha1 ha2 ha3 hp1 hp2 hp3
      hp1_lo hp2_lo hp12 hp23 hn_eq hn_lt with
    ⟨U, hcov, hUeq⟩
  have hab : 2 * n < ∑ x ∈ n.divisors, x := two_mul_lt_sum_divisors hw.1
  have hodd_n : Odd n := by
    rw [hn_eq]
    have h15 : Odd 15 := ⟨7, rfl⟩
    exact ((((((((h15.mul (odd_pow_of_odd ⟨6, rfl⟩)).mul
      (odd_pow_of_odd ⟨9, rfl⟩)).mul (odd_pow_of_odd ⟨20, rfl⟩)).mul
      (odd_pow_of_odd ⟨23, rfl⟩)).mul (odd_pow_of_odd ⟨33, rfl⟩)).mul
      (odd_pow_of_odd hodd1)).mul (odd_pow_of_odd hodd2)).mul (odd_pow_of_odd hodd3))
  set M := 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e
  set SM := 24 * sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e
  set S := SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have h24 : 24 ∣ S := by
    dsimp only [S, SM]
    refine ⟨sigmaPE 13 a * sigmaPE 19 b * sigmaPE 41 c * sigmaPE 47 d * sigmaPE 67 e *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have h3n : 3 ∣ n := ⟨5 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3,
    by rw [hn_eq]; dsimp only [M]; ring⟩
  have hp3_gt1 : 1 < p3 := lt_of_lt_of_le (by norm_num : 1 < 79) hp3_lo
  have hsig_lt : S * (p3 - 1) < 2 * p3 * n := by
    have hmul1 : sigmaPE p3 a3 * (p3 - 1) < p3 * p3 ^ a3 := by
      simpa [pow_succ'] using sigmaPE_mul_pred_lt hp3_gt1 a3
    have hA2_pos : 0 < SM * sigmaPE p1 a1 * sigmaPE p2 a2 := by
      dsimp only [SM]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.mul_pos (by norm_num) (sigmaPE_pos 13 a)) (sigmaPE_pos 19 b)) (sigmaPE_pos 41 c))
        (sigmaPE_pos 47 d)) (sigmaPE_pos 67 e)) (sigmaPE_pos p1 a1)) (sigmaPE_pos p2 a2)
    calc S * (p3 - 1)
        = (SM * sigmaPE p1 a1 * sigmaPE p2 a2) * (sigmaPE p3 a3 * (p3 - 1)) := by dsimp only [S]; ring
      _ < (SM * sigmaPE p1 a1 * sigmaPE p2 a2) * (p3 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_left hmul1 hA2_pos
      _ ≤ (2 * (M * p1 ^ a1 * p2 ^ a2)) * (p3 * p3 ^ a3) := Nat.mul_le_mul_right _ (le_of_lt hdef2)
      _ = 2 * p3 * n := by rw [hn_eq]; dsimp only [M]; ring
  have hΔ : 2 * n + 30 = S :=
    delta_eq_30_of_goodCov hn_pos (le_trans (by norm_num : 61 ≤ 79) hp3_lo) hsig_eq hcov hUeq h24 h3n hodd_n hsig_lt
      (by rwa [hsig_eq] at hab) hw.2
  have hnd13 : ¬ 13 ∣ S := not_dvd_of_delta30 hΔ
    ⟨15 * 13 ^ (a - 1) * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by
      have : 13 ^ a = 13 * 13 ^ (a - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
      rw [hn_eq]; dsimp only [M]; rw [this]; ring⟩ (by decide)
  have hnd19 : ¬ 19 ∣ S := not_dvd_of_delta30 hΔ
    ⟨15 * 13 ^ a * 19 ^ (b - 1) * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by
      have : 19 ^ b = 19 * 19 ^ (b - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
      rw [hn_eq]; dsimp only [M]; rw [this]; ring⟩ (by decide)
  have hnd41 : ¬ 41 ∣ S := not_dvd_of_delta30 hΔ
    ⟨15 * 13 ^ a * 19 ^ b * 41 ^ (c - 1) * 47 ^ d * 67 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by
      have : 41 ^ c = 41 * 41 ^ (c - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hc, pow_succ']
      rw [hn_eq]; dsimp only [M]; rw [this]; ring⟩ (by decide)
  have hnd47 : ¬ 47 ∣ S := not_dvd_of_delta30 hΔ
    ⟨15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ (d - 1) * 67 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by
      have : 47 ^ d = 47 * 47 ^ (d - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
      rw [hn_eq]; dsimp only [M]; rw [this]; ring⟩ (by decide)
  have hnd67 : ¬ 67 ∣ S := not_dvd_of_delta30 hΔ
    ⟨15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ (e - 1) * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by
      have : 67 ^ e = 67 * 67 ^ (e - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
      rw [hn_eq]; dsimp only [M]; rw [this]; ring⟩ (by decide)
  have hndp1S : ¬ p1 ∣ S := not_dvd_of_delta30 hΔ
    ⟨M * p1 ^ (a1 - 1) * p2 ^ a2 * p3 ^ a3, by
      have : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ']
      rw [hn_eq, this]; ring⟩ (fun h => not_lt_of_ge (le_trans hp1_lo (Nat.le_of_dvd (by norm_num) h)) (by norm_num : 30 < 71))
  have hndp2S : ¬ p2 ∣ S := not_dvd_of_delta30 hΔ
    ⟨M * p1 ^ a1 * p2 ^ (a2 - 1) * p3 ^ a3, by
      have : p2 ^ a2 = p2 * p2 ^ (a2 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha2, pow_succ']
      rw [hn_eq, this]; ring⟩ (fun h => not_lt_of_ge (le_trans hp2_lo (Nat.le_of_dvd (by norm_num) h)) (by norm_num : 30 < 73))
  have hndp3S : ¬ p3 ∣ S := not_dvd_of_delta30 hΔ
    ⟨M * p1 ^ a1 * p2 ^ a2 * p3 ^ (a3 - 1), by
      have : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha3, pow_succ']
      rw [hn_eq, this]; ring⟩ (fun h => not_lt_of_ge (le_trans hp3_lo (Nat.le_of_dvd (by norm_num) h)) (by norm_num : 30 < 79))
  have hbad_of_dvd : ∀ {X : ℕ}, X ∣ S → badS X = false := fun hXS =>
    badS_false_of_not_dvd (fun h => hnd13 (dvd_trans h hXS)) (fun h => hnd19 (dvd_trans h hXS))
      (fun h => hnd41 (dvd_trans h hXS)) (fun h => hnd47 (dvd_trans h hXS))
      (fun h => hnd67 (dvd_trans h hXS))
  have hbada : badS (sigmaPE 13 a) = false := hbad_of_dvd ⟨24 * sigmaPE 19 b * sigmaPE 41 c *
    sigmaPE 47 d * sigmaPE 67 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by dsimp only [S, SM]; ring⟩
  have hbadb : badS (sigmaPE 19 b) = false := hbad_of_dvd ⟨24 * sigmaPE 13 a * sigmaPE 41 c *
    sigmaPE 47 d * sigmaPE 67 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by dsimp only [S, SM]; ring⟩
  have hbadc : badS (sigmaPE 41 c) = false := hbad_of_dvd ⟨24 * sigmaPE 13 a * sigmaPE 19 b *
    sigmaPE 47 d * sigmaPE 67 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by dsimp only [S, SM]; ring⟩
  have hbadd : badS (sigmaPE 47 d) = false := hbad_of_dvd ⟨24 * sigmaPE 13 a * sigmaPE 19 b *
    sigmaPE 41 c * sigmaPE 67 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by dsimp only [S, SM]; ring⟩
  have hbade : badS (sigmaPE 67 e) = false := hbad_of_dvd ⟨24 * sigmaPE 13 a * sigmaPE 19 b *
    sigmaPE 41 c * sigmaPE 47 d * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by dsimp only [S, SM]; ring⟩
  have hbad1 : badS (sigmaPE p1 a1) = false := hbad_of_dvd ⟨SM * sigmaPE p2 a2 * sigmaPE p3 a3, by dsimp only [S]; ring⟩
  have hbad2 : badS (sigmaPE p2 a2) = false := hbad_of_dvd ⟨SM * sigmaPE p1 a1 * sigmaPE p3 a3, by dsimp only [S]; ring⟩
  have hbad3 : a3 = 1 → badS (p3 + 1) = false := by
    rintro rfl
    exact hbad_of_dvd ⟨SM * sigmaPE p1 a1 * sigmaPE p2 a2, by dsimp only [S]; rw [sigmaPE_one]; ring⟩
  have hDef0_p1 : SM * (p1 + 1) < 2 * M * p1 := by
    have hle : (p1 + 1) * p1 ^ (a1 - 1) ≤ sigmaPE p1 a1 := add_one_mul_pow_le_sigmaPE ha1
    have hp1p : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ']
    have hmul : SM * (p1 + 1) * p1 ^ (a1 - 1) < (2 * M * p1) * p1 ^ (a1 - 1) := by
      calc SM * (p1 + 1) * p1 ^ (a1 - 1)
          = SM * ((p1 + 1) * p1 ^ (a1 - 1)) := by ring
        _ ≤ SM * sigmaPE p1 a1 := Nat.mul_le_mul_left SM hle
        _ < 2 * (M * p1 ^ a1) := hdef1
        _ = (2 * M * p1) * p1 ^ (a1 - 1) := by rw [hp1p]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hDef1_p2 : SM * sigmaPE p1 a1 * (p2 + 1) < 2 * (M * p1 ^ a1) * p2 := by
    have hle : (p2 + 1) * p2 ^ (a2 - 1) ≤ sigmaPE p2 a2 := add_one_mul_pow_le_sigmaPE ha2
    have hp2p : p2 ^ a2 = p2 * p2 ^ (a2 - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha2, pow_succ']
    have hmul : (SM * sigmaPE p1 a1) * (p2 + 1) * p2 ^ (a2 - 1) < (2 * (M * p1 ^ a1) * p2) * p2 ^ (a2 - 1) := by
      calc (SM * sigmaPE p1 a1) * (p2 + 1) * p2 ^ (a2 - 1)
          = (SM * sigmaPE p1 a1) * ((p2 + 1) * p2 ^ (a2 - 1)) := by ring
        _ ≤ (SM * sigmaPE p1 a1) * sigmaPE p2 a2 := Nat.mul_le_mul_left _ hle
        _ < 2 * (M * p1 ^ a1 * p2 ^ a2) := hdef2
        _ = (2 * (M * p1 ^ a1) * p2) * p2 ^ (a2 - 1) := by rw [hp2p]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hndp1_SM : ¬ p1 ∣ SM := fun h => hndp1S (dvd_trans h ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by dsimp only [S]; ring⟩)
  have hndp2_SM1 : ¬ p2 ∣ SM * sigmaPE p1 a1 := fun h => hndp2S (dvd_trans h ⟨sigmaPE p2 a2 * sigmaPE p3 a3, by dsimp only [S]; ring⟩)
  have hndp3_SM2 : ¬ p3 ∣ SM * sigmaPE p1 a1 * sigmaPE p2 a2 := fun h => hndp3S (dvd_trans h ⟨sigmaPE p3 a3, rfl⟩)
  have hndQ_1 : notDiv67 p1 = true := notDiv67_of_prime hp1 hp1_lo
  have hndQ_2 : notDiv67 p2 = true := notDiv67_of_prime hp2 (le_trans (by norm_num : 71 ≤ 73) hp2_lo)
  have hndQ_3 : notDiv67 p3 = true := notDiv67_of_prime hp3 (le_trans (by norm_num : 71 ≤ 79) hp3_lo)
  have hsz_n : M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT := by rw [← hn_eq]; exact hn_lt
  have hΔ_n : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 30 = SM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq]; exact hΔ
  have hfailP : checkPrefix M SM = true → False := fun hchk =>
    checkPrefix_sound hp1_lo hodd1 hodd2 ha1 ha2 ha3 hp12 hp23
      hdef0 hDef0_p1 hdef1 hDef1_p2 hdef2 hndQ_1 hbad1 hndp1_SM
      hndQ_2 hbad2 hndp2_SM1 hndQ_3 hbad3 hndp3_SM2 hdef_prev hsz_n hΔ_n hchk
  have h19_ge : 19 ≤ 19 ^ b := base_le_pow (by norm_num) hb
  have h41_ge : 41 ≤ 41 ^ c := base_le_pow (by norm_num) hc
  have h47_ge : 47 ≤ 47 ^ d := base_le_pow (by norm_num) hd
  have h67_ge : 67 ≤ 67 ^ e := base_le_pow (by norm_num) he
  have hp1_ge' : 71 ≤ p1 ^ a1 := le_trans hp1_lo (base_le_pow (le_trans (by norm_num : 1 ≤ 71) hp1_lo) ha1)
  have hp2_ge' : 73 ≤ p2 ^ a2 := le_trans hp2_lo (base_le_pow (le_trans (by norm_num : 1 ≤ 73) hp2_lo) ha2)
  have hp3_ge' : 79 ≤ p3 ^ a3 := le_trans hp3_lo (base_le_pow (le_trans (by norm_num : 1 ≤ 79) hp3_lo) ha3)
  have hszE : M * (71 * 73 * 79) < LIMIT :=
    lt_of_le_of_lt (by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hp1_ge') hp2_ge') hp3_ge'
      have h2 : M * (71 * 73 * 79) = M * 71 * 73 * 79 := by ring
      rw [h2]; exact h1) hsz_n
  have hszD : (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d) * (67 * 71 * 73 * 79) < LIMIT :=
    lt_of_le_of_lt (by
      have : (15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d) * (67 * 71 * 73 * 79) =
          ((15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d) * 67) * (71 * 73 * 79) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h67_ge)) hszE
  have hszC : (15 * 13 ^ a * 19 ^ b * 41 ^ c) * (47 * 67 * 71 * 73 * 79) < LIMIT :=
    lt_of_le_of_lt (by
      have : (15 * 13 ^ a * 19 ^ b * 41 ^ c) * (47 * 67 * 71 * 73 * 79) =
          ((15 * 13 ^ a * 19 ^ b * 41 ^ c) * 47) * (67 * 71 * 73 * 79) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h47_ge)) hszD
  have hszB : (15 * 13 ^ a * 19 ^ b) * (41 * 47 * 67 * 71 * 73 * 79) < LIMIT :=
    lt_of_le_of_lt (by
      have : (15 * 13 ^ a * 19 ^ b) * (41 * 47 * 67 * 71 * 73 * 79) =
          ((15 * 13 ^ a * 19 ^ b) * 41) * (47 * 67 * 71 * 73 * 79) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h41_ge)) hszC
  have hszA : (15 * 13 ^ a) * (19 * 41 * 47 * 67 * 71 * 73 * 79) < LIMIT :=
    lt_of_le_of_lt (by
      have : (15 * 13 ^ a) * (19 * 41 * 47 * 67 * 71 * 73 * 79) =
          ((15 * 13 ^ a) * 19) * (41 * 47 * 67 * 71 * 73 * 79) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h19_ge)) hszB
  have hfailE := fun k (hk : k ≤ e) h => checkExpE_sound hbade hszE hfailP 10 k hk h
  have hfailD := fun k (hk : k ≤ d) h => checkExpD_sound hbadd hszD (hfailE 1 he) 10 k hk h
  have hfailC := fun k (hk : k ≤ c) h => checkExpC_sound hbadc hszC (hfailD 1 hd) 10 k hk h
  have hfailB := fun k (hk : k ≤ b) h => checkExpB_sound hbadb hszB (hfailC 1 hc) 10 k hk h
  by_cases ha1_eq : a = 1
  · subst ha1_eq; exact hfailB 1 hb cert_a1
  · by_cases ha2_eq : a = 2
    · subst ha2_eq; exact hfailB 1 hb cert_a2
    · have ha3_ge : 3 ≤ a := by
        clear hfailB hfailC hfailD hfailE hszA hszB hszC hszD hszE hfailP hΔ_n hsz_n hDef1_p2 hDef0_p1
          hbad3 hbad2 hbad1 hbade hbadd hbadc hbadb hbada hbad_of_dvd hndp3S hndp2S hndp1S hnd67 hnd47
          hnd41 hnd19 hnd13 hΔ hsig_lt h3n h24 hodd_n hab hUeq hcov hdef_prev hdef2 hdef1 hdef0 hsig_eq
          hn_pos hdef hw hn_lt hn_eq
        omega
      exact checkExpA_sound hbada hszA (hfailB 1 hb) 10 3 ha3_ge cert_a3p

/- ### Part 7: Primality gap helpers and final theorem `OMA.solution` -/

private lemma ge_71_of_ge_69_prime {p : ℕ} (hp : p.Prime) (h69 : 69 ≤ p) (hodd : Odd p) : 71 ≤ p := by
  by_contra hlt
  have : p < 71 := Nat.lt_of_not_ge hlt
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hodd (by decide)

private lemma ge_79_of_ge_75_prime {p : ℕ} (hp : p.Prime) (h75 : 75 ≤ p) (hodd : Odd p) : 79 ≤ p := by
  by_contra hlt
  have : p < 79 := Nat.lt_of_not_ge hlt
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hodd (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd hodd (by decide)

theorem main_thm : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _ n hn_lt hw hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩; · cases hxs
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩; · cases hxs with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p13, a⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p19, b⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p41, c⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p47, d⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨⟨p67, e⟩, xs⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs with _ | ⟨_, _⟩
  swap; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  cases hxs with | cons hx3 h1 =>
  cases h1 with | cons hx5 h2 =>
  cases h2 with | cons hx13 h3 =>
  cases h3 with | cons hx19 h4 =>
  cases h4 with | cons hx41 h5 =>
  cases h5 with | cons hx47 h6 =>
  cases h6 with | cons hx67 _ =>
  rcases hx3 with ⟨_, rfl, _, he3⟩; have he3' : e3 = 1 := (he3 rfl).symm; subst he3'
  rcases hx5 with ⟨_, rfl, _, he5⟩; have he5' : e5 = 1 := (he5 rfl).symm; subst he5'
  rcases hx13 with ⟨_, rfl, ha, _⟩
  rcases hx19 with ⟨_, rfl, hb, _⟩
  rcases hx41 with ⟨_, rfl, hc, _⟩
  rcases hx47 with ⟨_, rfl, hd, _⟩
  rcases hx67 with ⟨_, rfl, he, _⟩
  dsimp only at ha hb hc hd he
  rcases ys with _ | ⟨⟨p1, a1⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p2, a2⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨⟨p3', a3⟩, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_69, _, hp1, hodd1, ha1, hp12, _, hp2, hodd2, ha2, hp23, _, hp3', hodd3, ha3, _⟩
  have hp1_71 : 71 ≤ p1 := ge_71_of_ge_69_prime hp1 hp1_69 hodd1
  have hp2_73 : 73 ≤ p2 := by omega
  have hp3_79 : 79 ≤ p3' := ge_79_of_ge_75_prime hp3' (by omega) hodd3
  have hn_eq : n = 15 * 13 ^ a * 19 ^ b * 41 ^ c * 47 ^ d * 67 ^ e * p1 ^ a1 * p2 ^ a2 * p3' ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  exact branch_contra ha hb hc hd he ha1 ha2 ha3
    hp1 hp2 hp3' hodd1 hodd2 hodd3 hp1_71 hp2_73 hp3_79 hp12 hp23 hn_eq hn_lt hw hdef

end Erdos470Cutoff69H1_3705

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 :=
  Erdos470Cutoff69H1_3705.main_thm
