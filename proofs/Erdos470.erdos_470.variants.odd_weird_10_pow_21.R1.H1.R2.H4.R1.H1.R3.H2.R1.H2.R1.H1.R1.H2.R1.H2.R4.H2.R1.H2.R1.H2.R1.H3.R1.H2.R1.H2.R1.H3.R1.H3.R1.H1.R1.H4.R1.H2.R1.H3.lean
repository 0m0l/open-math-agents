import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H4.R1.H2.R1.H3`

Exact target (`H3`):
`closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (43, 1, false), (47, 1, false)] 195 3 (10 ^ 21)`.

## Attribution
- Mathematical framework: W. Fang, *"There is no odd weird number below $10^{21}$"*, arXiv:2207.12906 (2022).
- Defining reduction: `reductions/Erdos470...R1.H4.R1.H2.R1.lean`.
- Adapted Lean 4 subset-sum interval lifting, AM-GM deficiency bounds, linear-witness prime cover
  certificates, and sorted early-exit modular divisibility sieve from prior accepted `@bdolan02`
  proofs (including cutoff 273 `H3`).
-/

namespace Erdos470Cutoff195H3

/- ### 1. Basic `sigmaPE`, subset sums, and `GoodCov50` -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => 1 + p * sigmaPE p e

private lemma sigmaPE_zero (p : ℕ) : sigmaPE p 0 = 1 := rfl
private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by simp [sigmaPE]; ring
private lemma sigmaPE_two (p : ℕ) : sigmaPE p 2 = p * p + p + 1 := by simp [sigmaPE]; ring
private lemma sigmaPE_three (p : ℕ) : sigmaPE p 3 = p * p * p + p * p + p + 1 := by
  simp [sigmaPE]; ring
private lemma sigmaPE_succ_eq (p e : ℕ) : sigmaPE p (e + 1) = 1 + p * sigmaPE p e := rfl

private lemma sigmaPE_eq_sum_range (p : ℕ) :
    ∀ e, sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i
  | 0 => by simp [sigmaPE]
  | e + 1 => by
    rw [sigmaPE_succ_eq, sigmaPE_eq_sum_range p e]
    conv_rhs => rw [Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (pow_succ' p i).symm

private lemma sigmaPE_ge_pow (p : ℕ) : ∀ e, p ^ e ≤ sigmaPE p e
  | 0 => by simp [sigmaPE]
  | e + 1 => by
    rw [sigmaPE_succ_eq, pow_succ']
    exact le_trans (Nat.mul_le_mul_left p (sigmaPE_ge_pow p e)) (Nat.le_add_left _ _)

private lemma sigmaPE_ge_mul_add_one (p : ℕ) : ∀ e, 1 ≤ e → p ^ (e - 1) * (p + 1) ≤ sigmaPE p e
  | 0, h => by omega
  | 1, _ => by simp [sigmaPE]
  | e + 2, _ => by
    have ih := sigmaPE_ge_mul_add_one p (e + 1) (by omega)
    rw [sigmaPE_succ_eq]
    have hpow : p ^ (e + 1) * (p + 1) = p * (p ^ e * (p + 1)) := by rw [pow_succ']; ring
    have hmul : p * (p ^ e * (p + 1)) ≤ p * sigmaPE p (e + 1) := Nat.mul_le_mul_left p ih
    simpa [Nat.add_sub_cancel, hpow] using Nat.le_add_left_of_le hmul

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 2 ≤ p) :
    ∀ e, sigmaPE p e * (p - 1) < p * p ^ e
  | 0 => by simp [sigmaPE]; omega
  | e + 1 => by
    have ih := sigmaPE_mul_sub_lt hp e
    rw [sigmaPE_succ_eq]
    have h1 : (1 + p * sigmaPE p e) * (p - 1) = (p - 1) + p * (sigmaPE p e * (p - 1)) := by ring
    rw [h1, pow_succ']
    have h2 : p * (sigmaPE p e * (p - 1)) + p ≤ p * (p * p ^ e) := by
      have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt ih)
      simpa [Nat.mul_succ] using this
    omega

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, sigmaPE_eq_sum_range]
  rfl

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (e : ℕ) :
    ∑ d ∈ (m * p ^ e).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p e := by
  have hcop : Nat.Coprime m (p ^ e) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow hp e]

private lemma ndvd_mul2 {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ p ∣ a * b := fun h => (hp.dvd_mul.mp h).elim ha hb

private lemma ndvd_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (e : ℕ) :
    ¬ p ∣ q ^ e := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

private lemma ndvd_195 {p : ℕ} (hp : p.Prime) (hp14 : 14 ≤ p) : ¬ p ∣ 195 := by
  intro h
  have h1 : p ∣ 3 * 5 * 13 := by simpa using h
  rcases hp.dvd_mul.mp h1 with h35 | h13
  · rcases hp.dvd_mul.mp h35 with h3 | h5
    · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
  · have := Nat.le_of_dvd (by norm_num) h13; omega

private lemma abundant_lt_sigma {n : ℕ} (hAb : n.Abundant) : 2 * n < ∑ d ∈ n.divisors, d := by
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

private lemma def_lt_sigma {n d : ℕ}
    (hdef : ∀ x ∈ n.properDivisors, x.Deficient) (hdvd : d ∣ n) (hlt : d < n) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have hmem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  have hD : d.Deficient := hdef d hmem
  rw [Nat.Deficient] at hD
  have hsplit : ∑ x ∈ d.divisors, x = (∑ x ∈ d.properDivisors, x) + d := by
    have hdpos : d ≠ 0 := by intro h0; subst h0; omega
    rw [← Nat.insert_self_properDivisors hdpos, Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hTsub : T ⊆ n.properDivisors)
    (hTsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) : n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff (f := fun d : ℕ => d) hTsub
  omega

private def HasSum (D : Finset ℕ) (s : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = s

private lemma hasSum_disjoint_union {A B : Finset ℕ} {a b : ℕ}
    (hdisj : Disjoint A B) (ha : HasSum A a) (hb : HasSum B b) :
    HasSum (A ∪ B) (a + b) := by
  rcases ha with ⟨Sa, hSa, rfl⟩
  rcases hb with ⟨Sb, hSb, rfl⟩
  have hdisj' : Disjoint Sa Sb :=
    Finset.disjoint_left.mpr fun x hxA hxB => Finset.disjoint_left.mp hdisj (hSa hxA) (hSb hxB)
  refine ⟨Sa ∪ Sb, Finset.union_subset_union hSa hSb, ?_⟩
  rw [Finset.sum_union hdisj']

private lemma hasSum_image_mul {A : Finset ℕ} {p a : ℕ} (hp : 0 < p) (ha : HasSum A a) :
    HasSum (A.image (p * ·)) (p * a) := by
  rcases ha with ⟨S, hS, rfl⟩
  refine ⟨S.image (p * ·), Finset.image_subset_image hS, ?_⟩
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp h), Finset.mul_sum]

private def GoodCov50 (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ s, 50 ≤ s → s ≤ U → HasSum D s

/- ### 2. Base `3705 = 195 · 19` subset-sum DP, mod-19 lifting, and `GoodCov50` induction -/

private def dpStep (d : ℕ) (mask : ℕ) : ℕ :=
  mask ||| (mask <<< d)

private def dpBuild : List ℕ → ℕ → ℕ
  | [], mask => mask
  | d :: ds, mask => dpBuild ds (dpStep d mask)

private def bitSet (mask s : ℕ) : Bool :=
  mask.testBit s

private lemma bitSet_zero_iff (s : ℕ) : bitSet 1 s = true ↔ s = 0 := by
  cases s with
  | zero => simp [bitSet]
  | succ k => simp [bitSet, Nat.testBit_succ]

private lemma bitSet_dpStep {d mask s : ℕ} (h : bitSet (dpStep d mask) s = true) :
    bitSet mask s = true ∨ (d ≤ s ∧ bitSet mask (s - d) = true) := by
  unfold bitSet dpStep at h
  unfold bitSet
  rw [Nat.testBit_or, Nat.testBit_shiftLeft] at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact Or.inl h1
  · rcases Bool.and_eq_true_iff.mp h2 with ⟨hd, hm⟩
    exact Or.inr ⟨by simpa using hd, hm⟩

private lemma dpBuild_sound :
    ∀ (ds : List ℕ) (D : Finset ℕ) (mask : ℕ),
      (∀ s, bitSet mask s = true → HasSum D s) →
      (∀ d ∈ ds, d ∉ D) →
      ds.Nodup →
      ∀ s, bitSet (dpBuild ds mask) s = true → HasSum (D ∪ ds.toFinset) s
  | [], D, mask, hbase, _, _, s, hs => by
    simpa [dpBuild] using hbase s hs
  | d :: ds, D, mask, hbase, hdisj, hnodup, s, hs => by
    rw [dpBuild] at hs
    rw [List.nodup_cons] at hnodup
    have hbase' : ∀ t, bitSet (dpStep d mask) t = true → HasSum (insert d D) t := by
      intro t ht
      rcases bitSet_dpStep ht with h1 | ⟨hdle, h2⟩
      · rcases hbase t h1 with ⟨S, hSsub, hSsum⟩
        exact ⟨S, Finset.Subset.trans hSsub (Finset.subset_insert d D), hSsum⟩
      · rcases hbase (t - d) h2 with ⟨S, hSsub, hSsum⟩
        have hd_not_S : d ∉ S := fun hdS => hdisj d List.mem_cons_self (hSsub hdS)
        refine ⟨insert d S, Finset.insert_subset_insert d hSsub, ?_⟩
        rw [Finset.sum_insert hd_not_S, hSsum]
        omega
    have hdisj' : ∀ x ∈ ds, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnodup.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hD
    have hres := dpBuild_sound ds (insert d D) (dpStep d mask) hbase' hdisj' hnodup.2 s hs
    have hunion : insert d D ∪ ds.toFinset = D ∪ (d :: ds).toFinset := by
      ext x; simp
    rwa [hunion] at hres

private def divs3705 : List ℕ :=
  [1, 3, 5, 13, 15, 19, 39, 57, 65, 95, 195, 247, 285, 741, 1235, 3705]

private def checkBase3705Mask : Bool :=
  let mask := dpBuild divs3705 1
  (List.range 2966).all fun s =>
    s == 2 || s == 7 || s == 10 || s == 11 || s == 12 ||
      s == 26 || s == 30 || s == 46 || s == 49 || bitSet mask s

private lemma checkBase3705Mask_ok : checkBase3705Mask = true := by decide +kernel
private lemma divs3705_nodup : divs3705.Nodup := by decide

private lemma divs3705_sub : divs3705.toFinset ⊆ (3705 : ℕ).divisors := by
  intro x hx
  have hmem : x ∈ divs3705 := List.mem_toFinset.mp hx
  have hdvd : x ∣ 3705 := by
    fin_cases hmem <;> norm_num
  exact Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩

private lemma base3705_hasSum {s : ℕ} (hs : s ≤ 2965)
    (h2 : s ≠ 2) (h7 : s ≠ 7) (h10 : s ≠ 10) (h11 : s ≠ 11) (h12 : s ≠ 12)
    (h26 : s ≠ 26) (h30 : s ≠ 30) (h46 : s ≠ 46) (h49 : s ≠ 49) :
    HasSum (3705 : ℕ).divisors s := by
  have hall := List.all_eq_true.mp checkBase3705Mask_ok s (List.mem_range.mpr (by omega))
  have hbit : bitSet (dpBuild divs3705 1) s = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact absurd h h2
    · exact absurd h h7
    · exact absurd h h10
    · exact absurd h h11
    · exact absurd h h12
    · exact absurd h h26
    · exact absurd h h30
    · exact absurd h h46
    · exact absurd h h49
    · exact h
  have hbase : ∀ t, bitSet 1 t = true → HasSum (∅ : Finset ℕ) t := by
    intro t ht
    rw [bitSet_zero_iff] at ht; subst ht
    exact ⟨∅, Finset.Subset.refl _, by simp⟩
  have hres := dpBuild_sound divs3705 ∅ 1 hbase (fun _ _ => by simp) divs3705_nodup s hbit
  rw [Finset.empty_union] at hres
  rcases hres with ⟨S, hSsub, hSsum⟩
  exact ⟨S, Finset.Subset.trans hSsub divs3705_sub, hSsum⟩

private lemma base3705_goodCov : GoodCov50 (3705 : ℕ).divisors 2965 :=
  fun _ hlo hhi => base3705_hasSum hhi (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)

-- Every residue mod 19 is realized as a subset sum of `195.divisors` of size ≤ 68.
private def res19Table (r : ℕ) : ℕ :=
  match r with
  | 0 => 0 | 1 => 1 | 2 => 21 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6
  | 7 => 45 | 8 => 8 | 9 => 9 | 10 => 29 | 11 => 68 | 12 => 31
  | 13 => 13 | 14 => 14 | 15 => 15 | 16 => 16 | 17 => 17 | _ => 18

private def divs195 : List ℕ := [1, 3, 5, 13, 15, 39, 65, 195]

private def checkRes19 : Bool :=
  let mask := dpBuild divs195 1
  (List.range 19).all fun r =>
    let t := res19Table r
    t ≤ 68 && t % 19 == r && bitSet mask t

private lemma checkRes19_ok : checkRes19 = true := by decide +kernel
private lemma divs195_nodup : divs195.Nodup := by decide

private lemma divs195_sub : divs195.toFinset ⊆ (195 : ℕ).divisors := by
  intro x hx
  have hmem : x ∈ divs195 := List.mem_toFinset.mp hx
  have hdvd : x ∣ 195 := by fin_cases hmem <;> norm_num
  exact Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩

private lemma base195_res19 (r : ℕ) (hr : r < 19) :
    res19Table r ≤ 68 ∧ res19Table r % 19 = r ∧ HasSum (195 : ℕ).divisors (res19Table r) := by
  have hall := List.all_eq_true.mp checkRes19_ok r (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  rcases hall with ⟨⟨hle, hmod⟩, hbit⟩
  have hbase : ∀ t, bitSet 1 t = true → HasSum (∅ : Finset ℕ) t := by
    intro t ht
    rw [bitSet_zero_iff] at ht; subst ht
    exact ⟨∅, Finset.Subset.refl _, by simp⟩
  have hres := dpBuild_sound divs195 ∅ 1 hbase (fun _ _ => by simp) divs195_nodup (res19Table r) hbit
  rw [Finset.empty_union] at hres
  rcases hres with ⟨S, hSsub, hSsum⟩
  exact ⟨hle, hmod, S, Finset.Subset.trans hSsub divs195_sub, hSsum⟩

private lemma base195_pow19_goodCov :
    ∀ k, GoodCov50 (195 * 19 ^ (k + 1)).divisors (2965 * 19 ^ k)
  | 0 => by simpa using base3705_goodCov
  | k + 1 => by
    have ih := base195_pow19_goodCov k
    have hprev_sub : (195 * 19 ^ (k + 1)).divisors ⊆ (195 * 19 ^ (k + 2)).divisors := by
      intro x hx
      refine Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) ?_, by positivity⟩
      exact mul_dvd_mul_left 195 (pow_dvd_pow 19 (by omega))
    have h195_sub : (195 : ℕ).divisors ⊆ (195 * 19 ^ (k + 2)).divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) _, by positivity⟩
    have himg_sub : (195 * 19 ^ (k + 1)).divisors.image (19 * ·) ⊆ (195 * 19 ^ (k + 2)).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
      rw [show (195 : ℕ) * 19 ^ (k + 2) = 19 * (195 * 19 ^ (k + 1)) by rw [pow_succ]; ring]
      exact mul_dvd_mul_left 19 (Nat.dvd_of_mem_divisors hd)
    have hdisj : Disjoint (195 : ℕ).divisors ((195 * 19 ^ (k + 1)).divisors.image (19 * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      have h19 : (19 : ℕ) ∣ 195 := dvd_trans (dvd_mul_right 19 d) (Nat.dvd_of_mem_divisors hx1)
      omega
    intro s hlo hhi
    by_cases hsU : s ≤ 2965 * 19 ^ k
    · rcases ih s hlo hsU with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub hprev_sub, hSsum⟩
    · have hpow_ge : 1 ≤ 19 ^ k := Nat.one_le_pow k 19 (by norm_num)
      have hU_ge : 2965 ≤ 2965 * 19 ^ k := by nlinarith
      rcases base195_res19 (s % 19) (Nat.mod_lt s (by norm_num)) with ⟨ht_le, ht_mod, htSum⟩
      set t := res19Table (s % 19)
      have hq_lo : 50 ≤ (s - t) / 19 := by omega
      have hq_hi : (s - t) / 19 ≤ 2965 * 19 ^ k := by
        apply Nat.div_le_of_le_mul
        have : 19 * (2965 * 19 ^ k) = 2965 * 19 ^ (k + 1) := by rw [pow_succ]; ring
        omega
      have hdecomp : t + 19 * ((s - t) / 19) = s := by omega
      have hqSum := ih ((s - t) / 19) hq_lo hq_hi
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul (by norm_num) hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset h195_sub himg_sub), hSsum⟩

private lemma goodCov50_mul_prime_pow {m U p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hnd : ¬ p ∣ m) (hcov : GoodCov50 m.divisors U) (hstep : 51 * p + 49 ≤ U) (e : ℕ) :
    GoodCov50 (m * p ^ e).divisors (U * p ^ e) := by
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
    intro s hlo hhi
    by_cases hsU : s ≤ U
    · rcases hcov s hlo hsU with ⟨S, hSsub, hSsum⟩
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
      have htSum := hcov t ht1 ht2
      have hqSum := ih ((s - t) / p) hq_lo hq_hi
      have hcomb := hasSum_disjoint_union hdisj htSum (hasSum_image_mul hppos hqSum)
      rw [hdecomp] at hcomb
      rcases hcomb with ⟨S, hSsub, hSsum⟩
      exact ⟨S, Finset.Subset.trans hSsub (Finset.union_subset hM0_sub hMe_sub), hSsum⟩

/- ### 3. Exact `σ(n)` formula and forcing `σ(n) = 2 * n + 30` -/

private lemma sigma_195 : ∑ d ∈ (195 : ℕ).divisors, d = 336 := by decide

private lemma sig_n_formula {e19 e23 e43 e47 p a q b r c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp197 : 197 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r) :
    ∑ d ∈ (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c).divisors, d =
      336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
        sigmaPE p a * sigmaPE q b * sigmaPE r c := by
  have hp19 : Nat.Prime 19 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp43 : Nat.Prime 43 := by norm_num
  have hp47 : Nat.Prime 47 := by norm_num
  have hnd19 : ¬ 19 ∣ 195 := by norm_num
  have hnd23 : ¬ 23 ∣ 195 * 19 ^ e19 :=
    ndvd_mul2 hp23 (by norm_num) (ndvd_pow hp23 hp19 (by omega) e19)
  have hnd43 : ¬ 43 ∣ 195 * 19 ^ e19 * 23 ^ e23 :=
    ndvd_mul2 hp43 (ndvd_mul2 hp43 (by norm_num) (ndvd_pow hp43 hp19 (by omega) e19))
      (ndvd_pow hp43 hp23 (by omega) e23)
  have hnd47 : ¬ 47 ∣ 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 :=
    ndvd_mul2 hp47 (ndvd_mul2 hp47 (ndvd_mul2 hp47 (by norm_num) (ndvd_pow hp47 hp19 (by omega) e19))
      (ndvd_pow hp47 hp23 (by omega) e23)) (ndvd_pow hp47 hp43 (by omega) e43)
  have hndp : ¬ p ∣ 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 :=
    ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (ndvd_195 hp (by omega))
      (ndvd_pow hp hp19 (by omega) e19)) (ndvd_pow hp hp23 (by omega) e23))
      (ndvd_pow hp hp43 (by omega) e43)) (ndvd_pow hp hp47 (by omega) e47)
  have hndq : ¬ q ∣ 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a :=
    ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_195 hq (by omega))
      (ndvd_pow hq hp19 (by omega) e19)) (ndvd_pow hq hp23 (by omega) e23))
      (ndvd_pow hq hp43 (by omega) e43)) (ndvd_pow hq hp47 (by omega) e47))
      (ndvd_pow hq hp (by omega) a)
  have hndr : ¬ r ∣ 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b :=
    ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr
      (ndvd_195 hr (by omega)) (ndvd_pow hr hp19 (by omega) e19)) (ndvd_pow hr hp23 (by omega) e23))
      (ndvd_pow hr hp43 (by omega) e43)) (ndvd_pow hr hp47 (by omega) e47))
      (ndvd_pow hr hp (by omega) a)) (ndvd_pow hr hq (by omega) b)
  rw [sig_mul_pow hr hndr c, sig_mul_pow hq hndq b, sig_mul_pow hp hndp a,
      sig_mul_pow hp47 hnd47 e47, sig_mul_pow hp43 hnd43 e43, sig_mul_pow hp23 hnd23 e23,
      sig_mul_pow hp19 hnd19 e19, sigma_195]

private lemma prime_ge_197 {p : ℕ} (hp : p.Prime) (h195 : 195 ≤ p) : 197 ≤ p := by
  by_contra h
  have hcases : p = 195 ∨ p = 196 := by omega
  rcases hcases with rfl | rfl <;> exact absurd hp (by norm_num)

private lemma prime_ge_211 {r : ℕ} (hr : r.Prime) (h201 : 201 ≤ r) : 211 ≤ r := by
  by_contra h
  have hlt : r ≤ 210 := by omega
  interval_cases r <;> exact absurd hr (by norm_num)

private lemma force_excess_30 {e19 e23 e43 e47 p a q b r c : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he43 : 1 ≤ e43) (he47 : 1 ≤ e47)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q) (hr_odd : Odd r)
    (hp197 : 197 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r) (hr211 : 211 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlt : 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hw : (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c).Weird)
    (hdef : ∀ d ∈ (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c).properDivisors, d.Deficient) :
    let n := 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c
    ∑ d ∈ n.divisors, d = 2 * n + 30 := by
  dsimp only
  obtain ⟨k19, rfl⟩ : ∃ k, e19 = k + 1 := ⟨e19 - 1, by omega⟩
  set n := 195 * 19 ^ (k19 + 1) * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have hn_pos : 0 < n := by positivity
  have hAb : 2 * n < ∑ d ∈ n.divisors, d := abundant_lt_sigma hw.1
  have hp19 : Nat.Prime 19 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp43 : Nat.Prime 43 := by norm_num
  have hp47 : Nat.Prime 47 := by norm_num
  have h19k_ge : 1 ≤ 19 ^ k19 := Nat.one_le_pow k19 19 (by norm_num)
  have h19_ge : 19 ≤ 19 ^ (k19 + 1) := by
    calc 19 = 19 ^ 1 := by norm_num
      _ ≤ 19 ^ (k19 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h23_ge : 23 ≤ 23 ^ e23 := by
    calc 23 = 23 ^ 1 := by norm_num
      _ ≤ 23 ^ e23 := Nat.pow_le_pow_right (by norm_num) he23
  have h43_ge : 43 ≤ 43 ^ e43 := by
    calc 43 = 43 ^ 1 := by norm_num
      _ ≤ 43 ^ e43 := Nat.pow_le_pow_right (by norm_num) he43
  have h47_ge : 47 ≤ 47 ^ e47 := by
    calc 47 = 47 ^ 1 := by norm_num
      _ ≤ 47 ^ e47 := Nat.pow_le_pow_right (by norm_num) he47
  have hpa_ge : p ≤ p ^ a := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hqb_ge : q ≤ q ^ b := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb
  have hrc_ge : r ≤ r ^ c := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc
  have hM0_le : 172219515 ≤ 195 * 19 ^ (k19 + 1) * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 := by
    have h1 := Nat.mul_le_mul_left 195 h19_ge
    have h2 := Nat.mul_le_mul h1 h23_ge
    have h3 := Nat.mul_le_mul h2 h43_ge
    have h4 := Nat.mul_le_mul h3 h47_ge
    exact le_trans (by norm_num) h4
  have hp_lt : p < 2 * 10 ^ 4 := by
    by_contra h
    have h1 := Nat.mul_le_mul hM0_le (le_trans (by omega : 2 * 10 ^ 4 ≤ p) hpa_ge)
    have h2 := Nat.mul_le_mul h1 (le_trans (by omega : 2 * 10 ^ 4 ≤ q) hqb_ge)
    have h3 : 172219515 * (2 * 10 ^ 4) * (2 * 10 ^ 4) * (2 * 10 ^ 4) ≤ n :=
      Nat.mul_le_mul h2 (le_trans (by omega : 2 * 10 ^ 4 ≤ r) hrc_ge)
    have hbig : 10 ^ 21 ≤ 172219515 * (2 * 10 ^ 4) * (2 * 10 ^ 4) * (2 * 10 ^ 4) := by norm_num
    exact absurd (le_trans hbig h3) (not_le_of_gt hlt)
  have hq_lt : q < 10 ^ 6 := by
    by_contra h
    have h1 := Nat.mul_le_mul hM0_le (le_trans hp197 hpa_ge)
    have h2 := Nat.mul_le_mul h1 (le_trans (by omega : 10 ^ 6 ≤ q) hqb_ge)
    have h3 : 172219515 * 197 * 10 ^ 6 * 10 ^ 6 ≤ n :=
      Nat.mul_le_mul h2 (le_trans (by omega : 10 ^ 6 ≤ r) hrc_ge)
    have hbig : 10 ^ 21 ≤ 172219515 * 197 * 10 ^ 6 * 10 ^ 6 := by norm_num
    exact absurd (le_trans hbig h3) (not_le_of_gt hlt)
  have hr_lt : r < 2 * 10 ^ 8 := by
    by_contra h
    have h1 := Nat.mul_le_mul hM0_le (le_trans hp197 hpa_ge)
    have h2 := Nat.mul_le_mul h1 (le_trans (by omega : 199 ≤ q) hqb_ge)
    have h3 : 172219515 * 197 * 199 * (2 * 10 ^ 8) ≤ n :=
      Nat.mul_le_mul h2 (le_trans (by omega : 2 * 10 ^ 8 ≤ r) hrc_ge)
    have hbig : 10 ^ 21 ≤ 172219515 * 197 * 199 * (2 * 10 ^ 8) := by norm_num
    exact absurd (le_trans hbig h3) (not_le_of_gt hlt)
  -- Lift GoodCov50 from 195 * 19^(k19+1) through 23^e23, 43^e43, 47^e47, p^a, q^b, r^c
  have hcov1 : GoodCov50 (195 * 19 ^ (k19 + 1)).divisors (2965 * 19 ^ k19) :=
    base195_pow19_goodCov k19
  have hU1_ge : 2965 ≤ 2965 * 19 ^ k19 := by nlinarith
  have hnd23 : ¬ 23 ∣ 195 * 19 ^ (k19 + 1) :=
    ndvd_mul2 hp23 (by norm_num) (ndvd_pow hp23 hp19 (by omega) (k19 + 1))
  have hcov2 : GoodCov50 (195 * 19 ^ (k19 + 1) * 23 ^ e23).divisors (2965 * 19 ^ k19 * 23 ^ e23) :=
    goodCov50_mul_prime_pow (by positivity) hp23 hnd23 hcov1 (le_trans (by norm_num) hU1_ge) e23
  have hU2_ge : 2965 * 23 ≤ 2965 * 19 ^ k19 * 23 ^ e23 := Nat.mul_le_mul hU1_ge h23_ge
  have hnd43 : ¬ 43 ∣ 195 * 19 ^ (k19 + 1) * 23 ^ e23 :=
    ndvd_mul2 hp43 (ndvd_mul2 hp43 (by norm_num) (ndvd_pow hp43 hp19 (by omega) (k19 + 1)))
      (ndvd_pow hp43 hp23 (by omega) e23)
  have hcov3 : GoodCov50 (195 * 19 ^ (k19 + 1) * 23 ^ e23 * 43 ^ e43).divisors
      (2965 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43) :=
    goodCov50_mul_prime_pow (by positivity) hp43 hnd43 hcov2 (le_trans (by norm_num) hU2_ge) e43
  have hU3_ge : 2965 * 23 * 43 ≤ 2965 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 := Nat.mul_le_mul hU2_ge h43_ge
  have hnd47 : ¬ 47 ∣ 195 * 19 ^ (k19 + 1) * 23 ^ e23 * 43 ^ e43 :=
    ndvd_mul2 hp47 (ndvd_mul2 hp47 (ndvd_mul2 hp47 (by norm_num) (ndvd_pow hp47 hp19 (by omega) (k19 + 1)))
      (ndvd_pow hp47 hp23 (by omega) e23)) (ndvd_pow hp47 hp43 (by omega) e43)
  have hcov4 : GoodCov50 (195 * 19 ^ (k19 + 1) * 23 ^ e23 * 43 ^ e43 * 47 ^ e47).divisors
      (2965 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) :=
    goodCov50_mul_prime_pow (by positivity) hp47 hnd47 hcov3 (le_trans (by norm_num) hU3_ge) e47
  have hU4_ge : 2965 * 23 * 43 * 47 ≤ 2965 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 :=
    Nat.mul_le_mul hU3_ge h47_ge
  have hndp : ¬ p ∣ 195 * 19 ^ (k19 + 1) * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 :=
    ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (ndvd_195 hp (by omega))
      (ndvd_pow hp hp19 (by omega) (k19 + 1))) (ndvd_pow hp hp23 (by omega) e23))
      (ndvd_pow hp hp43 (by omega) e43)) (ndvd_pow hp hp47 (by omega) e47)
  have hstep_p : 51 * p + 49 ≤ 2965 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 :=
    le_trans (by omega : 51 * p + 49 ≤ 51 * (2 * 10 ^ 4) + 49) (le_trans (by norm_num) hU4_ge)
  have hcov5 : GoodCov50 (195 * 19 ^ (k19 + 1) * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a).divisors
      (2965 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a) :=
    goodCov50_mul_prime_pow (by positivity) hp hndp hcov4 hstep_p a
  have hU5_ge : 2965 * 23 * 43 * 47 * 197 ≤
      2965 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a :=
    Nat.mul_le_mul hU4_ge (le_trans hp197 hpa_ge)
  have hndq : ¬ q ∣ 195 * 19 ^ (k19 + 1) * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a :=
    ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_195 hq (by omega))
      (ndvd_pow hq hp19 (by omega) (k19 + 1))) (ndvd_pow hq hp23 (by omega) e23))
      (ndvd_pow hq hp43 (by omega) e43)) (ndvd_pow hq hp47 (by omega) e47))
      (ndvd_pow hq hp (by omega) a)
  have hstep_q : 51 * q + 49 ≤ 2965 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a :=
    le_trans (by omega : 51 * q + 49 ≤ 51 * 10 ^ 6 + 49) (le_trans (by norm_num) hU5_ge)
  have hcov6 : GoodCov50 (195 * 19 ^ (k19 + 1) * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b).divisors
      (2965 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b) :=
    goodCov50_mul_prime_pow (by positivity) hq hndq hcov5 hstep_q b
  have hU6_ge : 2965 * 23 * 43 * 47 * 197 * 199 ≤
      2965 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b :=
    Nat.mul_le_mul hU5_ge (le_trans (by omega : 199 ≤ q) hqb_ge)
  have hndr : ¬ r ∣ 195 * 19 ^ (k19 + 1) * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b :=
    ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr
      (ndvd_195 hr (by omega)) (ndvd_pow hr hp19 (by omega) (k19 + 1))) (ndvd_pow hr hp23 (by omega) e23))
      (ndvd_pow hr hp43 (by omega) e43)) (ndvd_pow hr hp47 (by omega) e47))
      (ndvd_pow hr hp (by omega) a)) (ndvd_pow hr hq (by omega) b)
  have hstep_r : 51 * r + 49 ≤ 2965 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b :=
    le_trans (by omega : 51 * r + 49 ≤ 51 * (2 * 10 ^ 8) + 49) (le_trans (by norm_num) hU6_ge)
  set U := 2965 * 19 ^ k19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c
  have hcovn : GoodCov50 n.divisors U :=
    goodCov50_mul_prime_pow (by positivity) hr hndr hcov6 hstep_r c
  have hUn : 3705 * U = 2965 * n := by
    dsimp only [U, n]; rw [pow_succ]; ring
  -- Bound E = σ(n) - 2n via deficiency of m = n / r^c
  set m := 195 * 19 ^ (k19 + 1) * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b
  have hm_pos : 0 < m := by positivity
  have hm_lt : m < n := by
    have hrc_gt : 1 < r ^ c := by omega
    change m < m * r ^ c
    nlinarith
  have hm_def : ∑ d ∈ m.divisors, d < 2 * m := def_lt_sigma hdef ⟨r ^ c, rfl⟩ hm_lt
  have hsig_split : ∑ d ∈ n.divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE r c :=
    sig_mul_pow hr hndr c
  have hr_bound : sigmaPE r c * (r - 1) < r * r ^ c := sigmaPE_mul_sub_lt (by omega) c
  have hsig_ub : (∑ d ∈ n.divisors, d) * (r - 1) < 2 * n * r := by
    rw [hsig_split]
    calc (∑ d ∈ m.divisors, d) * sigmaPE r c * (r - 1)
        = (∑ d ∈ m.divisors, d) * (sigmaPE r c * (r - 1)) := by ring
      _ ≤ (2 * m) * (sigmaPE r c * (r - 1)) := Nat.mul_le_mul_right _ (le_of_lt hm_def)
      _ < (2 * m) * (r * r ^ c) := Nat.mul_lt_mul_of_pos_left hr_bound (by omega)
      _ = 2 * n * r := by dsimp only [m, n]; ring
  set E := (∑ d ∈ n.divisors, d) - 2 * n
  have hE_bound : E * (r - 1) < 2 * n := by
    have h1 : (2 * n + E) * (r - 1) < 2 * n * r := by
      have : 2 * n + E = ∑ d ∈ n.divisors, d := by omega
      rw [this]; exact hsig_ub
    have h2 : (2 * n + E) * (r - 1) + 2 * n = 2 * n * r + E * (r - 1) := by
      zify [show 1 ≤ r by omega]; ring
    linarith
  have hE_210 : E * 210 < 2 * n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left E (by omega)) hE_bound
  have hE_lt_n : E < n := by linarith
  have hE_le_U : E ≤ U := by linarith
  have hnot_hasSum : ¬ HasSum n.divisors E := by
    intro ⟨T, hTdiv, hTsum⟩
    have hTprop : T ⊆ n.properDivisors := by
      intro x hx
      have hxd := hTdiv hx
      have hne : x ≠ n := by
        intro hxn
        subst hxn
        have hle : n ≤ ∑ d ∈ T, d :=
          Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hx
        omega
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.dvd_of_mem_divisors hxd, lt_of_le_of_ne (Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_divisors hxd)) hne⟩
    exact hw.2 (pseudoperfect_of_complement hn_pos hAb hTprop hTsum)
  have hE_lt_50 : E < 50 := by
    by_contra hge
    exact hnot_hasSum (hcovn E (by omega) hE_le_U)
  -- 3705.divisors ⊆ n.divisors and 23 ∈ n.divisors
  have h3705_n : (3705 : ℕ) ∣ n := by
    have h1 : (3705 : ℕ) ∣ 195 * 19 ^ (k19 + 1) := by
      rw [show (3705 : ℕ) = 195 * 19 ^ 1 by norm_num]
      exact mul_dvd_mul_left 195 (pow_dvd_pow 19 (by omega))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _) _) _) _
  have h3705_sub_n : (3705 : ℕ).divisors ⊆ n.divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hx) h3705_n, hn_pos.ne'⟩
  have h23_mem : 23 ∈ n.divisors := by
    have h23_dvd : (23 : ℕ) ∣ n := by
      have h1 : (23 : ℕ) ∣ 23 ^ e23 := dvd_pow_self 23 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _) _) _) _) _
    exact Nat.mem_divisors.mpr ⟨h23_dvd, hn_pos.ne'⟩
  have h3_mem : 3 ∈ n.divisors := h3705_sub_n (by decide)
  have h5_mem : 5 ∈ n.divisors := h3705_sub_n (by decide)
  have h15_mem : 15 ∈ n.divisors := h3705_sub_n (by decide)
  have hne26 : E ≠ 26 := by
    intro h26
    apply hnot_hasSum
    refine ⟨{3, 23}, ?_, by rw [h26]; decide⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hne46 : E ≠ 46 := by
    intro h46
    apply hnot_hasSum
    refine ⟨{3, 5, 15, 23}, ?_, by rw [h46]; decide⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  -- 12 ∣ 336 ∣ σ(n), 3 ∣ n, Odd n => E % 4 = 2 and E % 3 = 0 => E % 12 = 6 => E = 30!
  have hsig_eq := sig_n_formula (e19 := k19 + 1) (e23 := e23) (e43 := e43) (e47 := e47)
    (a := a) (b := b) (c := c) hp hq hr hp197 hqlt hrlt
  have h12_dvd_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
    change 12 ∣ ∑ d ∈ (195 * 19 ^ (k19 + 1) * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c).divisors, d
    rw [hsig_eq]
    have h1 : (12 : ℕ) ∣ 336 := by norm_num
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _) _) _) _) _
  have h3_dvd_n : 3 ∣ n := dvd_trans (by norm_num : (3 : ℕ) ∣ 3705) h3705_n
  have hn_odd : Odd n := by
    have h1 : Odd (195 : ℕ) := by decide
    have h2 : Odd (19 ^ (k19 + 1)) := (by decide : Odd (19 : ℕ)).pow
    have h3 : Odd (23 ^ e23) := (by decide : Odd (23 : ℕ)).pow
    have h4 : Odd (43 ^ e43) := (by decide : Odd (43 : ℕ)).pow
    have h5 : Odd (47 ^ e47) := (by decide : Odd (47 : ℕ)).pow
    exact ((((((h1.mul h2).mul h3).mul h4).mul h5).mul hp_odd.pow).mul hq_odd.pow).mul hr_odd.pow
  have hE_eq : ∑ d ∈ n.divisors, d = 2 * n + E := (Nat.add_sub_of_le (le_of_lt hAb)).symm
  have hE_mod12 : E % 12 = 6 := by
    rcases h12_dvd_sig with ⟨ks, hks⟩
    rcases h3_dvd_n with ⟨k3, hk3⟩
    rcases hn_odd with ⟨ko, hko⟩
    rw [hks] at hE_eq
    have h1 : 3 * k3 = 2 * ko + 1 := by rw [← hk3, hko]
    have h2 : 12 * ks = 2 * (3 * k3) + E := by rw [← hk3]; exact hE_eq
    clear * - h1 h2
    omega
  have hE_30 : E = 30 := by
    by_contra h30
    have h2 : E ≠ 2 := by clear * - hE_mod12; omega
    have h7 : E ≠ 7 := by clear * - hE_mod12; omega
    have h10 : E ≠ 10 := by clear * - hE_mod12; omega
    have h11 : E ≠ 11 := by clear * - hE_mod12; omega
    have h12 : E ≠ 12 := by clear * - hE_mod12; omega
    have h49 : E ≠ 49 := by clear * - hE_mod12; omega
    rcases base3705_hasSum (by clear * - hE_lt_50; omega) h2 h7 h10 h11 h12 hne26 h30 hne46 h49 with ⟨S, hSsub, hSsum⟩
    exact hnot_hasSum ⟨S, Finset.Subset.trans hSsub h3705_sub_n, hSsum⟩
  rw [hE_eq, hE_30]

/- ### 4. Universal `p ≤ 545`, `q ≤ 5117` bounds and generic AM-GM inequality -/

private lemma univ_prefix_ub (e19 e23 e43 e47 : ℕ) :
    336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 * 19305 <
      38399 * (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) := by
  have h19 : sigmaPE 19 e19 * 18 < 19 * 19 ^ e19 := sigmaPE_mul_sub_lt (by norm_num) e19
  have h23 : sigmaPE 23 e23 * 22 < 23 * 23 ^ e23 := sigmaPE_mul_sub_lt (by norm_num) e23
  have h43 : sigmaPE 43 e43 * 42 < 43 * 43 ^ e43 := sigmaPE_mul_sub_lt (by norm_num) e43
  have h47 : sigmaPE 47 e47 * 46 < 47 * 47 ^ e47 := sigmaPE_mul_sub_lt (by norm_num) e47
  have hmul :
      (sigmaPE 19 e19 * 18) * (sigmaPE 23 e23 * 22) * (sigmaPE 43 e43 * 42) * (sigmaPE 47 e47 * 46) <
      (19 * 19 ^ e19) * (23 * 23 ^ e23) * (43 * 43 ^ e43) * (47 * 47 ^ e47) :=
    Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h19 (le_of_lt h23) (by positivity))
      (le_of_lt h43) (by positivity)) (le_of_lt h47) (by positivity)
  have h336 := Nat.mul_lt_mul_of_pos_left hmul (by norm_num : 0 < 336 * 195)
  have hscaled : (336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 * 19305) * 7728 <
      (38399 * (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47)) * 7728 := by
    have hL : (336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 * 19305) * 7728 =
        (336 * 195) * ((sigmaPE 19 e19 * 18) * (sigmaPE 23 e23 * 22) * (sigmaPE 43 e43 * 42) * (sigmaPE 47 e47 * 46)) := by ring
    have hR : (38399 * (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47)) * 7728 =
        (336 * 195) * ((19 * 19 ^ e19) * (23 * 23 ^ e23) * (43 * 43 ^ e43) * (47 * 47 ^ e47)) := by ring
    rw [hL, hR]; exact h336
  exact Nat.lt_of_mul_lt_mul_right hscaled

private lemma sigmaPE_lt_frac {p x : ℕ} (hp : 2 ≤ p) (hxp : x ≤ p) (hx : 2 ≤ x) (e : ℕ) :
    sigmaPE p e * (x - 1) < x * p ^ e := by
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp e
  have h2 : p * (x - 1) ≤ x * (p - 1) := by
    zify [show 1 ≤ x by omega, show 1 ≤ p by omega]; nlinarith
  have h3 : sigmaPE p e * (x - 1) * (p - 1) < x * p ^ e * (p - 1) := by
    calc sigmaPE p e * (x - 1) * (p - 1)
        = (sigmaPE p e * (p - 1)) * (x - 1) := by ring
      _ < (p * p ^ e) * (x - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = (p * (x - 1)) * p ^ e := by ring
      _ ≤ (x * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h2
      _ = x * p ^ e * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma univ_p_q_bounds {e19 e23 e43 e47 p a q b r c : ℕ}
    (hp_odd : Odd p) (hq_odd : Odd q)
    (hp197 : 197 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hab : 2 * (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c) <
      336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
        sigmaPE p a * sigmaPE q b * sigmaPE r c) :
    p ≤ 545 ∧ q ≤ 5117 := by
  set M := 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47
  set S := 336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47
  have hM_pos : 0 < M := by positivity
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hr_pos : 0 < r := by omega
  have hpref : S * 19305 < 38399 * M := univ_prefix_ub e19 e23 e43 e47
  have hmul_pos : 0 < M * p ^ a * q ^ b * r ^ c := by positivity
  -- Bound on p:
  have hp_le : p ≤ 545 := by
    have hp1 : sigmaPE p a * (p - 1) < p * p ^ a := sigmaPE_mul_sub_lt (by omega) a
    have hq1 : sigmaPE q b * (p + 1) < (p + 2) * q ^ b :=
      sigmaPE_lt_frac (x := p + 2) (by omega) hqlt (by omega) b
    have hr1 : sigmaPE r c * (p + 3) < (p + 4) * r ^ c :=
      sigmaPE_lt_frac (x := p + 4) (by omega) (by omega) (by omega) c
    have hpm1 : 0 < p - 1 := by omega
    have hprod :
        2 * 19305 * (p - 1) * (p + 1) * (p + 3) * (M * p ^ a * q ^ b * r ^ c) <
        38399 * p * (p + 2) * (p + 4) * (M * p ^ a * q ^ b * r ^ c) := by
      have hL : 2 * 19305 * (p - 1) * (p + 1) * (p + 3) * (M * p ^ a * q ^ b * r ^ c) =
          (2 * (M * p ^ a * q ^ b * r ^ c)) * (19305 * ((p - 1) * (p + 1) * (p + 3))) := by ring
      have h1 : (2 * (M * p ^ a * q ^ b * r ^ c)) * (19305 * ((p - 1) * (p + 1) * (p + 3))) <
          (S * sigmaPE p a * sigmaPE q b * sigmaPE r c) * (19305 * ((p - 1) * (p + 1) * (p + 3))) :=
        Nat.mul_lt_mul_of_pos_right hab (by positivity)
      have h2 : (S * sigmaPE p a * sigmaPE q b * sigmaPE r c) * (19305 * ((p - 1) * (p + 1) * (p + 3))) =
          (S * 19305) * (sigmaPE p a * (p - 1)) * (sigmaPE q b * (p + 1)) * (sigmaPE r c * (p + 3)) := by ring
      have h3 : (S * 19305) * (sigmaPE p a * (p - 1)) * (sigmaPE q b * (p + 1)) * (sigmaPE r c * (p + 3)) <
          (38399 * M) * (p * p ^ a) * ((p + 2) * q ^ b) * ((p + 4) * r ^ c) :=
        Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hpref (le_of_lt hp1) (by positivity))
          (le_of_lt hq1) (by positivity)) (le_of_lt hr1) (by positivity)
      have hR : (38399 * M) * (p * p ^ a) * ((p + 2) * q ^ b) * ((p + 4) * r ^ c) =
          38399 * p * (p + 2) * (p + 4) * (M * p ^ a * q ^ b * r ^ c) := by ring
      linarith
    have hineq : 2 * 19305 * (p - 1) * (p + 1) * (p + 3) < 38399 * p * (p + 2) * (p + 4) :=
      Nat.lt_of_mul_lt_mul_right hprod
    by_contra h
    have hge : 547 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hid : 2 * 19305 * (547 + k - 1) * (547 + k + 1) * (547 + k + 3) =
        38399 * (547 + k) * (547 + k + 2) * (547 + k + 4) +
        (65955753 + 63720479 * k + 231687 * k ^ 2 + 211 * k ^ 3) := by
      have : 547 + k - 1 = 546 + k := by omega
      rw [this]; ring
    have hle : 38399 * (547 + k) * (547 + k + 2) * (547 + k + 4) ≤
        2 * 19305 * (547 + k - 1) * (547 + k + 1) * (547 + k + 3) := by
      rw [hid]; exact Nat.le_add_right _ _
    exact absurd hle (not_le_of_gt hineq)
  -- Bound on q:
  have hq_le : q ≤ 5117 := by
    have hqm1 : 0 < q - 1 := by omega
    have hp1 : sigmaPE p a * 196 < 197 * p ^ a := sigmaPE_lt_frac (x := 197) (by omega) hp197 (by norm_num) a
    have hq1 : sigmaPE q b * (q - 1) < q * q ^ b := sigmaPE_mul_sub_lt (by omega) b
    have hr1 : sigmaPE r c * (q + 1) < (q + 2) * r ^ c :=
      sigmaPE_lt_frac (x := q + 2) (by omega) hrlt (by omega) c
    have hprod :
        2 * 19305 * 196 * (q - 1) * (q + 1) * (M * p ^ a * q ^ b * r ^ c) <
        38399 * 197 * q * (q + 2) * (M * p ^ a * q ^ b * r ^ c) := by
      have hL : 2 * 19305 * 196 * (q - 1) * (q + 1) * (M * p ^ a * q ^ b * r ^ c) =
          (2 * (M * p ^ a * q ^ b * r ^ c)) * (19305 * (196 * (q - 1) * (q + 1))) := by ring
      have h1 : (2 * (M * p ^ a * q ^ b * r ^ c)) * (19305 * (196 * (q - 1) * (q + 1))) <
          (S * sigmaPE p a * sigmaPE q b * sigmaPE r c) * (19305 * (196 * (q - 1) * (q + 1))) :=
        Nat.mul_lt_mul_of_pos_right hab (by positivity)
      have h2 : (S * sigmaPE p a * sigmaPE q b * sigmaPE r c) * (19305 * (196 * (q - 1) * (q + 1))) =
          (S * 19305) * (sigmaPE p a * 196) * (sigmaPE q b * (q - 1)) * (sigmaPE r c * (q + 1)) := by ring
      have h3 : (S * 19305) * (sigmaPE p a * 196) * (sigmaPE q b * (q - 1)) * (sigmaPE r c * (q + 1)) <
          (38399 * M) * (197 * p ^ a) * (q * q ^ b) * ((q + 2) * r ^ c) :=
        Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hpref (le_of_lt hp1) (by positivity))
          (le_of_lt hq1) (by positivity)) (le_of_lt hr1) (by positivity)
      have hR : (38399 * M) * (197 * p ^ a) * (q * q ^ b) * ((q + 2) * r ^ c) =
          38399 * 197 * q * (q + 2) * (M * p ^ a * q ^ b * r ^ c) := by ring
      linarith
    have hineq : 2 * 19305 * 196 * (q - 1) * (q + 1) < 38399 * 197 * q * (q + 2) :=
      Nat.lt_of_mul_lt_mul_right hprod
    by_contra h
    have hge : 5119 ≤ q := by rcases hq_odd with ⟨k, rfl⟩; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hid : 2 * 19305 * 196 * (5119 + k - 1) * (5119 + k + 1) =
        38399 * 197 * (5119 + k) * (5119 + k + 2) +
        (31731003 + 15144560 * k + 2957 * k ^ 2) := by
      have : 5119 + k - 1 = 5118 + k := by omega
      rw [this]; ring
    have hle : 38399 * 197 * (5119 + k) * (5119 + k + 2) ≤
        2 * 19305 * 196 * (5119 + k - 1) * (5119 + k + 1) := by
      rw [hid]; exact Nat.le_add_right _ _
    exact absurd hle (not_le_of_gt hineq)
  exact ⟨hp_le, hq_le⟩

private lemma amgm_generic {Mp Sp p a q b r c : ℕ}
    (hp197 : 197 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hSp_lt : Sp < Mp)
    (hdef : Sp * sigmaPE p a * sigmaPE q b < Mp * p ^ a * q ^ b)
    (hlt : 3 * Mp * p ^ a * q ^ b * r ^ c < 10 ^ 21) :
    (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ (2 * (a + b + c - 3)) < (Mp - Sp) ^ 6 * (10 ^ 21) ^ 2 := by
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hpa := sigmaPE_ge_mul_add_one p a ha
  have hqb := sigmaPE_ge_mul_add_one q b hb
  have hpa_eq : p ^ a = p ^ (a - 1) * p := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
  have hqb_eq : q ^ b = q ^ (b - 1) * q := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
  have hrc_eq : r ^ c = r ^ (c - 1) * r := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ]
  have hdef1 : Sp * (p + 1) * (q + 1) < Mp * p * q := by
    have hle : Sp * (p + 1) * (q + 1) * (p ^ (a - 1) * q ^ (b - 1)) ≤ Sp * sigmaPE p a * sigmaPE q b := by
      have : Sp * (p + 1) * (q + 1) * (p ^ (a - 1) * q ^ (b - 1)) =
          Sp * (p ^ (a - 1) * (p + 1)) * (q ^ (b - 1) * (q + 1)) := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left Sp hpa) hqb
    have hlt' : Sp * (p + 1) * (q + 1) * (p ^ (a - 1) * q ^ (b - 1)) <
        Mp * p * q * (p ^ (a - 1) * q ^ (b - 1)) := by
      have : Mp * p * q * (p ^ (a - 1) * q ^ (b - 1)) = Mp * p ^ a * q ^ b := by
        rw [hpa_eq, hqb_eq]; ring
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt'
  set Dp := Mp - Sp
  have hDp_sum : Dp + Sp = Mp := by omega
  have h1 : Sp * (p + q) < Dp * (p * q) := by
    have : (Dp + Sp) * p * q = Dp * (p * q) + Sp * (p * q) := by ring
    rw [← hDp_sum] at hdef1
    nlinarith
  have h2 : (Sp * (p + q)) ^ 2 < (Dp * (p * q)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
  have hamgm : 4 * (p * q) ≤ (p + q) ^ 2 := by
    have : (p + q : ℤ) ^ 2 - 4 * (p * q : ℤ) = ((p : ℤ) - q) ^ 2 := by ring
    have hnn : (0 : ℤ) ≤ ((p : ℤ) - q) ^ 2 := sq_nonneg _
    zify; linarith
  have hsq : 4 * Sp ^ 2 * (p * q) ≤ (Sp * (p + q)) ^ 2 := by
    have : (Sp * (p + q)) ^ 2 = Sp ^ 2 * (p + q) ^ 2 := by ring
    rw [this]; have := Nat.mul_le_mul_left (Sp ^ 2) hamgm; linarith
  have hlt2 : 4 * Sp ^ 2 * (p * q) < (Dp ^ 2 * (p * q)) * (p * q) := by
    have : (Dp * (p * q)) ^ 2 = (Dp ^ 2 * (p * q)) * (p * q) := by ring
    omega
  have hpq_bound : 4 * Sp ^ 2 < Dp ^ 2 * (p * q) := Nat.lt_of_mul_lt_mul_right hlt2
  have hr2_bound : 4 * Sp ^ 2 < Dp ^ 2 * (r * r) :=
    lt_of_lt_of_le hpq_bound (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
  have hDp_pos : 0 < Dp := by omega
  have hr_pos : 0 < r := by omega
  have hcube : (4 * Sp ^ 2) ^ 3 < (Dp ^ 2 * (p * q)) ^ 2 * (Dp ^ 2 * (r * r)) := by
    have h2' : (4 * Sp ^ 2) ^ 2 < (Dp ^ 2 * (p * q)) ^ 2 := Nat.pow_lt_pow_left hpq_bound (by norm_num)
    have h3' : (4 * Sp ^ 2) ^ 2 * (4 * Sp ^ 2) < (Dp ^ 2 * (p * q)) ^ 2 * (Dp ^ 2 * (r * r)) :=
      Nat.mul_lt_mul_of_lt_of_le h2' (le_of_lt hr2_bound) (by positivity)
    simpa [pow_succ] using h3'
  have hcube_rw : 64 * Sp ^ 6 < Dp ^ 6 * (p * q * r) ^ 2 := by
    have hL : (4 * Sp ^ 2) ^ 3 = 64 * Sp ^ 6 := by ring
    have hR : (Dp ^ 2 * (p * q)) ^ 2 * (Dp ^ 2 * (r * r)) = Dp ^ 6 * (p * q * r) ^ 2 := by ring
    rw [← hL, ← hR]; exact hcube
  have hextra : 197 ^ (a + b + c - 3) ≤ p ^ (a - 1) * q ^ (b - 1) * r ^ (c - 1) := by
    have h1' : 197 ^ (a - 1) ≤ p ^ (a - 1) := Nat.pow_le_pow_left hp197 (a - 1)
    have h2' : 197 ^ (b - 1) ≤ q ^ (b - 1) := Nat.pow_le_pow_left (by omega) (b - 1)
    have h3' : 197 ^ (c - 1) ≤ r ^ (c - 1) := Nat.pow_le_pow_left (by omega) (c - 1)
    have hsum : a + b + c - 3 = (a - 1) + (b - 1) + (c - 1) := by omega
    rw [hsum, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul h1' h2') h3'
  have hn_ge : 3 * Mp * (p * q * r) * 197 ^ (a + b + c - 3) ≤ 3 * Mp * p ^ a * q ^ b * r ^ c := by
    have heq : 3 * Mp * p ^ a * q ^ b * r ^ c =
        (3 * Mp * (p * q * r)) * (p ^ (a - 1) * q ^ (b - 1) * r ^ (c - 1)) := by
      rw [hpa_eq, hqb_eq, hrc_eq]; ring
    rw [heq]; exact Nat.mul_le_mul_left _ hextra
  have hn_sq : (3 * Mp * (p * q * r) * 197 ^ (a + b + c - 3)) ^ 2 < (10 ^ 21) ^ 2 :=
    Nat.pow_lt_pow_left (lt_of_le_of_lt hn_ge hlt) (by norm_num)
  have hMp_pos : 0 < Mp := by omega
  have hstep1 : (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ (2 * (a + b + c - 3)) <
      Dp ^ 6 * (3 * Mp * (p * q * r) * 197 ^ (a + b + c - 3)) ^ 2 := by
    have hmul := Nat.mul_lt_mul_of_pos_left hcube_rw
      (show 0 < (3 * Mp) ^ 2 * 197 ^ (2 * (a + b + c - 3)) by positivity)
    have hL : (3 * Mp) ^ 2 * 197 ^ (2 * (a + b + c - 3)) * (64 * Sp ^ 6) =
        (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ (2 * (a + b + c - 3)) := by ring
    have hR : (3 * Mp) ^ 2 * 197 ^ (2 * (a + b + c - 3)) * (Dp ^ 6 * (p * q * r) ^ 2) =
        Dp ^ 6 * (3 * Mp * (p * q * r) * 197 ^ (a + b + c - 3)) ^ 2 := by
      rw [mul_comm 2 (a + b + c - 3), pow_mul]; ring
    rw [← hL, ← hR]; exact hmul
  have hstep2 : Dp ^ 6 * (3 * Mp * (p * q * r) * 197 ^ (a + b + c - 3)) ^ 2 < Dp ^ 6 * (10 ^ 21) ^ 2 :=
    Nat.mul_lt_mul_of_pos_left hn_sq (by positivity)
  exact lt_trans hstep1 hstep2

/- ### 5. Linear-witness prime cover certificates for `gp1`, `gp2`, `gp3` in `[197, 5117]` -/

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isSorted (b :: rest)

private lemma isSorted_head_le {a : ℕ} {rest : List ℕ}
    (hs : isSorted (a :: rest) = true) : ∀ x ∈ rest, a ≤ x := by
  induction rest generalizing a with
  | nil => intro x hx; cases hx
  | cons b tl ih =>
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact hs.1
    · exact le_trans hs.1 (ih hs.2 x htl)

private lemma isSorted_tail {a : ℕ} {rest : List ℕ}
    (hs : isSorted (a :: rest) = true) : isSorted rest = true := by
  cases rest with
  | nil => rfl
  | cons b tl =>
    simp only [isSorted, Bool.and_eq_true] at hs
    exact hs.2

private def goodF (e n : ℕ) : Bool :=
  let s := sigmaPE n e
  s % 13 != 0 && s % 19 != 0 && s % 23 != 0 && s % 43 != 0 && s % 47 != 0

private lemma goodF_of_eq {e n A B : ℕ}
    (h13 : 13 ∣ B) (h19 : 19 ∣ B) (h23 : 23 ∣ B) (h43 : 43 ∣ B) (h47 : 47 ∣ B)
    (heq : A = B + 5) (hdvd : sigmaPE n e ∣ A) : goodF e n = true := by
  have hnd : ∀ d, d ∣ B → ¬ d ∣ 5 → ¬ d ∣ sigmaPE n e := fun d hdB hnd5 hd => by
    have hdA : d ∣ A := dvd_trans hd hdvd
    rw [heq] at hdA
    exact hnd5 ((Nat.dvd_add_right hdB).mp hdA)
  unfold goodF
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro h; exact hnd 13 h13 (by decide) (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact hnd 19 h19 (by decide) (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact hnd 23 h23 (by decide) (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact hnd 43 h43 (by decide) (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact hnd 47 h47 (by decide) (Nat.dvd_of_mod_eq_zero h)

private def checkFiltPrimeCover (filt : ℕ → Bool) : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | n, w :: ws, ps =>
    if w == 0 then
      match ps with
      | p :: ps' => p == n && checkFiltPrimeCover filt (n + 2) ws ps'
      | [] => false
    else if w == 1 then
      !(filt n) && checkFiltPrimeCover filt (n + 2) ws ps
    else
      decide (1 < w ∧ w < n ∧ n % w == 0) && checkFiltPrimeCover filt (n + 2) ws ps
  | _, [], _ :: _ => false

private lemma checkFiltPrimeCover_sound {filt : ℕ → Bool} {lo : ℕ} {ws ps : List ℕ}
    (hcov : checkFiltPrimeCover filt lo ws ps = true)
    {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hf : filt p = true) (hlo_odd : lo % 2 = 1)
    (hge : lo ≤ p) (hlt : p < lo + 2 * ws.length) : p ∈ ps := by
  induction ws generalizing lo ps with
  | nil => simp at hlt; omega
  | cons w ws ih =>
    simp only [List.length_cons] at hlt
    by_cases hp_eq : p = lo
    · rw [hp_eq] at hp hf
      unfold checkFiltPrimeCover at hcov
      split_ifs at hcov with hw0 hw1
      · cases ps with
        | nil => simp at hcov
        | cons q ps' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcov
          rw [hp_eq, ← hcov.1]; exact List.mem_cons_self
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcov
        rw [hf] at hcov; cases hcov.1
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcov
        rcases hcov.1 with ⟨hgt1, hlt_lo, hmod⟩
        have hdvd : w ∣ lo := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd w hdvd with h1 | hself <;> omega
    · have hge' : lo + 2 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
      have hlo_odd' : (lo + 2) % 2 = 1 := by omega
      have hlt' : p < (lo + 2) + 2 * ws.length := by omega
      unfold checkFiltPrimeCover at hcov
      split_ifs at hcov with hw0 hw1
      · cases ps with
        | nil => simp at hcov
        | cons q ps' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcov
          exact List.mem_cons_of_mem q (ih hcov.2 hlo_odd' hge' hlt')
      · simp only [Bool.and_eq_true] at hcov
        exact ih hcov.2 hlo_odd' hge' hlt'
      · simp only [Bool.and_eq_true] at hcov
        exact ih hcov.2 hlo_odd' hge' hlt'

private def gp1 : List ℕ :=
[
  197, 199, 211, 223, 239, 241, 251, 263, 269, 271, 277, 283, 293, 307, 313, 317, 331, 347,
  349, 353, 359, 373, 383, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 577, 587, 593, 599, 613, 617, 619,
  631, 641, 647, 653, 659, 661, 673, 677, 691, 709, 719, 733, 739, 743, 757, 761, 769, 787,
  809, 811, 821, 823, 829, 839, 853, 863, 877, 881, 887, 907, 929, 937, 941, 947, 953, 967,
  971, 977, 983, 991, 997, 1009, 1019, 1021, 1049, 1051, 1061, 1069, 1087, 1093, 1097, 1109, 1123, 1129,
  1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
  1283, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1373, 1381, 1399, 1423, 1427, 1433, 1439, 1447, 1451,
  1453, 1459, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1567, 1571, 1579, 1583, 1601,
  1607, 1613, 1619, 1621, 1627, 1657, 1667, 1669, 1693, 1697, 1699, 1721, 1723, 1733, 1753, 1759, 1777, 1783,
  1787, 1789, 1801, 1811, 1831, 1847, 1867, 1873, 1877, 1889, 1901, 1907, 1913, 1933, 1951, 1979, 1987, 1993,
  1997, 1999, 2003, 2011, 2017, 2029, 2039, 2081, 2083, 2087, 2099, 2111, 2113, 2129, 2137, 2141, 2143, 2153,
  2179, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2293, 2297, 2309, 2311, 2333, 2341, 2347,
  2351, 2357, 2371, 2377, 2381, 2383, 2389, 2399, 2411, 2423, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2531,
  2539, 2543, 2549, 2551, 2557, 2591, 2593, 2609, 2617, 2633, 2647, 2657, 2663, 2671, 2683, 2687, 2689, 2693,
  2699, 2707, 2711, 2719, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2843, 2857, 2861,
  2879, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2969, 2971, 2999, 3011, 3019, 3023, 3037, 3049, 3061, 3079,
  3083, 3089, 3109, 3121, 3137, 3163, 3167, 3169, 3187, 3203, 3209, 3217, 3221, 3251, 3253, 3257, 3259, 3271,
  3299, 3307, 3313, 3319, 3323, 3329, 3331, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3461,
  3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3539, 3547, 3557, 3559, 3581, 3583, 3593, 3607, 3617,
  3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3779, 3793, 3797,
  3803, 3823, 3833, 3851, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 4007, 4013,
  4019, 4021, 4049, 4051, 4057, 4073, 4079, 4091, 4099, 4111, 4129, 4153, 4157, 4177, 4201, 4219, 4241, 4243,
  4253, 4259, 4261, 4271, 4273, 4283, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421,
  4423, 4441, 4447, 4451, 4457, 4463, 4481, 4493, 4513, 4517, 4519, 4547, 4561, 4567, 4583, 4591, 4603, 4621,
  4637, 4639, 4649, 4651, 4657, 4663, 4703, 4721, 4723, 4733, 4751, 4759, 4789, 4799, 4801, 4813, 4817, 4831,
  4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4993, 4999, 5003, 5009,
  5011, 5021, 5023, 5039, 5051, 5077, 5081, 5087, 5099, 5101, 5107, 5113
]

private def wits1 : List ℕ :=
[
  0, 0, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3, 13, 0, 3, 1, 1, 3, 1, 5, 3, 0, 0, 3, 5, 13, 3, 0,
  11, 3, 1, 7, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 1, 0, 3, 7, 17, 3, 0, 5, 3, 13, 7, 3, 5, 0,
  3, 1, 0, 3, 0, 11, 3, 17, 5, 3, 7, 0, 3, 5, 1, 3, 11, 7, 3, 0, 0, 3, 0, 5, 3, 0, 19, 3,
  5, 1, 3, 7, 0, 3, 13, 1, 3, 0, 5, 3, 1, 17, 3, 5, 0, 3, 0, 13, 3, 11, 0, 3, 7, 5, 3, 0,
  0, 3, 5, 7, 3, 0, 0, 3, 19, 0, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 0, 0, 3, 1, 7, 3, 11, 5,
  3, 0, 13, 3, 5, 0, 3, 0, 17, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 11, 3, 0, 0, 3, 17, 23, 3,
  13, 5, 3, 7, 0, 3, 5, 0, 3, 19, 7, 3, 0, 13, 3, 1, 5, 3, 1, 1, 3, 5, 0, 3, 7, 11, 3, 0,
  19, 3, 0, 5, 3, 0, 1, 3, 5, 1, 3, 13, 0, 3, 0, 0, 3, 7, 5, 3, 17, 0, 3, 5, 7, 3, 0, 1,
  3, 0, 11, 3, 0, 5, 3, 0, 0, 3, 5, 23, 3, 11, 0, 3, 0, 7, 3, 1, 5, 3, 13, 0, 3, 5, 17, 3,
  1, 19, 3, 7, 0, 3, 23, 5, 3, 0, 7, 3, 5, 1, 3, 17, 0, 3, 11, 0, 3, 0, 5, 3, 7, 1, 3, 5,
  0, 3, 0, 7, 3, 13, 0, 3, 1, 5, 3, 19, 11, 3, 5, 0, 3, 7, 13, 3, 1, 17, 3, 11, 5, 3, 0, 0,
  3, 5, 19, 3, 0, 0, 3, 1, 0, 3, 7, 5, 3, 0, 29, 3, 5, 7, 3, 23, 0, 3, 1, 1, 3, 0, 5, 3,
  11, 13, 3, 5, 0, 3, 0, 1, 3, 0, 7, 3, 19, 5, 3, 29, 17, 3, 5, 0, 3, 1, 11, 3, 7, 1, 3, 13,
  5, 3, 0, 7, 3, 5, 0, 3, 0, 23, 3, 0, 13, 3, 0, 5, 3, 7, 31, 3, 5, 0, 3, 0, 7, 3, 0, 11,
  3, 0, 5, 3, 23, 0, 3, 5, 0, 3, 7, 17, 3, 19, 0, 3, 1, 5, 3, 0, 0, 3, 5, 13, 3, 1, 1, 3,
  17, 1, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 1, 3, 11, 0, 3, 29, 5, 3, 13, 23, 3, 5, 0, 3, 1,
  0, 3, 0, 7, 3, 1, 5, 3, 0, 11, 3, 5, 1, 3, 19, 0, 3, 7, 0, 3, 11, 5, 3, 17, 7, 3, 5, 31,
  3, 0, 0, 3, 13, 19, 3, 0, 5, 3, 7, 0, 3, 5, 11, 3, 0, 7, 3, 0, 29, 3, 0, 5, 3, 11, 0, 3,
  5, 17, 3, 7, 0, 3, 0, 23, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 17, 11, 3, 29, 0, 3, 7, 5, 3, 0,
  13, 3, 5, 7, 3, 31, 19, 3, 0, 0, 3, 0, 5, 3, 1, 1, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 13, 5,
  3, 0, 0, 3, 5, 0, 3, 11, 31, 3, 7, 13, 3, 17, 5, 3, 19, 7, 3, 5, 23, 3, 0, 29, 3, 1, 37, 3,
  0, 5, 3, 7, 0, 3, 5, 19, 3, 13, 7, 3, 11, 0, 3, 23, 5, 3, 1, 17, 3, 5, 13, 3, 7, 0, 3, 0,
  1, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 0, 0, 3, 31, 0, 3, 7, 5, 3, 13, 1, 3, 5, 7, 3, 1, 0,
  3, 0, 0, 3, 0, 5, 3, 0, 19, 3, 5, 11, 3, 0, 17, 3, 37, 7, 3, 0, 5, 3, 11, 0, 3, 5, 29, 3,
  23, 0, 3, 7, 0, 3, 0, 5, 3, 1, 7, 3, 5, 0, 3, 0, 11, 3, 19, 0, 3, 0, 5, 3, 7, 37, 3, 5,
  1, 3, 0, 7, 3, 0, 1, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 7, 23, 3, 1, 11, 3, 31, 5, 3, 17, 13,
  3, 5, 0, 3, 11, 1, 3, 0, 0, 3, 7, 5, 3, 23, 41, 3, 5, 7, 3, 19, 0, 3, 0, 0, 3, 13, 5, 3,
  1, 29, 3, 5, 17, 3, 0, 0, 3, 11, 7, 3, 0, 5, 3, 37, 1, 3, 5, 1, 3, 17, 0, 3, 7, 0, 3, 41,
  5, 3, 29, 7, 3, 5, 0, 3, 13, 0, 3, 0, 0, 3, 11, 5, 3, 7, 0, 3, 5, 13, 3, 0, 7, 3, 23, 17,
  3, 1, 5, 3, 31, 0, 3, 5, 11, 3, 7, 19, 3, 0, 43, 3, 17, 5, 3, 11, 1, 3, 5, 0, 3, 1, 0, 3,
  0, 1, 3, 7, 5, 3, 0, 31, 3, 5, 7, 3, 0, 11, 3, 0, 23, 3, 0, 5, 3, 19, 17, 3, 5, 41, 3, 1,
  0, 3, 13, 7, 3, 29, 5, 3, 1, 0, 3, 5, 19, 3, 37, 13, 3, 7, 11, 3, 1, 5, 3, 0, 7, 3, 5, 0,
  3, 11, 0, 3, 0, 0, 3, 0, 5, 3, 7, 0, 3, 5, 0, 3, 43, 7, 3, 1, 0, 3, 19, 5, 3, 0, 13, 3,
  5, 23, 3, 7, 1, 3, 11, 29, 3, 1, 5, 3, 1, 19, 3, 5, 31, 3, 0, 0, 3, 0, 1, 3, 7, 5, 3, 0,
  11, 3, 5, 7, 3, 0, 0, 3, 29, 13, 3, 11, 5, 3, 0, 1, 3, 5, 0, 3, 0, 0, 3, 19, 7, 3, 0, 5,
  3, 17, 1, 3, 5, 11, 3, 13, 41, 3, 7, 0, 3, 37, 5, 3, 11, 7, 3, 5, 13, 3, 31, 1, 3, 1, 47, 3,
  0, 5, 3, 7, 0, 3, 5, 17, 3, 23, 7, 3, 0, 0, 3, 0, 5, 3, 13, 0, 3, 5, 37, 3, 7, 31, 3, 0,
  0, 3, 0, 5, 3, 43, 0, 3, 5, 1, 3, 29, 0, 3, 0, 11, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 11, 23,
  3, 13, 17, 3, 0, 5, 3, 1, 0, 3, 5, 0, 3, 0, 13, 3, 0, 7, 3, 17, 5, 3, 23, 0, 3, 5, 0, 3,
  0, 0, 3, 7, 0, 3, 1, 5, 3, 0, 7, 3, 5, 29, 3, 0, 19, 3, 1, 41, 3, 0, 5, 3, 7, 11, 3, 5,
  1, 3, 0, 7, 3, 0, 31, 3, 11, 5, 3, 0, 23, 3, 5, 0, 3, 7, 0, 3, 0, 37, 3, 13, 5, 3, 19, 47,
  3, 5, 11, 3, 41, 0, 3, 23, 13, 3, 7, 5, 3, 11, 1, 3, 5, 7, 3, 0, 17, 3, 43, 0, 3, 0, 5, 3,
  0, 0, 3, 5, 0, 3, 13, 11, 3, 17, 7, 3, 31, 5, 3, 1, 29, 3, 5, 13, 3, 0, 0, 3, 7, 23, 3, 19,
  5, 3, 0, 7, 3, 5, 0, 3, 1, 43, 3, 37, 11, 3, 0, 5, 3, 7, 19, 3, 5, 0, 3, 11, 7, 3, 0, 1,
  3, 0, 5, 3, 17, 0, 3, 5, 1, 3, 7, 0, 3, 0, 0, 3, 0, 5, 3, 0, 37, 3, 5, 0, 3, 0, 1, 3,
  11, 0, 3, 7, 5, 3, 1, 0, 3, 5, 7, 3, 0, 13, 3, 41, 0, 3, 0, 5, 3, 31, 11, 3, 5, 0, 3, 17,
  47, 3, 0, 7, 3, 11, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 7, 53, 3, 29, 5, 3, 1, 7, 3, 5, 11,
  3, 19, 1, 3, 1, 17, 3, 0, 5, 3, 7, 1, 3, 5, 0, 3, 0, 7, 3, 47, 19, 3, 13, 5, 3, 0, 43, 3,
  5, 1, 3, 7, 11, 3, 1, 13, 3, 0, 5, 3, 0, 41, 3, 5, 0, 3, 23, 37, 3, 0, 29, 3, 7, 5, 3, 0,
  17, 3, 5, 7, 3, 13, 0, 3, 0, 11, 3, 1, 5, 3, 0, 0, 3, 5, 13, 3, 11, 19, 3, 29, 7, 3, 41, 5,
  3, 0, 1, 3, 5, 31, 3, 0, 23, 3, 7, 0, 3, 0, 5, 3, 13, 7, 3, 5, 0, 3, 1, 17, 3, 11, 0, 3,
  43, 5, 3, 7, 0, 3, 5, 1, 3, 37, 7, 3, 17, 0, 3, 0, 5, 3, 0, 11, 3, 5, 19, 3, 7, 29, 3, 13,
  0, 3, 11, 5, 3, 1, 0, 3, 5, 53, 3, 31, 13, 3, 0, 43, 3, 7, 5, 3, 47, 23, 3, 5, 7, 3, 29, 0,
  3, 0, 0, 3, 19, 5, 3, 11, 1, 3, 5, 0, 3, 1, 31, 3, 23, 7, 3, 0, 5, 3, 0, 13, 3, 5, 0, 3,
  0, 11, 3, 7, 1, 3, 53, 5, 3, 41, 7, 3, 5, 17, 3, 0, 0, 3, 0, 0, 3, 13, 5, 3, 7, 0, 3, 5,
  29, 3, 17, 7, 3, 19, 11, 3, 37, 5, 3, 0, 1, 3, 5, 0, 3, 7, 0, 3, 31, 0, 3, 0, 5, 3, 0, 0,
  3, 5, 47, 3, 13, 1, 3, 0, 17, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 0, 3, 11, 31, 3, 17, 5, 3,
  0, 0, 3, 5, 43, 3, 19, 41, 3, 0, 7, 3, 0, 5, 3, 13, 11, 3, 5, 23, 3, 47, 0, 3, 7, 19, 3, 11,
  5, 3, 1, 7, 3, 5, 1, 3, 0, 0, 3, 0, 0, 3, 23, 5, 3, 7, 59, 3, 5, 11, 3, 0, 7, 3, 13, 0,
  3, 31, 5, 3, 11, 0, 3, 5, 0, 3, 7, 13, 3, 0, 0, 3, 1, 5, 3, 0, 1, 3, 5, 0, 3, 53, 11, 3,
  0, 0, 3, 7, 5, 3, 43, 1, 3, 5, 7, 3, 0, 0, 3, 17, 37, 3, 0, 5, 3, 59, 13, 3, 5, 0, 3, 23,
  1, 3, 0, 7, 3, 0, 5, 3, 19, 0, 3, 5, 0, 3, 11, 0, 3, 7, 41, 3, 13, 5, 3, 0, 7, 3, 5, 19,
  3, 0, 0, 3, 0, 13, 3, 29, 5, 3, 7, 1, 3, 5, 1, 3, 0, 7, 3, 11, 0, 3, 47, 5, 3, 0, 61, 3,
  5, 0, 3, 7, 0, 3, 37, 0, 3, 19, 5, 3, 23, 11, 3, 5, 13, 3, 1, 53, 3, 0, 1, 3, 7, 5, 3, 0,
  19, 3, 5, 7, 3, 17, 0, 3, 0, 29, 3, 0, 5, 3, 13, 37, 3, 5, 11, 3, 1, 0, 3, 43, 7, 3, 0, 5,
  3, 11, 23, 3, 5, 1, 3, 0, 1, 3, 7, 17, 3, 1, 5, 3, 53, 7, 3, 5, 0, 3, 0, 11, 3, 13, 0, 3,
  17, 5, 3, 7, 47, 3, 5, 0, 3, 0, 7, 3, 0, 0, 3, 0, 5, 3, 0, 0, 3, 5, 31, 3, 7, 0, 3, 1,
  11, 3, 59, 5, 3, 37, 17, 3, 5, 0, 3, 11, 29, 3, 41, 23, 3, 7, 5, 3, 1, 13, 3, 5, 7, 3, 1, 1,
  3, 0, 19, 3, 0, 5, 3, 0, 0, 3, 5, 1, 3, 29, 37, 3, 11, 7, 3, 13, 5, 3, 0, 0, 3, 5, 0, 3,
  31, 17, 3, 7, 13, 3, 0, 5, 3, 0, 7, 3, 5, 61, 3, 0, 1, 3, 17, 0, 3, 11, 5, 3, 7, 0, 3, 5,
  23, 3, 13, 7, 3, 1, 0, 3, 1, 5, 3, 1, 41, 3, 5, 11, 3, 7, 0, 3, 0, 1, 3, 23, 5, 3, 11, 43,
  3, 5, 0, 3, 37, 47, 3, 53, 59, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 1, 11, 3, 1, 0, 3, 41, 5, 3,
  1, 1, 3, 5, 19, 3, 0, 0, 3, 31, 7, 3, 0, 5, 3, 0, 0, 3, 5, 17, 3, 0, 0, 3, 7, 11, 3, 0,
  5, 3, 1, 7, 3, 5, 0, 3, 11, 13, 3, 59, 31, 3, 19, 5, 3, 7, 29, 3, 5, 0, 3, 61, 7, 3, 0, 0,
  3, 43, 5, 3, 0, 19, 3, 5, 0, 3, 7, 0, 3, 11, 17, 3, 0, 5, 3, 29, 13, 3, 5, 41, 3, 0, 23, 3,
  0, 53, 3, 7, 5, 3, 0, 11, 3, 5, 7, 3, 0, 0, 3, 19, 43, 3, 11, 5, 3, 23, 0, 3, 5, 0, 3, 0,
  61, 3, 0, 7, 3, 0, 5, 3, 41, 17, 3, 5, 11, 3, 0, 1, 3, 7, 67, 3, 0, 5, 3, 11, 7, 3, 5, 1,
  3, 13, 0, 3, 0, 0, 3, 1, 5, 3, 7, 23, 3, 5, 13, 3, 19, 7, 3, 0, 1, 3, 29, 5, 3, 47, 0, 3,
  5, 0, 3, 7, 17, 3, 23, 19, 3, 0, 5, 3, 13, 0, 3, 5, 1, 3, 43, 0, 3, 17, 11, 3, 7, 5, 3, 31,
  0, 3, 5, 7, 3, 11, 41, 3, 0, 0, 3, 1, 5, 3, 0, 0, 3, 5, 0, 3, 59, 0, 3, 13, 7, 3, 1, 5,
  3, 1, 31, 3, 5, 43, 3, 1, 13, 3, 7, 37, 3, 0, 5, 3, 17, 7, 3, 5, 53, 3, 0, 0, 3, 29, 1, 3,
  0, 5, 3, 7, 11, 3, 5, 47, 3, 0, 7, 3, 67, 0, 3, 11, 5, 3, 19, 13, 3, 5, 17, 3, 7, 1, 3, 1,
  0, 3, 1, 5, 3, 0, 0, 3, 5, 11, 3, 17, 0, 3, 0, 61, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3, 47, 29,
  3, 37, 13, 3, 23, 5, 3, 43, 1, 3, 5, 31, 3, 0, 11, 3, 0, 7, 3, 19, 5, 3, 0, 67, 3, 5, 59, 3,
  13, 0, 3, 7, 0, 3, 17, 5, 3, 0, 7, 3, 5, 13, 3, 0, 0, 3, 0, 11, 3, 0, 5, 3, 7, 0, 3, 5,
  0, 3, 11, 7, 3, 1, 0, 3, 0, 5, 3, 13, 17, 3, 5, 1, 3, 7, 0, 3, 19, 0, 3, 0, 5, 3, 0, 0,
  3, 5, 29, 3, 0, 0, 3, 11, 47, 3, 7, 5, 3, 0, 71, 3, 5, 7, 3, 0, 31, 3, 13, 1, 3, 61, 5, 3,
  37, 11, 3, 5, 0, 3, 0, 13, 3, 0, 7, 3, 11, 5, 3, 0, 0, 3, 5, 0, 3, 19, 0, 3, 7
]

private def gp2 : List ℕ :=
[
  199, 223, 227, 229, 233, 241, 257, 271, 281, 283, 293, 313, 317, 331, 359, 379, 383, 389,
  397, 401, 409, 421, 431, 433, 439, 443, 449, 457, 461, 487, 491, 499, 521, 541, 547, 557,
  563, 569, 571, 587, 593, 599, 613, 617, 631, 641, 643, 647, 661, 673, 677, 683, 701, 709,
  719, 727, 739, 743, 751, 761, 769, 773, 787, 797, 811, 821, 827, 829, 839, 857, 859, 863,
  877, 883, 907, 911, 929, 937, 941, 947, 953, 967, 977, 983, 1009, 1013, 1019, 1021, 1031, 1039,
  1051, 1061, 1063, 1087, 1091, 1093, 1097, 1103, 1117, 1123, 1129, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
  1217, 1229, 1237, 1249, 1259, 1279, 1289, 1291, 1297, 1301, 1307, 1319, 1321, 1327, 1367, 1373, 1399, 1409,
  1423, 1427, 1429, 1447, 1453, 1471, 1481, 1483, 1487, 1499, 1523, 1549, 1553, 1559, 1567, 1571, 1579, 1583,
  1601, 1609, 1613, 1619, 1637, 1657, 1663, 1669, 1697, 1709, 1723, 1733, 1741, 1747, 1753, 1783, 1787, 1789,
  1801, 1811, 1847, 1861, 1867, 1871, 1877, 1879, 1889, 1913, 1931, 1951, 1973, 1993, 1997, 1999, 2003, 2017,
  2029, 2039, 2053, 2069, 2081, 2087, 2099, 2111, 2129, 2131, 2137, 2153, 2179, 2203, 2207, 2221, 2237, 2243,
  2251, 2267, 2269, 2273, 2281, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2377, 2381, 2383, 2389,
  2393, 2399, 2411, 2417, 2423, 2437, 2441, 2459, 2467, 2503, 2521, 2539, 2549, 2579, 2593, 2617, 2621, 2647,
  2657, 2663, 2677, 2683, 2689, 2693, 2699, 2711, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2797,
  2803, 2833, 2851, 2879, 2897, 2903, 2909, 2927, 2939, 2953, 2957, 2963, 2969, 3001, 3011, 3023, 3037, 3041,
  3049, 3061, 3067, 3079, 3083, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3187, 3191, 3209, 3217, 3221, 3229,
  3251, 3257, 3271, 3299, 3301, 3307, 3319, 3323, 3329, 3343, 3359, 3361, 3371, 3373, 3391, 3407, 3413, 3449,
  3457, 3463, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3547, 3557, 3559, 3581, 3593, 3607, 3613, 3631, 3637,
  3671, 3673, 3677, 3709, 3719, 3733, 3739, 3761, 3767, 3793, 3797, 3803, 3821, 3823, 3847, 3853, 3881, 3889,
  3907, 3911, 3917, 3923, 3931, 3943, 3947, 3967, 3989, 4003, 4019, 4021, 4027, 4049, 4051, 4057, 4079, 4093,
  4099, 4127, 4129, 4133, 4139, 4157, 4159, 4201, 4211, 4217, 4219, 4231, 4243, 4253, 4259, 4261, 4271, 4283,
  4289, 4297, 4327, 4337, 4357, 4363, 4373, 4391, 4409, 4421, 4441, 4447, 4451, 4463, 4483, 4493, 4513, 4517,
  4519, 4523, 4547, 4549, 4561, 4583, 4591, 4597, 4603, 4621, 4639, 4649, 4651, 4673, 4679, 4691, 4703, 4721,
  4729, 4733, 4751, 4759, 4783, 4789, 4801, 4817, 4831, 4861, 4877, 4889, 4903, 4919, 4931, 4933, 4937, 4957,
  4967, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5039, 5051, 5059, 5077, 5081, 5087, 5101, 5107, 5113
]

private def wits2 : List ℕ :=
[
  1, 0, 3, 7, 5, 3, 11, 1, 3, 5, 7, 3, 13, 0, 3, 0, 0, 3, 0, 5, 3, 1, 0, 3, 5, 13, 3, 1,
  11, 3, 0, 7, 3, 1, 5, 3, 1, 0, 3, 5, 1, 3, 0, 0, 3, 7, 17, 3, 0, 5, 3, 13, 7, 3, 5, 1,
  3, 1, 0, 3, 0, 11, 3, 17, 5, 3, 7, 0, 3, 5, 1, 3, 11, 7, 3, 1, 1, 3, 1, 5, 3, 0, 19, 3,
  5, 1, 3, 7, 1, 3, 13, 0, 3, 0, 5, 3, 0, 17, 3, 5, 0, 3, 0, 13, 3, 11, 0, 3, 7, 5, 3, 1,
  0, 3, 5, 7, 3, 0, 0, 3, 19, 0, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 0, 1, 3, 1, 7, 3, 11, 5,
  3, 1, 13, 3, 5, 0, 3, 0, 17, 3, 7, 0, 3, 1, 5, 3, 1, 7, 3, 5, 11, 3, 0, 1, 3, 17, 23, 3,
  13, 5, 3, 7, 0, 3, 5, 0, 3, 19, 7, 3, 0, 13, 3, 0, 5, 3, 0, 0, 3, 5, 1, 3, 7, 11, 3, 0,
  19, 3, 0, 5, 3, 0, 1, 3, 5, 1, 3, 13, 0, 3, 0, 1, 3, 7, 5, 3, 17, 0, 3, 5, 7, 3, 0, 0,
  3, 0, 11, 3, 1, 5, 3, 1, 0, 3, 5, 23, 3, 11, 0, 3, 0, 7, 3, 0, 5, 3, 13, 1, 3, 5, 17, 3,
  0, 19, 3, 7, 0, 3, 23, 5, 3, 0, 7, 3, 5, 0, 3, 17, 1, 3, 11, 0, 3, 0, 5, 3, 7, 0, 3, 5,
  1, 3, 0, 7, 3, 13, 0, 3, 0, 5, 3, 19, 11, 3, 5, 0, 3, 7, 13, 3, 0, 17, 3, 11, 5, 3, 1, 0,
  3, 5, 19, 3, 0, 1, 3, 0, 0, 3, 7, 5, 3, 0, 29, 3, 5, 7, 3, 23, 1, 3, 0, 0, 3, 0, 5, 3,
  11, 13, 3, 5, 0, 3, 1, 0, 3, 1, 7, 3, 19, 5, 3, 29, 17, 3, 5, 0, 3, 0, 11, 3, 7, 1, 3, 13,
  5, 3, 0, 7, 3, 5, 0, 3, 0, 23, 3, 0, 13, 3, 0, 5, 3, 7, 31, 3, 5, 0, 3, 1, 7, 3, 0, 11,
  3, 0, 5, 3, 23, 1, 3, 5, 1, 3, 7, 17, 3, 19, 0, 3, 0, 5, 3, 0, 0, 3, 5, 13, 3, 0, 1, 3,
  17, 0, 3, 7, 5, 3, 1, 0, 3, 5, 7, 3, 0, 0, 3, 11, 1, 3, 29, 5, 3, 13, 23, 3, 5, 0, 3, 0,
  0, 3, 0, 7, 3, 0, 5, 3, 1, 11, 3, 5, 0, 3, 19, 0, 3, 7, 0, 3, 11, 5, 3, 17, 7, 3, 5, 31,
  3, 1, 1, 3, 13, 19, 3, 0, 5, 3, 7, 0, 3, 5, 11, 3, 0, 7, 3, 0, 29, 3, 0, 5, 3, 11, 0, 3,
  5, 17, 3, 7, 0, 3, 0, 23, 3, 1, 5, 3, 0, 1, 3, 5, 0, 3, 17, 11, 3, 29, 0, 3, 7, 5, 3, 0,
  13, 3, 5, 7, 3, 31, 19, 3, 1, 0, 3, 1, 5, 3, 0, 0, 3, 5, 0, 3, 0, 1, 3, 0, 7, 3, 13, 5,
  3, 0, 0, 3, 5, 0, 3, 11, 31, 3, 7, 13, 3, 17, 5, 3, 19, 7, 3, 5, 23, 3, 1, 29, 3, 0, 37, 3,
  0, 5, 3, 7, 1, 3, 5, 19, 3, 13, 7, 3, 11, 0, 3, 23, 5, 3, 0, 17, 3, 5, 13, 3, 7, 0, 3, 0,
  0, 3, 1, 5, 3, 1, 11, 3, 5, 0, 3, 1, 0, 3, 31, 1, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 0, 0,
  3, 0, 1, 3, 1, 5, 3, 0, 19, 3, 5, 11, 3, 1, 17, 3, 37, 7, 3, 0, 5, 3, 11, 1, 3, 5, 29, 3,
  23, 1, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 0, 3, 0, 11, 3, 19, 0, 3, 0, 5, 3, 7, 37, 3, 5,
  1, 3, 0, 7, 3, 1, 0, 3, 0, 5, 3, 0, 1, 3, 5, 1, 3, 7, 23, 3, 0, 11, 3, 31, 5, 3, 17, 13,
  3, 5, 0, 3, 11, 0, 3, 1, 0, 3, 7, 5, 3, 23, 41, 3, 5, 7, 3, 19, 1, 3, 0, 1, 3, 13, 5, 3,
  0, 29, 3, 5, 17, 3, 1, 0, 3, 11, 7, 3, 0, 5, 3, 37, 0, 3, 5, 0, 3, 17, 0, 3, 7, 1, 3, 41,
  5, 3, 29, 7, 3, 5, 1, 3, 13, 0, 3, 0, 0, 3, 11, 5, 3, 7, 0, 3, 5, 13, 3, 0, 7, 3, 23, 17,
  3, 1, 5, 3, 31, 1, 3, 5, 11, 3, 7, 19, 3, 0, 43, 3, 17, 5, 3, 11, 0, 3, 5, 0, 3, 0, 1, 3,
  0, 0, 3, 7, 5, 3, 0, 31, 3, 5, 7, 3, 1, 11, 3, 1, 23, 3, 0, 5, 3, 19, 17, 3, 5, 41, 3, 0,
  1, 3, 13, 7, 3, 29, 5, 3, 1, 0, 3, 5, 19, 3, 37, 13, 3, 7, 11, 3, 0, 5, 3, 1, 7, 3, 5, 1,
  3, 11, 0, 3, 0, 0, 3, 0, 5, 3, 7, 1, 3, 5, 0, 3, 43, 7, 3, 1, 0, 3, 19, 5, 3, 0, 13, 3,
  5, 23, 3, 7, 0, 3, 11, 29, 3, 1, 5, 3, 0, 19, 3, 5, 31, 3, 0, 1, 3, 0, 1, 3, 7, 5, 3, 0,
  11, 3, 5, 7, 3, 0, 1, 3, 29, 13, 3, 11, 5, 3, 0, 0, 3, 5, 0, 3, 1, 1, 3, 19, 7, 3, 0, 5,
  3, 17, 1, 3, 5, 11, 3, 13, 41, 3, 7, 0, 3, 37, 5, 3, 11, 7, 3, 5, 13, 3, 31, 0, 3, 0, 47, 3,
  1, 5, 3, 7, 0, 3, 5, 17, 3, 23, 7, 3, 0, 1, 3, 0, 5, 3, 13, 0, 3, 5, 37, 3, 7, 31, 3, 0,
  0, 3, 0, 5, 3, 43, 0, 3, 5, 1, 3, 29, 0, 3, 1, 11, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 11, 23,
  3, 13, 17, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 13, 3, 0, 7, 3, 17, 5, 3, 23, 1, 3, 5, 0, 3,
  0, 0, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 29, 3, 0, 19, 3, 0, 41, 3, 0, 5, 3, 7, 11, 3, 5,
  0, 3, 0, 7, 3, 1, 31, 3, 11, 5, 3, 0, 23, 3, 5, 0, 3, 7, 1, 3, 1, 37, 3, 13, 5, 3, 19, 47,
  3, 5, 11, 3, 41, 0, 3, 23, 13, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3, 1, 17, 3, 43, 0, 3, 1, 5, 3,
  0, 1, 3, 5, 1, 3, 13, 11, 3, 17, 7, 3, 31, 5, 3, 0, 29, 3, 5, 13, 3, 1, 0, 3, 7, 23, 3, 19,
  5, 3, 1, 7, 3, 5, 0, 3, 0, 43, 3, 37, 11, 3, 1, 5, 3, 7, 19, 3, 5, 0, 3, 11, 7, 3, 0, 1,
  3, 0, 5, 3, 17, 1, 3, 5, 0, 3, 7, 0, 3, 1, 0, 3, 0, 5, 3, 0, 37, 3, 5, 1, 3, 0, 1, 3,
  11, 0, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 13, 3, 41, 0, 3, 0, 5, 3, 31, 11, 3, 5, 0, 3, 17,
  47, 3, 0, 7, 3, 11, 5, 3, 0, 1, 3, 5, 0, 3, 1, 0, 3, 7, 53, 3, 29, 5, 3, 1, 7, 3, 5, 11,
  3, 19, 0, 3, 1, 17, 3, 1, 5, 3, 7, 0, 3, 5, 1, 3, 1, 7, 3, 47, 19, 3, 13, 5, 3, 0, 43, 3,
  5, 1, 3, 7, 11, 3, 0, 13, 3, 0, 5, 3, 0, 41, 3, 5, 1, 3, 23, 37, 3, 0, 29, 3, 7, 5, 3, 0,
  17, 3, 5, 7, 3, 13, 0, 3, 0, 11, 3, 0, 5, 3, 0, 1, 3, 5, 13, 3, 11, 19, 3, 29, 7, 3, 41, 5,
  3, 1, 0, 3, 5, 31, 3, 0, 23, 3, 7, 1, 3, 0, 5, 3, 13, 7, 3, 5, 0, 3, 0, 17, 3, 11, 0, 3,
  43, 5, 3, 7, 0, 3, 5, 0, 3, 37, 7, 3, 17, 0, 3, 0, 5, 3, 1, 11, 3, 5, 19, 3, 7, 29, 3, 13,
  0, 3, 11, 5, 3, 0, 0, 3, 5, 53, 3, 31, 13, 3, 0, 43, 3, 7, 5, 3, 47, 23, 3, 5, 7, 3, 29, 0,
  3, 0, 0, 3, 19, 5, 3, 11, 1, 3, 5, 0, 3, 0, 31, 3, 23, 7, 3, 1, 5, 3, 0, 13, 3, 5, 0, 3,
  0, 11, 3, 7, 0, 3, 53, 5, 3, 41, 7, 3, 5, 17, 3, 0, 1, 3, 0, 1, 3, 13, 5, 3, 7, 0, 3, 5,
  29, 3, 17, 7, 3, 19, 11, 3, 37, 5, 3, 0, 0, 3, 5, 0, 3, 7, 1, 3, 31, 0, 3, 0, 5, 3, 0, 1,
  3, 5, 47, 3, 13, 0, 3, 1, 17, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 0, 3, 11, 31, 3, 17, 5, 3,
  1, 0, 3, 5, 43, 3, 19, 41, 3, 0, 7, 3, 0, 5, 3, 13, 11, 3, 5, 23, 3, 47, 1, 3, 7, 19, 3, 11,
  5, 3, 0, 7, 3, 5, 0, 3, 1, 0, 3, 1, 1, 3, 23, 5, 3, 7, 59, 3, 5, 11, 3, 0, 7, 3, 13, 0,
  3, 31, 5, 3, 11, 0, 3, 5, 0, 3, 7, 13, 3, 0, 0, 3, 0, 5, 3, 1, 1, 3, 5, 0, 3, 53, 11, 3,
  0, 0, 3, 7, 5, 3, 43, 1, 3, 5, 7, 3, 0, 1, 3, 17, 37, 3, 0, 5, 3, 59, 13, 3, 5, 0, 3, 23,
  0, 3, 1, 7, 3, 1, 5, 3, 19, 0, 3, 5, 0, 3, 11, 1, 3, 7, 41, 3, 13, 5, 3, 1, 7, 3, 5, 19,
  3, 0, 0, 3, 0, 13, 3, 29, 5, 3, 7, 1, 3, 5, 1, 3, 1, 7, 3, 11, 0, 3, 47, 5, 3, 0, 61, 3,
  5, 1, 3, 7, 0, 3, 37, 0, 3, 19, 5, 3, 23, 11, 3, 5, 13, 3, 0, 53, 3, 0, 1, 3, 7, 5, 3, 1,
  19, 3, 5, 7, 3, 17, 0, 3, 0, 29, 3, 0, 5, 3, 13, 37, 3, 5, 11, 3, 0, 0, 3, 43, 7, 3, 1, 5,
  3, 11, 23, 3, 5, 0, 3, 1, 0, 3, 7, 17, 3, 1, 5, 3, 53, 7, 3, 5, 1, 3, 0, 11, 3, 13, 0, 3,
  17, 5, 3, 7, 47, 3, 5, 0, 3, 0, 7, 3, 0, 1, 3, 0, 5, 3, 1, 0, 3, 5, 31, 3, 7, 0, 3, 0,
  11, 3, 59, 5, 3, 37, 17, 3, 5, 0, 3, 11, 29, 3, 41, 23, 3, 7, 5, 3, 0, 13, 3, 5, 7, 3, 1, 0,
  3, 1, 19, 3, 1, 5, 3, 0, 0, 3, 5, 0, 3, 29, 37, 3, 11, 7, 3, 13, 5, 3, 0, 0, 3, 5, 0, 3,
  31, 17, 3, 7, 13, 3, 1, 5, 3, 0, 7, 3, 5, 61, 3, 1, 0, 3, 17, 0, 3, 11, 5, 3, 7, 1, 3, 5,
  23, 3, 13, 7, 3, 0, 0, 3, 0, 5, 3, 0, 41, 3, 5, 11, 3, 7, 1, 3, 0, 0, 3, 23, 5, 3, 11, 43,
  3, 5, 1, 3, 37, 47, 3, 53, 59, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 0, 11, 3, 0, 0, 3, 41, 5, 3,
  1, 0, 3, 5, 19, 3, 1, 0, 3, 31, 7, 3, 0, 5, 3, 0, 0, 3, 5, 17, 3, 0, 1, 3, 7, 11, 3, 0,
  5, 3, 0, 7, 3, 5, 0, 3, 11, 13, 3, 59, 31, 3, 19, 5, 3, 7, 29, 3, 5, 0, 3, 61, 7, 3, 0, 1,
  3, 43, 5, 3, 1, 19, 3, 5, 0, 3, 7, 0, 3, 11, 17, 3, 0, 5, 3, 29, 13, 3, 5, 41, 3, 0, 23, 3,
  1, 53, 3, 7, 5, 3, 0, 11, 3, 5, 7, 3, 0, 1, 3, 19, 43, 3, 11, 5, 3, 23, 0, 3, 5, 0, 3, 0,
  61, 3, 1, 7, 3, 0, 5, 3, 41, 17, 3, 5, 11, 3, 1, 0, 3, 7, 67, 3, 0, 5, 3, 11, 7, 3, 5, 1,
  3, 13, 0, 3, 0, 0, 3, 0, 5, 3, 7, 23, 3, 5, 13, 3, 19, 7, 3, 0, 0, 3, 29, 5, 3, 47, 0, 3,
  5, 1, 3, 7, 17, 3, 23, 19, 3, 0, 5, 3, 13, 0, 3, 5, 0, 3, 43, 0, 3, 17, 11, 3, 7, 5, 3, 31,
  0, 3, 5, 7, 3, 11, 41, 3, 1, 0, 3, 1, 5, 3, 0, 0, 3, 5, 1, 3, 59, 1, 3, 13, 7, 3, 0, 5,
  3, 0, 31, 3, 5, 43, 3, 0, 13, 3, 7, 37, 3, 0, 5, 3, 17, 7, 3, 5, 53, 3, 0, 1, 3, 29, 0, 3,
  0, 5, 3, 7, 11, 3, 5, 47, 3, 0, 7, 3, 67, 0, 3, 11, 5, 3, 19, 13, 3, 5, 17, 3, 7, 0, 3, 1,
  0, 3, 1, 5, 3, 1, 0, 3, 5, 11, 3, 17, 1, 3, 0, 61, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3, 47, 29,
  3, 37, 13, 3, 23, 5, 3, 43, 0, 3, 5, 31, 3, 1, 11, 3, 0, 7, 3, 19, 5, 3, 0, 67, 3, 5, 59, 3,
  13, 0, 3, 7, 1, 3, 17, 5, 3, 0, 7, 3, 5, 13, 3, 0, 0, 3, 0, 11, 3, 1, 5, 3, 7, 1, 3, 5,
  0, 3, 11, 7, 3, 0, 1, 3, 0, 5, 3, 13, 17, 3, 5, 0, 3, 7, 0, 3, 19, 0, 3, 0, 5, 3, 0, 0,
  3, 5, 29, 3, 1, 1, 3, 11, 47, 3, 7, 5, 3, 0, 71, 3, 5, 7, 3, 0, 31, 3, 13, 0, 3, 61, 5, 3,
  37, 11, 3, 5, 0, 3, 0, 13, 3, 0, 7, 3, 11, 5, 3, 1, 0, 3, 5, 0, 3, 19, 0, 3, 7
]

private def gp3 : List ℕ :=
[
  197, 199, 211, 223, 241, 251, 263, 269, 271, 277, 283, 293, 313, 331, 347, 349, 353, 373,
  383, 397, 401, 409, 419, 431, 433, 439, 443, 449, 457, 461, 479, 487, 491, 503, 509, 521,
  523, 547, 557, 587, 599, 613, 617, 631, 641, 647, 653, 659, 661, 673, 677, 691, 709, 719,
  739, 743, 757, 761, 769, 787, 809, 821, 823, 829, 839, 877, 881, 887, 907, 929, 937, 947,
  953, 971, 977, 991, 997, 1021, 1049, 1051, 1069, 1093, 1109, 1129, 1151, 1153, 1163, 1171, 1181, 1187,
  1193, 1213, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1283, 1297, 1301, 1303, 1307, 1319, 1327, 1361, 1381,
  1423, 1427, 1433, 1439, 1447, 1453, 1459, 1483, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1567,
  1571, 1579, 1583, 1601, 1613, 1619, 1621, 1627, 1657, 1667, 1693, 1697, 1699, 1723, 1733, 1753, 1759, 1777,
  1783, 1787, 1801, 1811, 1831, 1847, 1873, 1889, 1901, 1907, 1913, 1933, 1951, 1979, 1987, 1993, 1999, 2003,
  2011, 2017, 2029, 2039, 2081, 2083, 2087, 2099, 2113, 2129, 2141, 2143, 2213, 2221, 2237, 2239, 2243, 2251,
  2269, 2273, 2281, 2297, 2311, 2333, 2341, 2347, 2351, 2357, 2377, 2381, 2383, 2389, 2399, 2411, 2441, 2447,
  2459, 2467, 2473, 2477, 2503, 2531, 2539, 2549, 2551, 2557, 2591, 2593, 2609, 2617, 2633, 2663, 2671, 2687,
  2689, 2693, 2707, 2711, 2719, 2731, 2741, 2749, 2753, 2767, 2789, 2791, 2797, 2801, 2843, 2857, 2861, 2879,
  2903, 2909, 2927, 2939, 2953, 2957, 2971, 2999, 3019, 3023, 3049, 3061, 3079, 3083, 3109, 3121, 3137, 3163,
  3169, 3187, 3209, 3217, 3221, 3251, 3253, 3257, 3259, 3299, 3313, 3319, 3329, 3331, 3347, 3361, 3371, 3373,
  3389, 3391, 3407, 3413, 3433, 3461, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3539, 3547, 3559, 3581,
  3607, 3617, 3623, 3631, 3637, 3643, 3659, 3673, 3677, 3701, 3709, 3719, 3727, 3733, 3767, 3779, 3793, 3797,
  3803, 3823, 3833, 3851, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3943, 3967, 4007, 4013, 4019,
  4021, 4049, 4057, 4073, 4079, 4091, 4099, 4111, 4153, 4157, 4177, 4201, 4219, 4241, 4253, 4261, 4271, 4273,
  4283, 4297, 4327, 4339, 4349, 4357, 4391, 4397, 4409, 4421, 4423, 4447, 4457, 4463, 4481, 4513, 4517, 4547,
  4561, 4567, 4583, 4591, 4603, 4621, 4637, 4639, 4651, 4657, 4663, 4703, 4721, 4723, 4733, 4751, 4759, 4799,
  4801, 4813, 4817, 4871, 4877, 4889, 4903, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4993, 4999, 5003,
  5009, 5011, 5021, 5051, 5077, 5081, 5087, 5099, 5107, 5113
]

private def wits3 : List ℕ :=
[
  0, 0, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3, 13, 0, 3, 1, 1, 3, 1, 5, 3, 1, 0, 3, 5, 13, 3, 0,
  11, 3, 1, 7, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 1, 0, 3, 7, 17, 3, 0, 5, 3, 13, 7, 3, 5, 1,
  3, 1, 0, 3, 1, 11, 3, 17, 5, 3, 7, 0, 3, 5, 1, 3, 11, 7, 3, 0, 0, 3, 0, 5, 3, 1, 19, 3,
  5, 1, 3, 7, 0, 3, 13, 1, 3, 0, 5, 3, 1, 17, 3, 5, 0, 3, 0, 13, 3, 11, 0, 3, 7, 5, 3, 0,
  1, 3, 5, 7, 3, 0, 0, 3, 19, 0, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 0, 1, 3, 1, 7, 3, 11, 5,
  3, 0, 13, 3, 5, 0, 3, 0, 17, 3, 7, 1, 3, 0, 5, 3, 0, 7, 3, 5, 11, 3, 0, 0, 3, 17, 23, 3,
  13, 5, 3, 7, 1, 3, 5, 0, 3, 19, 7, 3, 0, 13, 3, 1, 5, 3, 1, 1, 3, 5, 1, 3, 7, 11, 3, 0,
  19, 3, 1, 5, 3, 0, 1, 3, 5, 1, 3, 13, 0, 3, 0, 1, 3, 7, 5, 3, 17, 0, 3, 5, 7, 3, 0, 1,
  3, 0, 11, 3, 0, 5, 3, 0, 0, 3, 5, 23, 3, 11, 0, 3, 0, 7, 3, 1, 5, 3, 13, 0, 3, 5, 17, 3,
  1, 19, 3, 7, 0, 3, 23, 5, 3, 0, 7, 3, 5, 1, 3, 17, 1, 3, 11, 0, 3, 0, 5, 3, 7, 1, 3, 5,
  0, 3, 0, 7, 3, 13, 0, 3, 1, 5, 3, 19, 11, 3, 5, 0, 3, 7, 13, 3, 1, 17, 3, 11, 5, 3, 0, 1,
  3, 5, 19, 3, 0, 0, 3, 1, 0, 3, 7, 5, 3, 0, 29, 3, 5, 7, 3, 23, 1, 3, 1, 1, 3, 1, 5, 3,
  11, 13, 3, 5, 0, 3, 0, 1, 3, 0, 7, 3, 19, 5, 3, 29, 17, 3, 5, 0, 3, 1, 11, 3, 7, 1, 3, 13,
  5, 3, 0, 7, 3, 5, 0, 3, 1, 23, 3, 0, 13, 3, 0, 5, 3, 7, 31, 3, 5, 1, 3, 0, 7, 3, 0, 11,
  3, 1, 5, 3, 23, 0, 3, 5, 0, 3, 7, 17, 3, 19, 1, 3, 1, 5, 3, 1, 0, 3, 5, 13, 3, 1, 1, 3,
  17, 1, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 1, 1, 3, 11, 0, 3, 29, 5, 3, 13, 23, 3, 5, 1, 3, 1,
  0, 3, 1, 7, 3, 1, 5, 3, 0, 11, 3, 5, 1, 3, 19, 1, 3, 7, 0, 3, 11, 5, 3, 17, 7, 3, 5, 31,
  3, 0, 0, 3, 13, 19, 3, 0, 5, 3, 7, 0, 3, 5, 11, 3, 0, 7, 3, 0, 29, 3, 0, 5, 3, 11, 1, 3,
  5, 17, 3, 7, 0, 3, 1, 23, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 17, 11, 3, 29, 0, 3, 7, 5, 3, 0,
  13, 3, 5, 7, 3, 31, 19, 3, 0, 1, 3, 0, 5, 3, 1, 1, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 13, 5,
  3, 0, 1, 3, 5, 0, 3, 11, 31, 3, 7, 13, 3, 17, 5, 3, 19, 7, 3, 5, 23, 3, 0, 29, 3, 1, 37, 3,
  1, 5, 3, 7, 0, 3, 5, 19, 3, 13, 7, 3, 11, 1, 3, 23, 5, 3, 1, 17, 3, 5, 13, 3, 7, 0, 3, 0,
  1, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 1, 0, 3, 31, 0, 3, 7, 5, 3, 13, 1, 3, 5, 7, 3, 1, 0,
  3, 1, 0, 3, 0, 5, 3, 0, 19, 3, 5, 11, 3, 0, 17, 3, 37, 7, 3, 0, 5, 3, 11, 0, 3, 5, 29, 3,
  23, 0, 3, 7, 0, 3, 0, 5, 3, 1, 7, 3, 5, 0, 3, 0, 11, 3, 19, 0, 3, 0, 5, 3, 7, 37, 3, 5,
  1, 3, 0, 7, 3, 1, 1, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 7, 23, 3, 1, 11, 3, 31, 5, 3, 17, 13,
  3, 5, 0, 3, 11, 1, 3, 0, 1, 3, 7, 5, 3, 23, 41, 3, 5, 7, 3, 19, 0, 3, 0, 0, 3, 13, 5, 3,
  1, 29, 3, 5, 17, 3, 1, 0, 3, 11, 7, 3, 0, 5, 3, 37, 1, 3, 5, 1, 3, 17, 0, 3, 7, 0, 3, 41,
  5, 3, 29, 7, 3, 5, 0, 3, 13, 0, 3, 0, 1, 3, 11, 5, 3, 7, 0, 3, 5, 13, 3, 0, 7, 3, 23, 17,
  3, 1, 5, 3, 31, 0, 3, 5, 11, 3, 7, 19, 3, 0, 43, 3, 17, 5, 3, 11, 1, 3, 5, 1, 3, 1, 0, 3,
  1, 1, 3, 7, 5, 3, 0, 31, 3, 5, 7, 3, 0, 11, 3, 0, 23, 3, 0, 5, 3, 19, 17, 3, 5, 41, 3, 1,
  0, 3, 13, 7, 3, 29, 5, 3, 1, 0, 3, 5, 19, 3, 37, 13, 3, 7, 11, 3, 1, 5, 3, 0, 7, 3, 5, 0,
  3, 11, 0, 3, 1, 0, 3, 0, 5, 3, 7, 0, 3, 5, 0, 3, 43, 7, 3, 1, 0, 3, 19, 5, 3, 0, 13, 3,
  5, 23, 3, 7, 1, 3, 11, 29, 3, 1, 5, 3, 1, 19, 3, 5, 31, 3, 0, 0, 3, 0, 1, 3, 7, 5, 3, 0,
  11, 3, 5, 7, 3, 1, 0, 3, 29, 13, 3, 11, 5, 3, 0, 1, 3, 5, 1, 3, 0, 0, 3, 19, 7, 3, 1, 5,
  3, 17, 1, 3, 5, 11, 3, 13, 41, 3, 7, 1, 3, 37, 5, 3, 11, 7, 3, 5, 13, 3, 31, 1, 3, 1, 47, 3,
  0, 5, 3, 7, 0, 3, 5, 17, 3, 23, 7, 3, 0, 0, 3, 0, 5, 3, 13, 0, 3, 5, 37, 3, 7, 31, 3, 1,
  0, 3, 0, 5, 3, 43, 0, 3, 5, 1, 3, 29, 1, 3, 0, 11, 3, 7, 5, 3, 1, 0, 3, 5, 7, 3, 11, 23,
  3, 13, 17, 3, 0, 5, 3, 1, 0, 3, 5, 0, 3, 0, 13, 3, 0, 7, 3, 17, 5, 3, 23, 1, 3, 5, 0, 3,
  0, 0, 3, 7, 0, 3, 1, 5, 3, 0, 7, 3, 5, 29, 3, 0, 19, 3, 1, 41, 3, 1, 5, 3, 7, 11, 3, 5,
  1, 3, 0, 7, 3, 0, 31, 3, 11, 5, 3, 0, 23, 3, 5, 0, 3, 7, 0, 3, 0, 37, 3, 13, 5, 3, 19, 47,
  3, 5, 11, 3, 41, 0, 3, 23, 13, 3, 7, 5, 3, 11, 1, 3, 5, 7, 3, 0, 17, 3, 43, 0, 3, 1, 5, 3,
  0, 0, 3, 5, 0, 3, 13, 11, 3, 17, 7, 3, 31, 5, 3, 1, 29, 3, 5, 13, 3, 0, 0, 3, 7, 23, 3, 19,
  5, 3, 0, 7, 3, 5, 0, 3, 1, 43, 3, 37, 11, 3, 0, 5, 3, 7, 19, 3, 5, 1, 3, 11, 7, 3, 1, 1,
  3, 0, 5, 3, 17, 0, 3, 5, 1, 3, 7, 1, 3, 0, 0, 3, 0, 5, 3, 1, 37, 3, 5, 0, 3, 0, 1, 3,
  11, 0, 3, 7, 5, 3, 1, 0, 3, 5, 7, 3, 0, 13, 3, 41, 0, 3, 0, 5, 3, 31, 11, 3, 5, 0, 3, 17,
  47, 3, 1, 7, 3, 11, 5, 3, 0, 0, 3, 5, 0, 3, 0, 1, 3, 7, 53, 3, 29, 5, 3, 1, 7, 3, 5, 11,
  3, 19, 1, 3, 1, 17, 3, 0, 5, 3, 7, 1, 3, 5, 0, 3, 0, 7, 3, 47, 19, 3, 13, 5, 3, 0, 43, 3,
  5, 1, 3, 7, 11, 3, 1, 13, 3, 0, 5, 3, 0, 41, 3, 5, 1, 3, 23, 37, 3, 0, 29, 3, 7, 5, 3, 0,
  17, 3, 5, 7, 3, 13, 0, 3, 0, 11, 3, 1, 5, 3, 1, 0, 3, 5, 13, 3, 11, 19, 3, 29, 7, 3, 41, 5,
  3, 0, 1, 3, 5, 31, 3, 1, 23, 3, 7, 0, 3, 0, 5, 3, 13, 7, 3, 5, 1, 3, 1, 17, 3, 11, 0, 3,
  43, 5, 3, 7, 0, 3, 5, 1, 3, 37, 7, 3, 17, 0, 3, 0, 5, 3, 1, 11, 3, 5, 19, 3, 7, 29, 3, 13,
  0, 3, 11, 5, 3, 1, 0, 3, 5, 53, 3, 31, 13, 3, 0, 43, 3, 7, 5, 3, 47, 23, 3, 5, 7, 3, 29, 0,
  3, 1, 0, 3, 19, 5, 3, 11, 1, 3, 5, 0, 3, 1, 31, 3, 23, 7, 3, 1, 5, 3, 0, 13, 3, 5, 0, 3,
  0, 11, 3, 7, 1, 3, 53, 5, 3, 41, 7, 3, 5, 17, 3, 0, 0, 3, 0, 0, 3, 13, 5, 3, 7, 1, 3, 5,
  29, 3, 17, 7, 3, 19, 11, 3, 37, 5, 3, 0, 1, 3, 5, 1, 3, 7, 0, 3, 31, 0, 3, 1, 5, 3, 0, 0,
  3, 5, 47, 3, 13, 1, 3, 0, 17, 3, 7, 5, 3, 1, 0, 3, 5, 7, 3, 0, 0, 3, 11, 31, 3, 17, 5, 3,
  0, 0, 3, 5, 43, 3, 19, 41, 3, 0, 7, 3, 0, 5, 3, 13, 11, 3, 5, 23, 3, 47, 0, 3, 7, 19, 3, 11,
  5, 3, 1, 7, 3, 5, 1, 3, 0, 1, 3, 0, 0, 3, 23, 5, 3, 7, 59, 3, 5, 11, 3, 0, 7, 3, 13, 0,
  3, 31, 5, 3, 11, 0, 3, 5, 0, 3, 7, 13, 3, 0, 0, 3, 1, 5, 3, 0, 1, 3, 5, 0, 3, 53, 11, 3,
  1, 0, 3, 7, 5, 3, 43, 1, 3, 5, 7, 3, 0, 1, 3, 17, 37, 3, 1, 5, 3, 59, 13, 3, 5, 0, 3, 23,
  1, 3, 0, 7, 3, 0, 5, 3, 19, 0, 3, 5, 0, 3, 11, 0, 3, 7, 41, 3, 13, 5, 3, 0, 7, 3, 5, 19,
  3, 1, 0, 3, 0, 13, 3, 29, 5, 3, 7, 1, 3, 5, 1, 3, 0, 7, 3, 11, 0, 3, 47, 5, 3, 0, 61, 3,
  5, 0, 3, 7, 0, 3, 37, 1, 3, 19, 5, 3, 23, 11, 3, 5, 13, 3, 1, 53, 3, 0, 1, 3, 7, 5, 3, 0,
  19, 3, 5, 7, 3, 17, 0, 3, 0, 29, 3, 0, 5, 3, 13, 37, 3, 5, 11, 3, 1, 0, 3, 43, 7, 3, 0, 5,
  3, 11, 23, 3, 5, 1, 3, 0, 1, 3, 7, 17, 3, 1, 5, 3, 53, 7, 3, 5, 0, 3, 0, 11, 3, 13, 0, 3,
  17, 5, 3, 7, 47, 3, 5, 0, 3, 0, 7, 3, 0, 0, 3, 0, 5, 3, 0, 1, 3, 5, 31, 3, 7, 0, 3, 1,
  11, 3, 59, 5, 3, 37, 17, 3, 5, 0, 3, 11, 29, 3, 41, 23, 3, 7, 5, 3, 1, 13, 3, 5, 7, 3, 1, 1,
  3, 0, 19, 3, 0, 5, 3, 0, 0, 3, 5, 1, 3, 29, 37, 3, 11, 7, 3, 13, 5, 3, 0, 1, 3, 5, 0, 3,
  31, 17, 3, 7, 13, 3, 0, 5, 3, 0, 7, 3, 5, 61, 3, 0, 1, 3, 17, 0, 3, 11, 5, 3, 7, 0, 3, 5,
  23, 3, 13, 7, 3, 1, 1, 3, 1, 5, 3, 1, 41, 3, 5, 11, 3, 7, 0, 3, 0, 1, 3, 23, 5, 3, 11, 43,
  3, 5, 0, 3, 37, 47, 3, 53, 59, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 1, 11, 3, 1, 0, 3, 41, 5, 3,
  1, 1, 3, 5, 19, 3, 0, 1, 3, 31, 7, 3, 0, 5, 3, 1, 0, 3, 5, 17, 3, 0, 0, 3, 7, 11, 3, 0,
  5, 3, 1, 7, 3, 5, 0, 3, 11, 13, 3, 59, 31, 3, 19, 5, 3, 7, 29, 3, 5, 0, 3, 61, 7, 3, 1, 0,
  3, 43, 5, 3, 0, 19, 3, 5, 0, 3, 7, 1, 3, 11, 17, 3, 1, 5, 3, 29, 13, 3, 5, 41, 3, 0, 23, 3,
  0, 53, 3, 7, 5, 3, 0, 11, 3, 5, 7, 3, 0, 0, 3, 19, 43, 3, 11, 5, 3, 23, 1, 3, 5, 0, 3, 1,
  61, 3, 0, 7, 3, 0, 5, 3, 41, 17, 3, 5, 11, 3, 0, 1, 3, 7, 67, 3, 1, 5, 3, 11, 7, 3, 5, 1,
  3, 13, 0, 3, 0, 1, 3, 1, 5, 3, 7, 23, 3, 5, 13, 3, 19, 7, 3, 0, 1, 3, 29, 5, 3, 47, 0, 3,
  5, 0, 3, 7, 17, 3, 23, 19, 3, 0, 5, 3, 13, 0, 3, 5, 1, 3, 43, 0, 3, 17, 11, 3, 7, 5, 3, 31,
  0, 3, 5, 7, 3, 11, 41, 3, 0, 0, 3, 1, 5, 3, 1, 0, 3, 5, 0, 3, 59, 0, 3, 13, 7, 3, 1, 5,
  3, 1, 31, 3, 5, 43, 3, 1, 13, 3, 7, 37, 3, 0, 5, 3, 17, 7, 3, 5, 53, 3, 0, 0, 3, 29, 1, 3,
  0, 5, 3, 7, 11, 3, 5, 47, 3, 0, 7, 3, 67, 0, 3, 11, 5, 3, 19, 13, 3, 5, 17, 3, 7, 1, 3, 1,
  1, 3, 1, 5, 3, 0, 0, 3, 5, 11, 3, 17, 0, 3, 0, 61, 3, 7, 5, 3, 11, 1, 3, 5, 7, 3, 47, 29,
  3, 37, 13, 3, 23, 5, 3, 43, 1, 3, 5, 31, 3, 0, 11, 3, 0, 7, 3, 19, 5, 3, 0, 67, 3, 5, 59, 3,
  13, 0, 3, 7, 1, 3, 17, 5, 3, 1, 7, 3, 5, 13, 3, 0, 0, 3, 0, 11, 3, 0, 5, 3, 7, 0, 3, 5,
  0, 3, 11, 7, 3, 1, 0, 3, 0, 5, 3, 13, 17, 3, 5, 1, 3, 7, 0, 3, 19, 0, 3, 0, 5, 3, 0, 0,
  3, 5, 29, 3, 0, 1, 3, 11, 47, 3, 7, 5, 3, 1, 71, 3, 5, 7, 3, 0, 31, 3, 13, 1, 3, 61, 5, 3,
  37, 11, 3, 5, 0, 3, 0, 13, 3, 0, 7, 3, 11, 5, 3, 0, 1, 3, 5, 0, 3, 19, 0, 3, 7
]

private lemma gp1_sorted : isSorted gp1 = true := by decide +kernel
private lemma gp2_sorted : isSorted gp2 = true := by decide +kernel
private lemma gp3_sorted : isSorted gp3 = true := by decide +kernel
private lemma gp1_cover : checkFiltPrimeCover (goodF 1) 197 wits1 gp1 = true := by decide +kernel
private lemma gp2_cover : checkFiltPrimeCover (goodF 2) 197 wits2 gp2 = true := by decide +kernel
private lemma gp3_cover : checkFiltPrimeCover (goodF 3) 197 wits3 gp3 = true := by decide +kernel
private lemma wits1_len : wits1.length = 2461 := by decide +kernel
private lemma wits2_len : wits2.length = 2461 := by decide +kernel
private lemma wits3_len : wits3.length = 2461 := by decide +kernel

private lemma mem_gp1 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hf : goodF 1 p = true) (hlo : 197 ≤ p) (hhi : p ≤ 5117) : p ∈ gp1 :=
  checkFiltPrimeCover_sound gp1_cover hp hp_odd hf rfl hlo (by rw [wits1_len]; omega)

private lemma mem_gp2 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hf : goodF 2 p = true) (hlo : 197 ≤ p) (hhi : p ≤ 5117) : p ∈ gp2 :=
  checkFiltPrimeCover_sound gp2_cover hp hp_odd hf rfl hlo (by rw [wits2_len]; omega)

private lemma mem_gp3 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hf : goodF 3 p = true) (hlo : 197 ≤ p) (hhi : p ≤ 5117) : p ∈ gp3 :=
  checkFiltPrimeCover_sound gp3_cover hp hp_odd hf rfl hlo (by rw [wits3_len]; omega)

/- ### 6. Exact `r`-elimination for `c ∈ {1, 2, 3}` and unified sorted early-exit checker -/

private lemma close_c1 {sm mv r : ℕ} (hsm5 : 5 ≤ sm) (hdef : sm < mv)
    (heq : sm * (r + 1) = mv * r + 5) (hndiv : (sm - 5) % (mv - sm) ≠ 0) : False := by
  have h1 : (mv - sm) * r = sm - 5 := by
    zify [le_of_lt hdef, hsm5] at heq ⊢; linarith
  have hdvd : mv - sm ∣ sm - 5 := ⟨r, h1.symm⟩
  exact hndiv (Nat.mod_eq_zero_of_dvd hdvd)

private lemma close_c2 {sm mv r : ℕ} (hsm6 : 6 ≤ sm) (hdef : sm < mv)
    (heq : sm * (r * r + r + 1) = mv * (r * r) + 5)
    (hneq : let D := mv - sm; let r1 := sm / D + 1;
            sm * (r1 * r1 + r1 + 1) ≠ mv * (r1 * r1) + 5) : False := by
  dsimp only at hneq
  set D := mv - sm
  have hD_pos : 0 < D := by omega
  have hDeq : D * (r * r) + 5 = sm * (r + 1) := by
    dsimp only [D]; zify [le_of_lt hdef] at heq ⊢; linarith
  set r0 := sm / D
  have hr0_le : D * r0 ≤ sm := Nat.mul_div_le sm D
  have hr0_gt : sm < D * (r0 + 1) := Nat.lt_mul_div_succ sm hD_pos
  have hgt : r0 < r := by
    by_contra hle
    have h1 : D * r ≤ sm := le_trans (Nat.mul_le_mul_left D (by omega)) hr0_le
    have h2 : D * (r * r) ≤ sm * r := by
      have := Nat.mul_le_mul_right r h1
      linarith
    nlinarith
  have hlt : r < r0 + 2 := by
    by_contra hge
    have hge' : r0 + 2 ≤ r := by omega
    have hDr : sm + 1 + D ≤ D * r := by
      have : D * (r0 + 2) ≤ D * r := Nat.mul_le_mul_left D hge'
      nlinarith
    have hdiff : D + 1 ≤ D * r - sm := by omega
    have hmul : (r0 + 2) * (D + 1) ≤ r * (D * r - sm) := Nat.mul_le_mul hge' hdiff
    have hbig : sm < (r0 + 2) * (D + 1) := by nlinarith
    have hsub : D * (r * r) = sm * r + r * (D * r - sm) := by
      zify [show sm ≤ D * r by omega]; ring
    nlinarith
  have hr_eq : r = r0 + 1 := by omega
  rw [hr_eq] at heq
  exact hneq heq

private lemma close_c3 {sm mv r : ℕ} (hsm6 : 6 ≤ sm) (hdef : sm < mv)
    (heq : sm * (r * r * r + r * r + r + 1) = mv * (r * r * r) + 5)
    (hneq : let D := mv - sm; let r1 := sm / D + 1;
            sm * (r1 * r1 * r1 + r1 * r1 + r1 + 1) ≠ mv * (r1 * r1 * r1) + 5) : False := by
  dsimp only at hneq
  set D := mv - sm
  have hD_pos : 0 < D := by omega
  have hDeq : D * (r * r * r) + 5 = sm * (r * r + r + 1) := by
    dsimp only [D]; zify [le_of_lt hdef] at heq ⊢; linarith
  set r0 := sm / D
  have hr0_le : D * r0 ≤ sm := Nat.mul_div_le sm D
  have hr0_gt : sm < D * (r0 + 1) := Nat.lt_mul_div_succ sm hD_pos
  have hgt : r0 < r := by
    by_contra hle
    have h1 : D * r ≤ sm := le_trans (Nat.mul_le_mul_left D (by omega)) hr0_le
    have h2 : D * (r * r * r) ≤ sm * (r * r) := by
      have := Nat.mul_le_mul_right (r * r) h1
      linarith
    have h3 : sm * (r * r) + 5 < sm * (r * r + r + 1) := by nlinarith
    omega
  have hlt : r < r0 + 2 := by
    by_contra hge
    have hge' : r0 + 2 ≤ r := by omega
    have hDr : sm + 1 + D ≤ D * r := by
      have : D * (r0 + 2) ≤ D * r := Nat.mul_le_mul_left D hge'
      nlinarith
    have hdiff : D + 1 ≤ D * r - sm := by omega
    have hr1 : sm + 1 + D + r ≤ r * (D * r - sm) := by
      have h1 : r * (D + 1) ≤ r * (D * r - sm) := Nat.mul_le_mul_left r hdiff
      nlinarith
    have hr2 : sm * r + r * (1 + D + r) ≤ r * (r * (D * r - sm)) := by
      have h1 := Nat.mul_le_mul_left r hr1
      nlinarith
    have hbig : sm < r * (1 + D + r) := by nlinarith
    have hsub : D * (r * r * r) = sm * (r * r) + r * (r * (D * r - sm)) := by
      zify [show sm ≤ D * r by omega]; ring
    nlinarith
  have hr_eq : r = r0 + 1 := by omega
  rw [hr_eq] at heq
  exact hneq heq

private lemma dp_q_ub {mvp sp q b r c : ℕ} (hq2 : 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hsp_lt : sp < mvp)
    (hab : mvp * q ^ b * r ^ c < sp * sigmaPE q b * sigmaPE r c) :
    (mvp - sp) * (q - 1) < 2 * sp := by
  have hqm1 : 0 < q - 1 := by omega
  have hr_pos : 0 < r := by omega
  have hq1 : sigmaPE q b * (q - 1) < q * q ^ b := sigmaPE_mul_sub_lt hq2 b
  have hr1 : sigmaPE r c * (q + 1) < (q + 2) * r ^ c :=
    sigmaPE_lt_frac (x := q + 2) (by omega) hrlt (by omega) c
  have hmul : mvp * (q - 1) * (q + 1) * (q ^ b * r ^ c) < sp * q * (q + 2) * (q ^ b * r ^ c) := by
    have hL : mvp * (q - 1) * (q + 1) * (q ^ b * r ^ c) =
        (mvp * q ^ b * r ^ c) * ((q - 1) * (q + 1)) := by ring
    have h1 : (mvp * q ^ b * r ^ c) * ((q - 1) * (q + 1)) <
        (sp * sigmaPE q b * sigmaPE r c) * ((q - 1) * (q + 1)) :=
      Nat.mul_lt_mul_of_pos_right hab (by positivity)
    have h2 : (sp * sigmaPE q b * sigmaPE r c) * ((q - 1) * (q + 1)) =
        sp * (sigmaPE q b * (q - 1)) * (sigmaPE r c * (q + 1)) := by ring
    have h3 : sp * (sigmaPE q b * (q - 1)) * (sigmaPE r c * (q + 1)) <
        sp * (q * q ^ b) * ((q + 2) * r ^ c) := by
      have hsp_pos : 0 < sp := by
        by_contra h0; simp [show sp = 0 by omega] at hab
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hq1 hsp_pos) (le_of_lt hr1) (by positivity)
    have hR : sp * (q * q ^ b) * ((q + 2) * r ^ c) = sp * q * (q + 2) * (q ^ b * r ^ c) := by ring
    linarith
  have hineq : mvp * (q - 1) * (q + 1) < sp * q * (q + 2) := Nat.lt_of_mul_lt_mul_right hmul
  set dp := mvp - sp
  have hsum : dp + sp = mvp := by omega
  have hstep : dp * (q - 1) * (q + 1) < 2 * sp * (q + 1) := by
    rw [← hsum] at hineq
    zify [show 1 ≤ q by omega] at hineq ⊢
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right hstep

private lemma sp_p_ub {mvp sp p q b r c : ℕ} (hp2 : 2 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hab : mvp * q ^ b * r ^ c < sp * sigmaPE q b * sigmaPE r c) :
    mvp * (p + 1) * (p + 3) < sp * (p + 2) * (p + 4) := by
  have hr_pos : 0 < r := by omega
  have hq1 : sigmaPE q b * (p + 1) < (p + 2) * q ^ b :=
    sigmaPE_lt_frac (x := p + 2) (by omega) hqlt (by omega) b
  have hr1 : sigmaPE r c * (p + 3) < (p + 4) * r ^ c :=
    sigmaPE_lt_frac (x := p + 4) (by omega) (by omega) (by omega) c
  have hmul : mvp * (p + 1) * (p + 3) * (q ^ b * r ^ c) < sp * (p + 2) * (p + 4) * (q ^ b * r ^ c) := by
    have hL : mvp * (p + 1) * (p + 3) * (q ^ b * r ^ c) =
        (mvp * q ^ b * r ^ c) * ((p + 1) * (p + 3)) := by ring
    have h1 : (mvp * q ^ b * r ^ c) * ((p + 1) * (p + 3)) <
        (sp * sigmaPE q b * sigmaPE r c) * ((p + 1) * (p + 3)) :=
      Nat.mul_lt_mul_of_pos_right hab (by positivity)
    have h2 : (sp * sigmaPE q b * sigmaPE r c) * ((p + 1) * (p + 3)) =
        sp * (sigmaPE q b * (p + 1)) * (sigmaPE r c * (p + 3)) := by ring
    have h3 : sp * (sigmaPE q b * (p + 1)) * (sigmaPE r c * (p + 3)) <
        sp * ((p + 2) * q ^ b) * ((p + 4) * r ^ c) := by
      have hsp_pos : 0 < sp := by
        by_contra h0; simp [show sp = 0 by omega] at hab
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hq1 hsp_pos) (le_of_lt hr1) (by positivity)
    have hR : sp * ((p + 2) * q ^ b) * ((p + 4) * r ^ c) = sp * (p + 2) * (p + 4) * (q ^ b * r ^ c) := by ring
    linarith
  exact Nat.lt_of_mul_lt_mul_right hmul

private def checkQ (Mp Sp a b c p sp mvp dp : ℕ) : List ℕ → Bool
  | [] => true
  | q :: rest =>
    if q < p + 2 then checkQ Mp Sp a b c p sp mvp dp rest
    else if 2 * sp ≤ dp * (q - 1) then true
    else
      let qb := q ^ b
      if 10 ^ 21 ≤ 3 * mvp * qb * (q + 2) ^ c then true
      else
        let sm := sp * sigmaPE q b
        let mv := mvp * qb
        let ok :=
          if mv ≤ sm then true
          else
            let D := mv - sm
            if c == 1 then (sm - 5) % D != 0
            else if c == 2 then
              let r1 := sm / D + 1
              sm * (r1 * r1 + r1 + 1) != mv * (r1 * r1) + 5
            else
              let r1 := sm / D + 1
              sm * (r1 * r1 * r1 + r1 * r1 + r1 + 1) != mv * (r1 * r1 * r1) + 5
        ok && checkQ Mp Sp a b c p sp mvp dp rest

private lemma checkQ_sound {Mp Sp a b c p sp mvp dp : ℕ} {qs : List ℕ}
    (hchk : checkQ Mp Sp a b c p sp mvp dp qs = true)
    (hsort : isSorted qs = true)
    {q r : ℕ} (hq_mem : q ∈ qs) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hc : c = 1 ∨ c = 2 ∨ c = 3)
    (hsm6 : 6 ≤ sp * sigmaPE q b)
    (hdp_ub : dp * (q - 1) < 2 * sp)
    (hsize : 3 * mvp * q ^ b * (q + 2) ^ c < 10 ^ 21)
    (hdef : sp * sigmaPE q b < mvp * q ^ b)
    (heq : sp * sigmaPE q b * sigmaPE r c = mvp * q ^ b * r ^ c + 5) : False := by
  induction qs with
  | nil => cases hq_mem
  | cons q0 rest ih =>
    unfold checkQ at hchk
    by_cases hlt0 : q0 < p + 2
    · rw [if_pos hlt0] at hchk
      rcases List.mem_cons.mp hq_mem with rfl | hrest
      · omega
      · exact ih hchk (isSorted_tail hsort) hrest
    · rw [if_neg hlt0] at hchk
      by_cases hdp0 : 2 * sp ≤ dp * (q0 - 1)
      · have hle : q0 ≤ q := by
          rcases List.mem_cons.mp hq_mem with rfl | hrest
          · exact le_refl _
          · exact isSorted_head_le hsort q hrest
        have : dp * (q0 - 1) ≤ dp * (q - 1) := Nat.mul_le_mul_left dp (by omega)
        omega
      · rw [if_neg hdp0] at hchk
        dsimp only at hchk
        by_cases hsz0 : 10 ^ 21 ≤ 3 * mvp * q0 ^ b * (q0 + 2) ^ c
        · have hle : q0 ≤ q := by
            rcases List.mem_cons.mp hq_mem with rfl | hrest
            · exact le_refl _
            · exact isSorted_head_le hsort q hrest
          have hmono : 3 * mvp * q0 ^ b * (q0 + 2) ^ c ≤ 3 * mvp * q ^ b * (q + 2) ^ c :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle b))
              (Nat.pow_le_pow_left (by omega) c)
          omega
        · rw [if_neg hsz0] at hchk
          simp only [Bool.and_eq_true] at hchk
          rcases List.mem_cons.mp hq_mem with rfl | hrest
          · have hok := hchk.1
            by_cases hmv : mvp * q ^ b ≤ sp * sigmaPE q b
            · exact absurd hdef (not_lt_of_ge hmv)
            · rw [if_neg hmv] at hok
              by_cases hc1 : (c == 1) = true
              · rw [if_pos hc1] at hok
                simp only [beq_iff_eq] at hc1; subst hc1
                rw [sigmaPE_one, pow_one] at heq
                simp only [bne_iff_ne, ne_eq] at hok
                exact close_c1 (by omega) hdef heq hok
              · rw [if_neg hc1] at hok
                by_cases hc2 : (c == 2) = true
                · rw [if_pos hc2] at hok
                  simp only [beq_iff_eq] at hc2; subst hc2
                  rw [sigmaPE_two, show r ^ 2 = r * r by ring] at heq
                  simp only [bne_iff_ne, ne_eq] at hok
                  exact close_c2 hsm6 hdef heq hok
                · rw [if_neg hc2] at hok
                  have hc3 : c = 3 := by
                    simp only [beq_iff_eq] at hc1 hc2
                    rcases hc with rfl | rfl | rfl
                    · exact absurd rfl hc1
                    · exact absurd rfl hc2
                    · rfl
                  subst hc3
                  rw [sigmaPE_three, show r ^ 3 = r * r * r by ring] at heq
                  simp only [bne_iff_ne, ne_eq] at hok
                  exact close_c3 hsm6 hdef heq hok
          · exact ih hchk.2 (isSorted_tail hsort) hrest

private def checkPQ (Mp Sp a b c : ℕ) (ps qs : List ℕ) : Bool :=
  match ps with
  | [] => true
  | p :: rest =>
    if 545 < p then true
    else
      let pa := p ^ a
      let sp := Sp * sigmaPE p a
      let mvp := Mp * pa
      let ok :=
        if mvp ≤ sp then true
        else if sp * (p + 2) * (p + 4) ≤ mvp * (p + 1) * (p + 3) then true
        else checkQ Mp Sp a b c p sp mvp (mvp - sp) qs
      ok && checkPQ Mp Sp a b c rest qs

private lemma checkPQ_sound {Mp Sp a b c : ℕ} {ps qs : List ℕ}
    (hchk : checkPQ Mp Sp a b c ps qs = true)
    (hps_sort : isSorted ps = true) (hqs_sort : isSorted qs = true)
    {p q r : ℕ} (hp_mem : p ∈ ps) (hq_mem : q ∈ qs)
    (hp197 : 197 ≤ p) (hp545 : p ≤ 545) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (hc : c = 1 ∨ c = 2 ∨ c = 3)
    (hSp6 : 6 ≤ Sp)
    (hlt : 3 * Mp * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hdef : Sp * sigmaPE p a * sigmaPE q b < Mp * p ^ a * q ^ b)
    (heq : Sp * sigmaPE p a * sigmaPE q b * sigmaPE r c = Mp * p ^ a * q ^ b * r ^ c + 5) : False := by
  induction ps with
  | nil => cases hp_mem
  | cons p0 rest ih =>
    unfold checkPQ at hchk
    by_cases h545 : 545 < p0
    · have hle : p0 ≤ p := by
        rcases List.mem_cons.mp hp_mem with rfl | hrest
        · exact le_refl _
        · exact isSorted_head_le hps_sort p hrest
      omega
    · rw [if_neg h545] at hchk
      dsimp only at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hp_mem with rfl | hrest
      · have hok := hchk.1
        have hqb_le : q ^ b ≤ sigmaPE q b := sigmaPE_ge_pow q b
        have hq_pos' : 0 < q := by omega
        have hq_pos : 0 < q ^ b := by positivity
        have hsp_lt : Sp * sigmaPE p a < Mp * p ^ a := by
          have h1 : Sp * sigmaPE p a * q ^ b < Mp * p ^ a * q ^ b :=
            lt_of_le_of_lt (Nat.mul_le_mul_left _ hqb_le) hdef
          exact Nat.lt_of_mul_lt_mul_right h1
        have hab : Mp * p ^ a * q ^ b * r ^ c < Sp * sigmaPE p a * sigmaPE q b * sigmaPE r c := by
          omega
        have hsp_p := sp_p_ub (by omega) hqlt hrlt hab
        by_cases h1 : Mp * p ^ a ≤ Sp * sigmaPE p a
        · exact absurd hsp_lt (not_lt_of_ge h1)
        · rw [if_neg h1] at hok
          by_cases h2 : Sp * sigmaPE p a * (p + 2) * (p + 4) ≤ Mp * p ^ a * (p + 1) * (p + 3)
          · exact absurd hsp_p (not_lt_of_ge h2)
          · rw [if_neg h2] at hok
            have hdp_ub := dp_q_ub (by omega) hrlt hsp_lt hab
            have hsize : 3 * (Mp * p ^ a) * q ^ b * (q + 2) ^ c < 10 ^ 21 := by
              have hle : 3 * (Mp * p ^ a) * q ^ b * (q + 2) ^ c ≤ 3 * Mp * p ^ a * q ^ b * r ^ c := by
                have : 3 * (Mp * p ^ a) * q ^ b = 3 * Mp * p ^ a * q ^ b := by ring
                rw [this]
                exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrlt c)
              exact lt_of_le_of_lt hle hlt
            have hsm6 : 6 ≤ Sp * sigmaPE p a * sigmaPE q b := by
              have h1' : 1 ≤ sigmaPE p a := le_trans (Nat.one_le_pow a p (by omega)) (sigmaPE_ge_pow p a)
              have h2' : 1 ≤ sigmaPE q b := le_trans (Nat.one_le_pow b q (by omega)) (sigmaPE_ge_pow q b)
              have h3' : 1 ≤ sigmaPE p a * sigmaPE q b := Nat.mul_pos h1' h2'
              have h4' := Nat.mul_le_mul hSp6 h3'
              linarith
            exact checkQ_sound hok hqs_sort hq_mem hqlt hrlt hc hsm6 hdp_ub hsize hdef heq
      · exact ih hchk.2 (isSorted_tail hps_sort) hrest

private def checkPrefixBody (Mp Sp : ℕ) : Bool :=
  if 10 ^ 21 ≤ 3 * Mp * 197 * 199 * 211 then true
  else if Sp % 13 == 0 || Sp % 19 == 0 || Sp % 23 == 0 || Sp % 43 == 0 || Sp % 47 == 0 then true
  else if Mp ≤ Sp then false
  else if (Mp - Sp) ^ 6 * (10 ^ 21) ^ 2 ≤ (3 * Mp) ^ 2 * 64 * Sp ^ 6 then true
  else if (Mp - Sp) ^ 6 * (10 ^ 21) ^ 2 ≤ (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ 2 then
    checkPQ Mp Sp 1 1 1 gp1 gp1
  else if (Mp - Sp) ^ 6 * (10 ^ 21) ^ 2 ≤ (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ 4 then
    checkPQ Mp Sp 1 1 1 gp1 gp1 &&
    checkPQ Mp Sp 1 1 2 gp1 gp1 &&
    checkPQ Mp Sp 1 2 1 gp1 gp2 &&
    checkPQ Mp Sp 2 1 1 gp2 gp1
  else if (Mp - Sp) ^ 6 * (10 ^ 21) ^ 2 ≤ (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ 6 then
    checkPQ Mp Sp 1 1 1 gp1 gp1 &&
    checkPQ Mp Sp 1 1 2 gp1 gp1 &&
    checkPQ Mp Sp 1 2 1 gp1 gp2 &&
    checkPQ Mp Sp 2 1 1 gp2 gp1 &&
    checkPQ Mp Sp 1 1 3 gp1 gp1 &&
    checkPQ Mp Sp 1 2 2 gp1 gp2 &&
    checkPQ Mp Sp 1 3 1 gp1 gp3 &&
    checkPQ Mp Sp 2 1 2 gp2 gp1 &&
    checkPQ Mp Sp 2 2 1 gp2 gp2 &&
    checkPQ Mp Sp 3 1 1 gp3 gp1
  else false

private def checkPrefix (e19 e23 e43 e47 : ℕ) : Bool :=
  checkPrefixBody
    (65 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47)
    (56 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47)

private def checkShard (e19 : ℕ) (e23s : List ℕ) : Bool :=
  e23s.all fun e23 =>
    ([1, 2, 3, 4] : List ℕ).all fun e43 =>
      ([1, 2, 3, 4] : List ℕ).all fun e47 =>
        checkPrefix e19 e23 e43 e47

private lemma chk_e19_1a : checkShard 1 [1] = true := by decide +kernel
private lemma chk_e19_1b : checkShard 1 [2, 3, 4, 5] = true := by decide +kernel
private lemma chk_e19_2a : checkShard 2 [1] = true := by decide +kernel
private lemma chk_e19_2b : checkShard 2 [2, 3, 4, 5] = true := by decide +kernel
private lemma chk_e19_3  : checkShard 3 [1, 2, 3, 4, 5] = true := by decide +kernel
private lemma chk_e19_4  : checkShard 4 [1, 2, 3, 4, 5] = true := by decide +kernel
private lemma chk_e19_5  : checkShard 5 [1, 2, 3, 4, 5] = true := by decide +kernel

private lemma checkPrefix_all {e19 e23 e43 e47 : ℕ}
    (h19 : 1 ≤ e19 ∧ e19 ≤ 5) (h23 : 1 ≤ e23 ∧ e23 ≤ 5)
    (h43 : 1 ≤ e43 ∧ e43 ≤ 4) (h47 : 1 ≤ e47 ∧ e47 ≤ 4) :
    checkPrefix e19 e23 e43 e47 = true := by
  have hmem43 : e43 ∈ ([1, 2, 3, 4] : List ℕ) := by
    have : e43 = 1 ∨ e43 = 2 ∨ e43 = 3 ∨ e43 = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
  have hmem47 : e47 ∈ ([1, 2, 3, 4] : List ℕ) := by
    have : e47 = 1 ∨ e47 = 2 ∨ e47 = 3 ∨ e47 = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
  have extract : ∀ e19' (l : List ℕ), checkShard e19' l = true → e23 ∈ l →
      checkPrefix e19' e23 e43 e47 = true := by
    intro e19' l hs hm
    have h1 := List.all_eq_true.mp hs e23 hm
    have h2 := List.all_eq_true.mp h1 e43 hmem43
    exact List.all_eq_true.mp h2 e47 hmem47
  have h19c : e19 = 1 ∨ e19 = 2 ∨ e19 = 3 ∨ e19 = 4 ∨ e19 = 5 := by omega
  have h23c : e23 = 1 ∨ e23 ∈ ([2, 3, 4, 5] : List ℕ) := by
    have : e23 = 1 ∨ e23 = 2 ∨ e23 = 3 ∨ e23 = 4 ∨ e23 = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
  have h23all : e23 ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
    rcases h23c with rfl | h
    · simp
    · simp [h]
  rcases h19c with rfl | rfl | rfl | rfl | rfl
  · rcases h23c with rfl | h
    · exact extract 1 [1] chk_e19_1a (by simp)
    · exact extract 1 [2, 3, 4, 5] chk_e19_1b h
  · rcases h23c with rfl | h
    · exact extract 2 [1] chk_e19_2a (by simp)
    · exact extract 2 [2, 3, 4, 5] chk_e19_2b h
  · exact extract 3 [1, 2, 3, 4, 5] chk_e19_3 h23all
  · exact extract 4 [1, 2, 3, 4, 5] chk_e19_4 h23all
  · exact extract 5 [1, 2, 3, 4, 5] chk_e19_5 h23all

private lemma checkPrefixBody_sound {Mp Sp p a q b r c : ℕ}
    (hchk : checkPrefixBody Mp Sp = true)
    (hp197 : 197 ≤ p) (hp545 : p ≤ 545) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hM_lt : 3 * Mp * 197 * 199 * 211 < 10 ^ 21)
    (hSp_mod : (Sp % 13 == 0 || Sp % 19 == 0 || Sp % 23 == 0 || Sp % 43 == 0 || Sp % 47 == 0) = false)
    (hSp_lt : Sp < Mp) (hSp6 : 6 ≤ Sp)
    (hlt : 3 * Mp * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hdef : Sp * sigmaPE p a * sigmaPE q b < Mp * p ^ a * q ^ b)
    (heq : Sp * sigmaPE p a * sigmaPE q b * sigmaPE r c = Mp * p ^ a * q ^ b * r ^ c + 5)
    (hp_mem1 : a = 1 → p ∈ gp1) (hp_mem2 : a = 2 → p ∈ gp2) (hp_mem3 : a = 3 → p ∈ gp3)
    (hq_mem1 : b = 1 → q ∈ gp1) (hq_mem2 : b = 2 → q ∈ gp2) (hq_mem3 : b = 3 → q ∈ gp3) : False := by
  have hamgm := amgm_generic hp197 hqlt hrlt ha hb hc hSp_lt hdef hlt
  unfold checkPrefixBody at hchk
  rw [if_neg (not_le_of_gt hM_lt), hSp_mod, if_neg (by decide), if_neg (not_le_of_gt hSp_lt)] at hchk
  by_cases h0 : (Mp - Sp) ^ 6 * (10 ^ 21) ^ 2 ≤ (3 * Mp) ^ 2 * 64 * Sp ^ 6
  · have hge : (3 * Mp) ^ 2 * 64 * Sp ^ 6 ≤ (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ (2 * (a + b + c - 3)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    exact absurd (le_trans h0 hge) (not_le_of_gt hamgm)
  · rw [if_neg h0] at hchk
    by_cases h1 : (Mp - Sp) ^ 6 * (10 ^ 21) ^ 2 ≤ (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ 2
    · rw [if_pos h1] at hchk
      have hs3 : a + b + c = 3 := by
        by_contra hne
        have hge1 : 2 ≤ 2 * (a + b + c - 3) := by clear * - ha hb hc hne; omega
        have hge : (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ 2 ≤
            (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ (2 * (a + b + c - 3)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hge1)
        exact absurd (le_trans h1 hge) (not_le_of_gt hamgm)
      have ha1 : a = 1 := by clear * - ha hb hc hs3; omega
      have hb1 : b = 1 := by clear * - ha hb hc hs3; omega
      have hc1 : c = 1 := by clear * - ha hb hc hs3; omega
      subst ha1; subst hb1; subst hc1
      exact checkPQ_sound hchk gp1_sorted gp1_sorted (hp_mem1 rfl) (hq_mem1 rfl)
        hp197 hp545 hqlt hrlt (Or.inl rfl) hSp6 hlt hdef heq
    · rw [if_neg h1] at hchk
      by_cases h2 : (Mp - Sp) ^ 6 * (10 ^ 21) ^ 2 ≤ (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ 4
      · rw [if_pos h2] at hchk
        have hs4 : a + b + c ≤ 4 := by
          by_contra hgt
          have hge2 : 4 ≤ 2 * (a + b + c - 3) := by clear * - ha hb hc hgt; omega
          have hge : (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ 4 ≤
              (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ (2 * (a + b + c - 3)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hge2)
          exact absurd (le_trans h2 hge) (not_le_of_gt hamgm)
        simp only [Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨⟨c111, c112⟩, c121⟩, c211⟩
        have hcases :
            (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) ∨
            (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 1) := by
          clear * - ha hb hc hs4; omega
        rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact checkPQ_sound c111 gp1_sorted gp1_sorted (hp_mem1 rfl) (hq_mem1 rfl)
            hp197 hp545 hqlt hrlt (Or.inl rfl) hSp6 hlt hdef heq
        · exact checkPQ_sound c112 gp1_sorted gp1_sorted (hp_mem1 rfl) (hq_mem1 rfl)
            hp197 hp545 hqlt hrlt (Or.inr (Or.inl rfl)) hSp6 hlt hdef heq
        · exact checkPQ_sound c121 gp1_sorted gp2_sorted (hp_mem1 rfl) (hq_mem2 rfl)
            hp197 hp545 hqlt hrlt (Or.inl rfl) hSp6 hlt hdef heq
        · exact checkPQ_sound c211 gp2_sorted gp1_sorted (hp_mem2 rfl) (hq_mem1 rfl)
            hp197 hp545 hqlt hrlt (Or.inl rfl) hSp6 hlt hdef heq
      · rw [if_neg h2] at hchk
        by_cases h3 : (Mp - Sp) ^ 6 * (10 ^ 21) ^ 2 ≤ (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ 6
        · rw [if_pos h3] at hchk
          have hs5 : a + b + c ≤ 5 := by
            by_contra hgt
            have hge3 : 6 ≤ 2 * (a + b + c - 3) := by clear * - ha hb hc hgt; omega
            have hge : (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ 6 ≤
                (3 * Mp) ^ 2 * 64 * Sp ^ 6 * 197 ^ (2 * (a + b + c - 3)) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hge3)
            exact absurd (le_trans h3 hge) (not_le_of_gt hamgm)
          simp only [Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨c111, c112⟩, c121⟩, c211⟩, c113⟩, c122⟩, c131⟩, c212⟩, c221⟩, c311⟩
          have hcases :
              (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 1 ∧ c = 3) ∨
              (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 1 ∧ b = 3 ∧ c = 1) ∨
              (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨
              (a = 3 ∧ b = 1 ∧ c = 1) := by
            clear * - ha hb hc hs5; omega
          rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact checkPQ_sound c111 gp1_sorted gp1_sorted (hp_mem1 rfl) (hq_mem1 rfl)
              hp197 hp545 hqlt hrlt (Or.inl rfl) hSp6 hlt hdef heq
          · exact checkPQ_sound c112 gp1_sorted gp1_sorted (hp_mem1 rfl) (hq_mem1 rfl)
              hp197 hp545 hqlt hrlt (Or.inr (Or.inl rfl)) hSp6 hlt hdef heq
          · exact checkPQ_sound c113 gp1_sorted gp1_sorted (hp_mem1 rfl) (hq_mem1 rfl)
              hp197 hp545 hqlt hrlt (Or.inr (Or.inr rfl)) hSp6 hlt hdef heq
          · exact checkPQ_sound c121 gp1_sorted gp2_sorted (hp_mem1 rfl) (hq_mem2 rfl)
              hp197 hp545 hqlt hrlt (Or.inl rfl) hSp6 hlt hdef heq
          · exact checkPQ_sound c122 gp1_sorted gp2_sorted (hp_mem1 rfl) (hq_mem2 rfl)
              hp197 hp545 hqlt hrlt (Or.inr (Or.inl rfl)) hSp6 hlt hdef heq
          · exact checkPQ_sound c131 gp1_sorted gp3_sorted (hp_mem1 rfl) (hq_mem3 rfl)
              hp197 hp545 hqlt hrlt (Or.inl rfl) hSp6 hlt hdef heq
          · exact checkPQ_sound c211 gp2_sorted gp1_sorted (hp_mem2 rfl) (hq_mem1 rfl)
              hp197 hp545 hqlt hrlt (Or.inl rfl) hSp6 hlt hdef heq
          · exact checkPQ_sound c212 gp2_sorted gp1_sorted (hp_mem2 rfl) (hq_mem1 rfl)
              hp197 hp545 hqlt hrlt (Or.inr (Or.inl rfl)) hSp6 hlt hdef heq
          · exact checkPQ_sound c221 gp2_sorted gp2_sorted (hp_mem2 rfl) (hq_mem2 rfl)
              hp197 hp545 hqlt hrlt (Or.inl rfl) hSp6 hlt hdef heq
          · exact checkPQ_sound c311 gp3_sorted gp1_sorted (hp_mem3 rfl) (hq_mem1 rfl)
              hp197 hp545 hqlt hrlt (Or.inl rfl) hSp6 hlt hdef heq
        · rw [if_neg h3] at hchk; cases hchk

private lemma checkPrefix_sound {e19 e23 e43 e47 p a q b r c : ℕ}
    (hchk : checkPrefix e19 e23 e43 e47 = true)
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he43 : 1 ≤ e43) (he47 : 1 ≤ e47)
    (hp : p.Prime) (hq : q.Prime) (hp_odd : Odd p) (hq_odd : Odd q)
    (hp197 : 197 ≤ p) (hp545 : p ≤ 545) (hqlt : p + 2 ≤ q) (hq5117 : q ≤ 5117)
    (hrlt : q + 2 ≤ r) (hr211 : 211 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hlt : 3 * (65 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hdef : (56 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47) *
        sigmaPE p a * sigmaPE q b <
      (65 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) * p ^ a * q ^ b)
    (heq : (56 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47) *
        sigmaPE p a * sigmaPE q b * sigmaPE r c =
      (65 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) * p ^ a * q ^ b * r ^ c + 5) : False := by
  set Mp := 65 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47
  set Sp := 56 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47
  have hpa_ge : 197 ≤ p ^ a := le_trans hp197 (by calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ a := Nat.pow_le_pow_right (by clear * - hp197; omega) ha)
  have hqb_ge : 199 ≤ q ^ b := le_trans (by clear * - hp197 hqlt; omega : 199 ≤ q) (by calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ b := Nat.pow_le_pow_right (by clear * - hp197 hqlt; omega) hb)
  have hrc_ge : 211 ≤ r ^ c := le_trans hr211 (by calc r = r ^ 1 := (pow_one r).symm
    _ ≤ r ^ c := Nat.pow_le_pow_right (by clear * - hr211; omega) hc)
  have hM_lt : 3 * Mp * 197 * 199 * 211 < 10 ^ 21 := by
    have h1 := Nat.mul_le_mul_left (3 * Mp) hpa_ge
    have h2 := Nat.mul_le_mul h1 hqb_ge
    have h3 := Nat.mul_le_mul h2 hrc_ge
    exact lt_of_le_of_lt h3 hlt
  set B := Mp * p ^ a * q ^ b * r ^ c
  have h13B : 13 ∣ B := by
    have : (13 : ℕ) ∣ 65 := by norm_num
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this _) _) _) _) _) _) _
  have h19B : 19 ∣ B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 19 (by clear * - he19; omega)) _) _) _) _) _) _) _
  have h23B : 23 ∣ B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 23 (by clear * - he23; omega)) _) _) _) _) _) _
  have h43B : 43 ∣ B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 43 (by clear * - he43; omega)) _) _) _) _) _
  have h47B : 47 ∣ B :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 47 (by clear * - he47; omega)) _) _) _) _
  have hndSp : ∀ d, d ∣ B → ¬ d ∣ 5 → ¬ d ∣ Sp := fun d hdB hnd5 hdSp => by
    have hdA : d ∣ Sp * sigmaPE p a * sigmaPE q b * sigmaPE r c :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdSp _) _) _
    rw [heq] at hdA
    exact hnd5 ((Nat.dvd_add_right hdB).mp hdA)
  have hSp_mod : (Sp % 13 == 0 || Sp % 19 == 0 || Sp % 23 == 0 || Sp % 43 == 0 || Sp % 47 == 0) = false := by
    by_contra h
    have htrue : (Sp % 13 == 0 || Sp % 19 == 0 || Sp % 23 == 0 || Sp % 43 == 0 || Sp % 47 == 0) = true := by
      cases hval : (Sp % 13 == 0 || Sp % 19 == 0 || Sp % 23 == 0 || Sp % 43 == 0 || Sp % 47 == 0)
      · exact absurd hval h
      · rfl
    simp only [Bool.or_eq_true, beq_iff_eq] at htrue
    rcases htrue with (((h13 | h19) | h23) | h43) | h47
    · exact hndSp 13 h13B (by decide) (Nat.dvd_of_mod_eq_zero h13)
    · exact hndSp 19 h19B (by decide) (Nat.dvd_of_mod_eq_zero h19)
    · exact hndSp 23 h23B (by decide) (Nat.dvd_of_mod_eq_zero h23)
    · exact hndSp 43 h43B (by decide) (Nat.dvd_of_mod_eq_zero h43)
    · exact hndSp 47 h47B (by decide) (Nat.dvd_of_mod_eq_zero h47)
  have hSp_lt : Sp < Mp := by
    have h1 : p ^ a * q ^ b ≤ sigmaPE p a * sigmaPE q b :=
      Nat.mul_le_mul (sigmaPE_ge_pow p a) (sigmaPE_ge_pow q b)
    have h2 : Sp * (p ^ a * q ^ b) < Mp * (p ^ a * q ^ b) := by
      have hle : Sp * (p ^ a * q ^ b) ≤ Sp * sigmaPE p a * sigmaPE q b :=
        calc Sp * (p ^ a * q ^ b) ≤ Sp * (sigmaPE p a * sigmaPE q b) := Nat.mul_le_mul_left Sp h1
          _ = Sp * sigmaPE p a * sigmaPE q b := by ring
      have heqM : Mp * (p ^ a * q ^ b) = Mp * p ^ a * q ^ b := by ring
      rw [heqM]
      exact lt_of_le_of_lt hle hdef
    exact Nat.lt_of_mul_lt_mul_right h2
  have hSp6 : 6 ≤ Sp := by
    have h1 : 1 ≤ sigmaPE 19 e19 := le_trans (Nat.one_le_pow _ _ (by norm_num)) (sigmaPE_ge_pow 19 e19)
    have h2 : 1 ≤ sigmaPE 23 e23 := le_trans (Nat.one_le_pow _ _ (by norm_num)) (sigmaPE_ge_pow 23 e23)
    have h3 : 1 ≤ sigmaPE 43 e43 := le_trans (Nat.one_le_pow _ _ (by norm_num)) (sigmaPE_ge_pow 43 e43)
    have h4 : 1 ≤ sigmaPE 47 e47 := le_trans (Nat.one_le_pow _ _ (by norm_num)) (sigmaPE_ge_pow 47 e47)
    have hprod : 1 ≤ sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
    have : 56 * 1 ≤ 56 * (sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47) :=
      Nat.mul_le_mul_left 56 hprod
    have hSp_eq : Sp = 56 * (sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47) := by
      dsimp only [Sp]; ring
    rw [hSp_eq]
    exact le_trans (by norm_num) this
  have hgp : goodF a p = true :=
    goodF_of_eq h13B h19B h23B h43B h47B heq
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hgq : goodF b q = true :=
    goodF_of_eq h13B h19B h23B h43B h47B heq
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hp_mem1 : a = 1 → p ∈ gp1 := fun ha1 => by
    subst ha1; exact mem_gp1 hp hp_odd hgp hp197 (by clear * - hp545; omega)
  have hp_mem2 : a = 2 → p ∈ gp2 := fun ha2 => by
    subst ha2; exact mem_gp2 hp hp_odd hgp hp197 (by clear * - hp545; omega)
  have hp_mem3 : a = 3 → p ∈ gp3 := fun ha3 => by
    subst ha3; exact mem_gp3 hp hp_odd hgp hp197 (by clear * - hp545; omega)
  have hq_mem1 : b = 1 → q ∈ gp1 := fun hb1 => by
    subst hb1; exact mem_gp1 hq hq_odd hgq (by clear * - hp197 hqlt; omega) hq5117
  have hq_mem2 : b = 2 → q ∈ gp2 := fun hb2 => by
    subst hb2; exact mem_gp2 hq hq_odd hgq (by clear * - hp197 hqlt; omega) hq5117
  have hq_mem3 : b = 3 → q ∈ gp3 := fun hb3 => by
    subst hb3; exact mem_gp3 hq hq_odd hgq (by clear * - hp197 hqlt; omega) hq5117
  unfold checkPrefix at hchk
  exact checkPrefixBody_sound (Mp := Mp) (Sp := Sp) hchk hp197 hp545 hqlt hrlt ha hb hc hM_lt hSp_mod hSp_lt hSp6
    hlt hdef heq hp_mem1 hp_mem2 hp_mem3 hq_mem1 hq_mem2 hq_mem3

/- ### 7. Assemble `close_excess_30`, unpack `H3`, and prove `OMA.solution` -/

private lemma close_excess_30 {e19 e23 e43 e47 p a q b r c : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he43 : 1 ≤ e43) (he47 : 1 ≤ e47)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q)
    (hp197 : 197 ≤ p) (hqlt : p + 2 ≤ q) (hrlt : q + 2 ≤ r) (hr211 : 211 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlt : 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c < 10 ^ 21)
    (hdef : ∀ d ∈ (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c).properDivisors, d.Deficient)
    (hsigE :
      let n := 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c
      ∑ d ∈ n.divisors, d = 2 * n + 30) : False := by
  have hsig_form := sig_n_formula (e19 := e19) (e23 := e23) (e43 := e43) (e47 := e47)
    (a := a) (b := b) (c := c) hp hq hr hp197 hqlt hrlt
  have hpa_ge : 197 ≤ p ^ a := le_trans hp197 (by calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha)
  have hqb_ge : 199 ≤ q ^ b := le_trans (by omega : 199 ≤ q) (by calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb)
  have hrc_ge : 211 ≤ r ^ c := le_trans hr211 (by calc r = r ^ 1 := (pow_one r).symm
    _ ≤ r ^ c := Nat.pow_le_pow_right (by omega) hc)
  have hM_lt : 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 197 * 199 * 211 < 10 ^ 21 := by
    have h1 := Nat.mul_le_mul_left (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) hpa_ge
    have h2 := Nat.mul_le_mul h1 hqb_ge
    have h3 := Nat.mul_le_mul h2 hrc_ge
    exact lt_of_le_of_lt h3 hlt
  have h19_ge : 19 ≤ 19 ^ e19 := by calc 19 = 19 ^ 1 := by norm_num
    _ ≤ 19 ^ e19 := Nat.pow_le_pow_right (by norm_num) he19
  have h23_ge : 23 ≤ 23 ^ e23 := by calc 23 = 23 ^ 1 := by norm_num
    _ ≤ 23 ^ e23 := Nat.pow_le_pow_right (by norm_num) he23
  have h43_ge : 43 ≤ 43 ^ e43 := by calc 43 = 43 ^ 1 := by norm_num
    _ ≤ 43 ^ e43 := Nat.pow_le_pow_right (by norm_num) he43
  have h47_ge : 47 ≤ 47 ^ e47 := by calc 47 = 47 ^ 1 := by norm_num
    _ ≤ 47 ^ e47 := Nat.pow_le_pow_right (by norm_num) he47
  have he19_le : e19 ≤ 5 := by
    by_contra h
    have hge : 19 ^ 6 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 195 * 19 ^ 6 * 23 * 43 * 47 * 197 * 199 * 211 ≤
        195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 197 * 199 * 211 :=
      Nat.mul_le_mul_right 211 (Nat.mul_le_mul_right 199 (Nat.mul_le_mul_right 197
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 195 hge) h23_ge) h43_ge) h47_ge)))
    have hbig : 10 ^ 21 ≤ 195 * 19 ^ 6 * 23 * 43 * 47 * 197 * 199 * 211 := by norm_num
    exact absurd (le_trans hbig h1) (not_le_of_gt hM_lt)
  have he23_le : e23 ≤ 5 := by
    by_contra h
    have hge : 23 ^ 6 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 195 * 19 * 23 ^ 6 * 43 * 47 * 197 * 199 * 211 ≤
        195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 197 * 199 * 211 :=
      Nat.mul_le_mul_right 211 (Nat.mul_le_mul_right 199 (Nat.mul_le_mul_right 197
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 195 h19_ge) hge) h43_ge) h47_ge)))
    have hbig : 10 ^ 21 ≤ 195 * 19 * 23 ^ 6 * 43 * 47 * 197 * 199 * 211 := by norm_num
    exact absurd (le_trans hbig h1) (not_le_of_gt hM_lt)
  have he43_le : e43 ≤ 4 := by
    by_contra h
    have hge : 43 ^ 5 ≤ 43 ^ e43 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 195 * 19 * 23 * 43 ^ 5 * 47 * 197 * 199 * 211 ≤
        195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 197 * 199 * 211 :=
      Nat.mul_le_mul_right 211 (Nat.mul_le_mul_right 199 (Nat.mul_le_mul_right 197
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 195 h19_ge) h23_ge) hge) h47_ge)))
    have hbig : 10 ^ 21 ≤ 195 * 19 * 23 * 43 ^ 5 * 47 * 197 * 199 * 211 := by norm_num
    exact absurd (le_trans hbig h1) (not_le_of_gt hM_lt)
  have he47_le : e47 ≤ 4 := by
    by_contra h
    have hge : 47 ^ 5 ≤ 47 ^ e47 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 195 * 19 * 23 * 43 * 47 ^ 5 * 197 * 199 * 211 ≤
        195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * 197 * 199 * 211 :=
      Nat.mul_le_mul_right 211 (Nat.mul_le_mul_right 199 (Nat.mul_le_mul_right 197
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 195 h19_ge) h23_ge) h43_ge) hge)))
    have hbig : 10 ^ 21 ≤ 195 * 19 * 23 * 43 * 47 ^ 5 * 197 * 199 * 211 := by norm_num
    exact absurd (le_trans hbig h1) (not_le_of_gt hM_lt)
  -- Deficiency of m = n / r^c
  have hm_def_gen :
      336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
        sigmaPE p a * sigmaPE q b <
      2 * (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b) := by
    set m := 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b
    have hp_pos : 0 < p := by omega
    have hq_pos : 0 < q := by omega
    have hm_pos : 0 < m := by positivity
    have hm_lt : m < m * r ^ c := by
      have : 1 < r ^ c := by omega
      nlinarith
    have hdef_m := def_lt_sigma hdef ⟨r ^ c, rfl⟩ hm_lt
    have hp19 : Nat.Prime 19 := by norm_num
    have hp23 : Nat.Prime 23 := by norm_num
    have hp43 : Nat.Prime 43 := by norm_num
    have hp47 : Nat.Prime 47 := by norm_num
    have hnd19 : ¬ 19 ∣ 195 := by norm_num
    have hnd23 : ¬ 23 ∣ 195 * 19 ^ e19 :=
      ndvd_mul2 hp23 (by norm_num) (ndvd_pow hp23 hp19 (by omega) e19)
    have hnd43 : ¬ 43 ∣ 195 * 19 ^ e19 * 23 ^ e23 :=
      ndvd_mul2 hp43 (ndvd_mul2 hp43 (by norm_num) (ndvd_pow hp43 hp19 (by omega) e19))
        (ndvd_pow hp43 hp23 (by omega) e23)
    have hnd47 : ¬ 47 ∣ 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 :=
      ndvd_mul2 hp47 (ndvd_mul2 hp47 (ndvd_mul2 hp47 (by norm_num) (ndvd_pow hp47 hp19 (by omega) e19))
        (ndvd_pow hp47 hp23 (by omega) e23)) (ndvd_pow hp47 hp43 (by omega) e43)
    have hndp : ¬ p ∣ 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 :=
      ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (ndvd_195 hp (by omega))
        (ndvd_pow hp hp19 (by omega) e19)) (ndvd_pow hp hp23 (by omega) e23))
        (ndvd_pow hp hp43 (by omega) e43)) (ndvd_pow hp hp47 (by omega) e47)
    have hndq : ¬ q ∣ 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a :=
      ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_195 hq (by omega))
        (ndvd_pow hq hp19 (by omega) e19)) (ndvd_pow hq hp23 (by omega) e23))
        (ndvd_pow hq hp43 (by omega) e43)) (ndvd_pow hq hp47 (by omega) e47))
        (ndvd_pow hq hp (by omega) a)
    have hsig_m : ∑ d ∈ m.divisors, d =
        336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
          sigmaPE p a * sigmaPE q b := by
      dsimp only [m]
      rw [sig_mul_pow hq hndq b, sig_mul_pow hp hndp a, sig_mul_pow hp47 hnd47 e47,
          sig_mul_pow hp43 hnd43 e43, sig_mul_pow hp23 hnd23 e23, sig_mul_pow hp19 hnd19 e19, sigma_195]
    rw [hsig_m] at hdef_m
    exact hdef_m
  -- Rewrite main equation and divide by 6
  have heq_main :
      336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
        sigmaPE p a * sigmaPE q b * sigmaPE r c =
      2 * (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c) + 30 := by
    dsimp only at hsigE
    rw [hsig_form] at hsigE
    exact hsigE
  have hab : 2 * (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c) <
      336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
        sigmaPE p a * sigmaPE q b * sigmaPE r c := by linarith
  rcases univ_p_q_bounds hp_odd hq_odd hp197 hqlt hrlt hab with ⟨hp545, hq5117⟩
  have hlt' : 3 * (65 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) * p ^ a * q ^ b * r ^ c < 10 ^ 21 := by
    have : 3 * (65 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) * p ^ a * q ^ b * r ^ c =
        195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c := by ring
    rw [this]; exact hlt
  have hdef' : (56 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47) *
        sigmaPE p a * sigmaPE q b <
      (65 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) * p ^ a * q ^ b := by
    have hL : 6 * ((56 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47) *
        sigmaPE p a * sigmaPE q b) =
        336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
          sigmaPE p a * sigmaPE q b := by ring
    have hR : 6 * ((65 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) * p ^ a * q ^ b) =
        2 * (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b) := by ring
    linarith
  have heq' : (56 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47) *
        sigmaPE p a * sigmaPE q b * sigmaPE r c =
      (65 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) * p ^ a * q ^ b * r ^ c + 5 := by
    have hL : 6 * ((56 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47) *
        sigmaPE p a * sigmaPE q b * sigmaPE r c) =
        336 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE 47 e47 *
          sigmaPE p a * sigmaPE q b * sigmaPE r c := by ring
    have hR : 6 * ((65 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47) * p ^ a * q ^ b * r ^ c + 5) =
        2 * (195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c) + 30 := by ring
    linarith
  have hchk := checkPrefix_all ⟨he19, he19_le⟩ ⟨he23, he23_le⟩ ⟨he43, he43_le⟩ ⟨he47, he47_le⟩
  exact checkPrefix_sound hchk he19 he23 he43 he47 hp hq hp_odd hq_odd
    hp197 hp545 hqlt hq5117 hrlt hr211 ha hb hc hlt' hdef' heq'

private lemma h3_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro xs ys hspec _hp n hlt hw hdef
  rcases hspec with ⟨hfor, hfold, hlen⟩
  rcases xs with _ | ⟨⟨r0, f0⟩, xs1⟩; · cases hfor
  rcases xs1 with _ | ⟨⟨r1, f1⟩, xs2⟩; · cases hfor with | cons _ h => cases h
  rcases xs2 with _ | ⟨⟨r2, f2⟩, xs3⟩
  · cases hfor with | cons _ h => cases h with | cons _ h => cases h
  rcases xs3 with _ | ⟨⟨r3, e19⟩, xs4⟩
  · cases hfor with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs4 with _ | ⟨⟨r4, e23⟩, xs5⟩
  · cases hfor with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs5 with _ | ⟨⟨r5, e43⟩, xs6⟩
  · cases hfor with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs6 with _ | ⟨⟨r6, e47⟩, xs7⟩
  · cases hfor with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases xs7 with _ | ⟨_, _⟩
  swap
  · cases hfor with
    | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  rcases List.forall₂_cons.mp hfor with ⟨⟨_, hr0, _, hf0⟩, hfor1⟩
  rcases List.forall₂_cons.mp hfor1 with ⟨⟨_, hr1, _, hf1⟩, hfor2⟩
  rcases List.forall₂_cons.mp hfor2 with ⟨⟨_, hr2, _, hf2⟩, hfor3⟩
  rcases List.forall₂_cons.mp hfor3 with ⟨⟨_, hr3, he19, _⟩, hfor4⟩
  rcases List.forall₂_cons.mp hfor4 with ⟨⟨_, hr4, he23, _⟩, hfor5⟩
  rcases List.forall₂_cons.mp hfor5 with ⟨⟨_, hr5, he43, _⟩, hfor6⟩
  rcases List.forall₂_cons.mp hfor6 with ⟨⟨_, hr6, he47, _⟩, _⟩
  dsimp only at hr0 hf0 hr1 hf1 hr2 hf2 hr3 he19 hr4 he23 hr5 he43 hr6 he47
  have hf0_eq : f0 = 1 := (hf0 rfl).symm
  have hf1_eq : f1 = 1 := (hf1 rfl).symm
  have hf2_eq : f2 = 1 := (hf2 rfl).symm
  subst hr0; subst hf0_eq; subst hr1; subst hf1_eq; subst hr2; subst hf2_eq
  subst hr3; subst hr4; subst hr5; subst hr6
  rcases ys with _ | ⟨⟨p, a⟩, ys1⟩; · simp at hlen
  rcases ys1 with _ | ⟨⟨q, b⟩, ys2⟩; · simp at hlen
  rcases ys2 with _ | ⟨⟨r, c⟩, ys3⟩; · simp at hlen
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hlen
  dsimp only [List.foldr] at hfold
  rcases hfold with ⟨hp195, _, hp, hp_odd, ha, hqlt, _, hq, hq_odd, hb, hrlt, _, hr, hr_odd, hc, _⟩
  have hp197 : 197 ≤ p := prime_ge_197 hp hp195
  have hr211 : 211 ≤ r := prime_ge_211 hr (by omega)
  have hn_eq : n = 195 * 19 ^ e19 * 23 ^ e23 * 43 ^ e43 * 47 ^ e47 * p ^ a * q ^ b * r ^ c := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn_eq] at hlt hw hdef
  have hsigE := force_excess_30 he19 he23 he43 he47 hp hq hr hp_odd hq_odd hr_odd
    hp197 hqlt hrlt hr211 ha hb hc hlt hw hdef
  exact close_excess_30 he19 he23 he43 he47 hp hq hr hp_odd hq_odd
    hp197 hqlt hrlt hr211 ha hb hc hlt hdef hsigE

end Erdos470Cutoff195H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 :=
  Erdos470Cutoff195H3.h3_proof
