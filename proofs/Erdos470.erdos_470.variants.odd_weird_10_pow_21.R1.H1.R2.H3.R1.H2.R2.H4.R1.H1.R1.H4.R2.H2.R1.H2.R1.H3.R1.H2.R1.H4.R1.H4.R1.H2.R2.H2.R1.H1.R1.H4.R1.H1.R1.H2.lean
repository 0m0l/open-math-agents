import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.R2.H2.R1.H1.R1.H4.R1.H1.R1.H2
-- Credit: @para1lel

/-
Proof of hypothesis H2 closing `[(3,4,true),(5,2,false),(23,1,false)]` with `next = 69`,
four remaining primes, and bound `10^21`.

1. Abundance `2 * n < sigma(n)` combined with `sigma(81 * 5^a * 23^u) / (81 * 5^a * 23^u) < 13915 / 7128`
   forces `14256 * (p - 1)^4 < 13915 * p^4`, hence `p < 167`.
2. We prove `GoodCov (81 * 5^a) R` with `2 * (81 * 5^a) <= 3 * R` (missing sums in `{2, 7, 11, 22}`)
   for all `a >= 2` by lifting base `2025 = 3^4 * 5^2`, `10125`, `50625`, and stepping by `125 = 5^3`,
   then lift across `23^u, p^b, q^c, r^d` to obtain `GoodCov M3 R3` with `2 * M3 <= 3 * R3`.
3. If `R3 < 22 + 2 * s`, then `M3 <= 54772255783` forces `a = 2, u = b = c = d = 1` and
   `p * q * r <= 1176001`, which is ruled out by a certified check over all surviving `(p, q, r)`.
4. Otherwise `22 + 2 * s <= R3`, so lifting across `s^e` yields `GoodCov n R4` with `2 * n <= 3 * R4`.
   Proper-divisor deficiency of `M3 = n / s^e` forces `0 < E = sigma(n) - 2 * n <= R4` and `E < n`,
   hence `E in {2, 7, 11, 22}`.
5. Since `3, 5, 23` divide `n` and none divides `{2, 7, 11, 22}`, none divides `sigma(n)`,
   forcing `u in {2, 4, 6}` and `a in {2, 4, 6, 8, 10, 12}`.
6. A certified bounded recursive search discharges all surviving `(a, u, p, b, q, c, r, d)` prefixes
   in `O(1)` per leaf via the exact last-prime equations for `e = 1` (even `E in {2, 22}`) and `e >= 2`.
-/

namespace OMA.E470R2H2

open Finset

private def B : ℕ := 10 ^ 21

/- ### Part 1: Divisor subset-sum coverage and lifting -/

private def IsDivSum (n x : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ n.divisors ∧ ∑ d ∈ S, d = x

private lemma isDivSum_of_dvd {m n x : ℕ} (hmn : m ∣ n) (hn : n ≠ 0) (hx : IsDivSum m x) :
    IsDivSum n x := by
  obtain ⟨S, hS, hsum⟩ := hx
  exact ⟨S, hS.trans (Nat.divisors_subset_of_dvd hn hmn), hsum⟩

private def dpMask (ds : List ℕ) : ℕ :=
  ds.foldl (fun mask d => mask ||| (mask <<< d)) 1

private lemma testBit_or_shiftLeft (mask d x : ℕ) :
    (mask ||| (mask <<< d)).testBit x = true ↔
      mask.testBit x = true ∨ (d ≤ x ∧ mask.testBit (x - d) = true) := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private lemma dpMask_foldl_subset (ds : List ℕ) (init : ℕ) (S0 : Finset ℕ)
    (hinit : ∀ x, init.testBit x = true → ∃ S, S ⊆ S0 ∧ ∑ d ∈ S, d = x)
    (hds_disj : ∀ d ∈ ds, d ∉ S0)
    (hds_nodup : ds.Nodup) :
    ∀ x, (ds.foldl (fun mask d => mask ||| (mask <<< d)) init).testBit x = true →
      ∃ S : Finset ℕ, (∀ d ∈ S, d ∈ S0 ∨ d ∈ ds) ∧ ∑ d ∈ S, d = x := by
  induction ds generalizing init S0 with
  | nil =>
    intro x hx
    obtain ⟨S, hS, hsum⟩ := hinit x hx
    exact ⟨S, fun d hd => Or.inl (hS hd), hsum⟩
  | cons d rest ih =>
    rw [List.nodup_cons] at hds_nodup
    obtain ⟨hd_not_rest, hrest_nodup⟩ := hds_nodup
    have hd_not_S0 : d ∉ S0 := hds_disj d (by simp)
    have hrec := ih (init ||| (init <<< d)) (insert d S0) ?_ ?_ hrest_nodup
    · intro x hx
      obtain ⟨S, hS, hsum⟩ := hrec x hx
      refine ⟨S, ?_, hsum⟩
      intro y hy
      rcases hS y hy with hy' | hy'
      · rcases Finset.mem_insert.mp hy' with rfl | hy0
        · exact Or.inr (List.mem_cons_self)
        · exact Or.inl hy0
      · exact Or.inr (List.mem_cons_of_mem d hy')
    · intro x hx
      rw [testBit_or_shiftLeft] at hx
      rcases hx with hx | ⟨hdx, hxd⟩
      · obtain ⟨S, hS, hsum⟩ := hinit x hx
        exact ⟨S, hS.trans (Finset.subset_insert d S0), hsum⟩
      · obtain ⟨S, hS, hsum⟩ := hinit (x - d) hxd
        have hd_not_S : d ∉ S := fun h => hd_not_S0 (hS h)
        refine ⟨insert d S, Finset.insert_subset_insert d hS, ?_⟩
        rw [Finset.sum_insert hd_not_S, hsum]
        omega
    · intro y hy hyin
      rcases Finset.mem_insert.mp hyin with rfl | hy0
      · exact hd_not_rest hy
      · exact hds_disj y (List.mem_cons_of_mem d hy) hy0

private lemma dpMask_subset_sound {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (hx : (dpMask ds).testBit x = true) :
    ∃ S : Finset ℕ, (∀ d ∈ S, d ∈ ds) ∧ ∑ d ∈ S, d = x := by
  have hrec := dpMask_foldl_subset ds 1 ∅ ?_ (by simp) hnodup x hx
  · obtain ⟨S, hS, hsum⟩ := hrec
    exact ⟨S, fun d hd => (hS d hd).resolve_left (by simp), hsum⟩
  · intro y hy
    have hy0 : y = 0 := by
      by_contra hne
      have h1 : (1 : ℕ).testBit y = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 1 / 2 ^ y = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow hne)
        simp [this]
      rw [h1] at hy
      exact Bool.false_ne_true hy
    subst hy0
    exact ⟨∅, Finset.empty_subset _, by simp⟩

private lemma dpMask_sound {n : ℕ} {ds : List ℕ} (hsub : ∀ d ∈ ds, d ∈ n.divisors)
    (hnodup : ds.Nodup) {x : ℕ} (hx : (dpMask ds).testBit x = true) : IsDivSum n x := by
  obtain ⟨S, hS, hsum⟩ := dpMask_subset_sound hnodup hx
  exact ⟨S, fun d hd => hsub d (hS d hd), hsum⟩

private def divs2025Proper : List ℕ :=
  [1, 3, 5, 9, 15, 25, 27, 45, 75, 81, 135, 225, 405, 675]

private def divs405 : List ℕ :=
  [1, 3, 5, 9, 15, 27, 45, 81, 135, 405]

private def mask2025 : ℕ := dpMask divs2025Proper
private def mask405 : ℕ := dpMask divs405

private def checkBits2025 (m : ℕ) : ℕ → Bool
  | 0 => m.testBit 0
  | k + 1 =>
    (k + 1 == 2 || k + 1 == 7 || k + 1 == 11 || k + 1 == 22 || m.testBit (k + 1)) &&
      checkBits2025 m k

private def isBad405 (u : ℕ) : Bool :=
  u ∈ ([2, 7, 11, 22, 26, 34, 38, 67, 71, 79, 83, 103, 107, 115, 119,
        202, 206, 214, 218, 238, 242, 250, 254, 283, 287, 295, 299, 310, 314, 319] : List ℕ)

private def checkBits405 (m : ℕ) : ℕ → Bool
  | 0 => m.testBit 0
  | k + 1 => (isBad405 (k + 1) || m.testBit (k + 1)) && checkBits405 m k

private lemma checkBits2025_sound {m N : ℕ} (h : checkBits2025 m N = true) :
    ∀ x ≤ N, x ≠ 2 → x ≠ 7 → x ≠ 11 → x ≠ 22 → m.testBit x = true := by
  induction N with
  | zero =>
    intro x hx _ _ _ _
    have hx0 : x = 0 := by omega
    subst hx0
    exact h
  | succ k ih =>
    simp only [checkBits2025, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    intro x hx h2 h7 h11 h22
    rcases eq_or_lt_of_le hx with rfl | hlt
    · rcases h.1 with (((he | he) | he) | he) | hbit
      · exact absurd he h2
      · exact absurd he h7
      · exact absurd he h11
      · exact absurd he h22
      · exact hbit
    · exact ih h.2 x (by omega) h2 h7 h11 h22

private lemma checkBits405_sound {m N : ℕ} (h : checkBits405 m N = true) :
    ∀ x ≤ N, isBad405 x = false → m.testBit x = true := by
  induction N with
  | zero =>
    intro x hx _
    have hx0 : x = 0 := by omega
    subst hx0
    exact h
  | succ k ih =>
    simp only [checkBits405, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx hgood
    rcases eq_or_lt_of_le hx with rfl | hlt
    · rcases h.1 with hbad | hbit
      · rw [hgood] at hbad
        exact absurd hbad (by decide)
      · exact hbit
    · exact ih h.2 x (by omega) hgood

private lemma bits2025_ok : checkBits2025 mask2025 1703 = true := by decide +kernel
private lemma bits405_ok : checkBits405 mask405 321 = true := by decide +kernel

private def GoodCov (n R : ℕ) : Prop :=
  ∀ x ≤ R, x ≠ 2 → x ≠ 7 → x ≠ 11 → x ≠ 22 → IsDivSum n x

private lemma cov_2025_proper :
    ∀ x ≤ 1703, x ≠ 2 → x ≠ 7 → x ≠ 11 → x ≠ 22 →
      ∃ S : Finset ℕ, S ⊆ (2025 : ℕ).divisors ∧ 2025 ∉ S ∧ ∑ d ∈ S, d = x := by
  have hsub : ∀ d ∈ divs2025Proper, d ∈ (2025 : ℕ).divisors := by decide +kernel
  have hnot : 2025 ∉ divs2025Proper := by decide
  have hnodup : divs2025Proper.Nodup := by decide
  intro x hx h2 h7 h11 h22
  obtain ⟨S, hS, hsum⟩ :=
    dpMask_subset_sound hnodup (checkBits2025_sound bits2025_ok x hx h2 h7 h11 h22)
  exact ⟨S, fun d hd => hsub d (hS d hd), fun hmem => hnot (hS 2025 hmem), hsum⟩

private lemma goodCov_2025 : GoodCov 2025 1703 := by
  intro x hx h2 h7 h11 h22
  obtain ⟨S, hS, _, hsum⟩ := cov_2025_proper x hx h2 h7 h11 h22
  exact ⟨S, hS, hsum⟩

private lemma isDivSum_2025_add {v : ℕ} (hv : v ≤ 1703) (h2 : v ≠ 2) (h7 : v ≠ 7)
    (h11 : v ≠ 11) (h22 : v ≠ 22) : IsDivSum 2025 (2025 + v) := by
  obtain ⟨S, hS, hnot, hsum⟩ := cov_2025_proper v hv h2 h7 h11 h22
  have hmem : 2025 ∈ (2025 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dvd_refl 2025, by decide⟩
  refine ⟨insert 2025 S, Finset.insert_subset hmem hS, ?_⟩
  rw [Finset.sum_insert hnot, hsum]

private lemma cov_405 : ∀ x ≤ 321, isBad405 x = false → IsDivSum 405 x := by
  have hsub : ∀ d ∈ divs405, d ∈ (405 : ℕ).divisors := by decide
  have hnodup : divs405.Nodup := by decide
  intro x hx hgood
  exact dpMask_sound hsub hnodup (checkBits405_sound bits405_ok x hx hgood)

private lemma isDivSum_disjoint_shift {n m1 m2 q v u : ℕ} (hq : 0 < q) (hn : n ≠ 0)
    (hm1 : m1 ∣ n) (hm2 : q * m2 ∣ n)
    (hdisj : ∀ d ∈ m1.divisors, ¬ q ∣ d)
    (hv : IsDivSum m1 v) (hu : IsDivSum m2 u) :
    IsDivSum n (v + q * u) := by
  obtain ⟨S1, hS1, hsum1⟩ := hv
  obtain ⟨S2, hS2, hsum2⟩ := hu
  let S2' := S2.image (fun d => q * d)
  have hsub1 : S1 ⊆ n.divisors := hS1.trans (Nat.divisors_subset_of_dvd hn hm1)
  have hsub2 : S2' ⊆ n.divisors := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    have hd2 : d ∣ m2 := Nat.dvd_of_mem_divisors (hS2 hd)
    exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_left q hd2).trans hm2, hn⟩
  have hdj : Disjoint S1 S2' := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
    exact hdisj (q * d) (hS1 hy1) (dvd_mul_right q d)
  refine ⟨S1 ∪ S2', Finset.union_subset hsub1 hsub2, ?_⟩
  rw [Finset.sum_union hdj, hsum1, Finset.sum_image]
  · rw [← Finset.mul_sum, hsum2]
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hq hab

private lemma lift_interval_generic {n m1 m2 q RA RB : ℕ} (hq : 0 < q) (hn : n ≠ 0)
    (hm1 : m1 ∣ n) (hm2 : q * m2 ∣ n)
    (hdisj : ∀ d ∈ m1.divisors, ¬ q ∣ d)
    (hA : GoodCov m1 RA)
    (hB : ∀ u ≤ RB, IsDivSum m2 u ∨ (0 < u ∧ u < RB ∧ IsDivSum m2 (u - 1)))
    (hstep : 22 + 2 * q ≤ RA) :
    GoodCov n (q * RB + RA) := by
  intro x hx h2 h7 h11 h22
  by_cases hxA : x ≤ RA
  · exact isDivSum_of_dvd hm1 hn (hA x hxA h2 h7 h11 h22)
  · have hx23 : 23 ≤ x := by omega
    set u0 := min RB ((x - 23) / q)
    have hu0_le : u0 ≤ RB := min_le_left _ _
    have hqu0_le : q * u0 ≤ x - 23 := by
      have h1 : u0 ≤ (x - 23) / q := min_le_right _ _
      calc q * u0 ≤ q * ((x - 23) / q) := Nat.mul_le_mul_left q h1
        _ ≤ x - 23 := Nat.mul_div_le (x - 23) q
    have hv0_hi : x - q * u0 ≤ RA := by
      by_cases hmin : RB ≤ (x - 23) / q
      · have : u0 = RB := min_eq_left hmin
        rw [this]
        omega
      · have : u0 = (x - 23) / q := min_eq_right (by omega)
        rw [this]
        have hrem := Nat.div_add_mod (x - 23) q
        have hmod : (x - 23) % q < q := Nat.mod_lt _ hq
        omega
    rcases hB u0 hu0_le with hu0 | ⟨hu0_pos, hu0_lt, hu0_pred⟩
    · have hv_lo : 23 ≤ x - q * u0 := by omega
      have hv_ok : IsDivSum m1 (x - q * u0) :=
        hA (x - q * u0) hv0_hi (by omega) (by omega) (by omega) (by omega)
      have heq : x - q * u0 + q * u0 = x := by omega
      rw [← heq]
      exact isDivSum_disjoint_shift hq hn hm1 hm2 hdisj hv_ok hu0
    · have hu0_eq : u0 = (x - 23) / q := by
        by_contra hne
        have : u0 = RB := by
          rcases min_cases RB ((x - 23) / q) with ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h hne
        omega
      have hrem := Nat.div_add_mod (x - 23) q
      rw [← hu0_eq] at hrem
      have hmod : (x - 23) % q < q := Nat.mod_lt _ hq
      have hqu_le : q * (u0 - 1) ≤ x - 23 := by
        calc q * (u0 - 1) ≤ q * u0 := Nat.mul_le_mul_left q (Nat.sub_le u0 1)
          _ ≤ x - 23 := hqu0_le
      have hv1_hi : x - q * (u0 - 1) ≤ RA := by
        have hmul : q * u0 = q * (u0 - 1) + q := by
          have : u0 = (u0 - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        omega
      have hv1_lo : 23 ≤ x - q * (u0 - 1) := by omega
      have hv1_ok : IsDivSum m1 (x - q * (u0 - 1)) :=
        hA (x - q * (u0 - 1)) hv1_hi (by omega) (by omega) (by omega) (by omega)
      have heq : x - q * (u0 - 1) + q * (u0 - 1) = x := by omega
      rw [← heq]
      exact isDivSum_disjoint_shift hq hn hm1 hm2 hdisj hv1_ok hu0_pred

private lemma goodCov_to_gap2 {m R : ℕ} (hR : 23 ≤ R) (h : GoodCov m R) :
    ∀ u ≤ R, IsDivSum m u ∨ (0 < u ∧ u < R ∧ IsDivSum m (u - 1)) := by
  intro u hu
  by_cases h2 : u = 2
  · right; subst h2
    exact ⟨by decide, by omega, h 1 (by omega) (by decide) (by decide) (by decide) (by decide)⟩
  by_cases h7 : u = 7
  · right; subst h7
    exact ⟨by decide, by omega, h 6 (by omega) (by decide) (by decide) (by decide) (by decide)⟩
  by_cases h11 : u = 11
  · right; subst h11
    exact ⟨by decide, by omega, h 10 (by omega) (by decide) (by decide) (by decide) (by decide)⟩
  by_cases h22 : u = 22
  · right; subst h22
    exact ⟨by decide, by omega, h 21 (by omega) (by decide) (by decide) (by decide) (by decide)⟩
  exact Or.inl (h u hu h2 h7 h11 h22)

private lemma disj_2025_125 : ∀ d ∈ (2025 : ℕ).divisors, ¬ 125 ∣ d := by
  intro d hd h125
  have h : 125 ∣ 2025 := h125.trans (Nat.dvd_of_mem_divisors hd)
  exact absurd h (by decide)

private lemma isDivSum_81_13 : IsDivSum 81 13 := ⟨{1, 3, 9}, by decide, by decide⟩
private lemma isDivSum_81_10 : IsDivSum 81 10 := ⟨{1, 9}, by decide, by decide⟩
private lemma isDivSum_81_39 : IsDivSum 81 39 := ⟨{3, 9, 27}, by decide, by decide⟩
private lemma isDivSum_81_36 : IsDivSum 81 36 := ⟨{9, 27}, by decide, by decide⟩

private lemma goodCov_10125 : GoodCov 10125 8228 := by
  intro x hx h2 h7 h11 h22
  by_cases h1 : x ≤ 1703
  · exact isDivSum_of_dvd (by decide : 2025 ∣ 10125) (by decide)
      (goodCov_2025 x h1 h2 h7 h11 h22)
  · by_cases h2' : x ≤ 3328
    · have hv : IsDivSum 2025 (x - 1625) :=
        goodCov_2025 (x - 1625) (by omega) (by omega) (by omega) (by omega) (by omega)
      have heq : x - 1625 + 125 * 13 = x := by omega
      rw [← heq]
      exact isDivSum_disjoint_shift (by decide) (by decide) (by decide) (by decide)
        disj_2025_125 hv isDivSum_81_13
    · by_cases h3 : x ≤ 4978
      · have hv : IsDivSum 2025 (2025 + (x - 3275)) :=
          isDivSum_2025_add (by omega) (by omega) (by omega) (by omega) (by omega)
        have heq : 2025 + (x - 3275) + 125 * 10 = x := by omega
        rw [← heq]
        exact isDivSum_disjoint_shift (by decide) (by decide) (by decide) (by decide)
          disj_2025_125 hv isDivSum_81_10
      · by_cases h4 : x ≤ 6578
        · have hv : IsDivSum 2025 (x - 4875) :=
            goodCov_2025 (x - 4875) (by omega) (by omega) (by omega) (by omega) (by omega)
          have heq : x - 4875 + 125 * 39 = x := by omega
          rw [← heq]
          exact isDivSum_disjoint_shift (by decide) (by decide) (by decide) (by decide)
            disj_2025_125 hv isDivSum_81_39
        · have hv : IsDivSum 2025 (2025 + (x - 6525)) :=
            isDivSum_2025_add (by omega) (by omega) (by omega) (by omega) (by omega)
          have heq : 2025 + (x - 6525) + 125 * 36 = x := by omega
          rw [← heq]
          exact isDivSum_disjoint_shift (by decide) (by decide) (by decide) (by decide)
            disj_2025_125 hv isDivSum_81_36

private lemma isBad405_pred :
    ∀ u ≤ 321, isBad405 u = true → 0 < u ∧ u < 321 ∧ isBad405 (u - 1) = false := by
  decide +kernel

private lemma goodCov_50625 : GoodCov 50625 41828 := by
  have h := lift_interval_generic (n := 50625) (m1 := 2025) (m2 := 405) (q := 125)
    (RA := 1703) (RB := 321) (by decide) (by decide) (by decide) (by decide)
    disj_2025_125 goodCov_2025 ?_ (by decide)
  · simpa using h
  · intro u hu
    cases hbad : isBad405 u
    · exact Or.inl (cov_405 u hu hbad)
    · obtain ⟨hpos, hlt, hpred⟩ := isBad405_pred u hu hbad
      exact Or.inr ⟨hpos, hlt, cov_405 (u - 1) (by omega) hpred⟩

private lemma goodCov_base_5 :
    ∀ a : ℕ, 2 ≤ a → ∃ R : ℕ, GoodCov (81 * 5 ^ a) R ∧ 2 * (81 * 5 ^ a) ≤ 3 * R := by
  intro a ha
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rcases eq_or_lt_of_le ha with rfl | ha3
    · exact ⟨1703, by simpa using goodCov_2025, by decide⟩
    · rcases eq_or_lt_of_le (show 3 ≤ a by omega) with rfl | ha4
      · exact ⟨8228, by simpa using goodCov_10125, by decide⟩
      · rcases eq_or_lt_of_le (show 4 ≤ a by omega) with rfl | ha5
        · exact ⟨41828, by simpa using goodCov_50625, by decide⟩
        · obtain ⟨R, hR, hRbd⟩ := ih (a - 3) (by omega) (by omega)
          have haeq : a = (a - 3) + 3 := by omega
          have hpos : 81 * 5 ^ a ≠ 0 := by positivity
          have hm1 : 2025 ∣ 81 * 5 ^ a := by
            have h2 : a = (a - 2) + 2 := by omega
            rw [h2, pow_add]
            exact ⟨5 ^ (a - 2), by ring⟩
          have hm2 : 125 * (81 * 5 ^ (a - 3)) ∣ 81 * 5 ^ a := by
            conv_rhs => rw [haeq, pow_add]
            exact ⟨1, by ring⟩
          have hR23 : 23 ≤ R := by
            have : 81 * 5 ^ 2 ≤ 81 * 5 ^ (a - 3) :=
              Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide) (by omega))
            omega
          have hcov := lift_interval_generic (n := 81 * 5 ^ a) (m1 := 2025)
            (m2 := 81 * 5 ^ (a - 3)) (q := 125) (RA := 1703) (RB := R)
            (by decide) hpos hm1 hm2 disj_2025_125 goodCov_2025 (goodCov_to_gap2 hR23 hR) (by decide)
          refine ⟨125 * R + 1703, hcov, ?_⟩
          conv_lhs => rw [haeq, pow_add]
          have hpow : (5 : ℕ) ^ 3 = 125 := by decide
          rw [hpow]
          omega

private lemma goodCov_mul_prime_pow {m R q e : ℕ} (hm0 : m ≠ 0) (hq : q.Prime)
    (hcop : m.Coprime q) (hR : GoodCov m R) (hstep : 22 + 2 * q ≤ R) (he : 1 ≤ e) :
    GoodCov (m * q ^ e) (q ^ e * R) := by
  have hR23 : 23 ≤ R := by have := hq.two_le; omega
  have hdisj : ∀ d ∈ m.divisors, ¬ q ∣ d := by
    intro d hd hqd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hqm : q ∣ m := hqd.trans hdm
    have := Nat.dvd_gcd hqm (dvd_refl q)
    rw [hcop.gcd_eq_one] at this
    exact hq.ne_one (Nat.dvd_one.mp this)
  have hstep_pow : ∀ k : ℕ, 1 ≤ k → ∃ Rk, GoodCov (m * q ^ k) Rk ∧ q ^ k * R ≤ Rk := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · have hcov := lift_interval_generic (n := m * q ^ 1) (m1 := m) (m2 := m) (q := q)
          (RA := R) (RB := R) hq.pos (mul_ne_zero hm0 (pow_ne_zero 1 hq.ne_zero))
          (by simp) (by simp [mul_comm]) hdisj hR (goodCov_to_gap2 hR23 hR) hstep
        exact ⟨q * R + R, hcov, by simp⟩
      · obtain ⟨Rk, hRk, hRk_ge⟩ := ih hkpos
        have hRk23 : 23 ≤ Rk := by
          have : 1 ≤ q ^ k := Nat.one_le_pow k q hq.pos
          nlinarith
        have hcov := lift_interval_generic (n := m * q ^ (k + 1)) (m1 := m) (m2 := m * q ^ k)
          (q := q) (RA := R) (RB := Rk) hq.pos
          (mul_ne_zero hm0 (pow_ne_zero (k + 1) hq.ne_zero))
          ⟨q ^ (k + 1), rfl⟩ ⟨1, by rw [pow_succ]; ring⟩
          hdisj hR (goodCov_to_gap2 hRk23 hRk) hstep
        refine ⟨q * Rk + R, hcov, ?_⟩
        rw [pow_succ']
        calc q * q ^ k * R = q * (q ^ k * R) := by ring
          _ ≤ q * Rk := Nat.mul_le_mul_left q hRk_ge
          _ ≤ q * Rk + R := Nat.le_add_right _ _
  obtain ⟨Re, hRe, hRe_ge⟩ := hstep_pow e he
  intro x hx h2 h7 h11 h22
  exact hRe x (hx.trans hRe_ge) h2 h7 h11 h22

/- ### Part 2: Prime-power divisor sums and arithmetic helpers -/

private def geoSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => geoSum p k * p + 1

private lemma geoSum_eq_sum_range (p k : ℕ) :
    geoSum p k = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  induction k with
  | zero => simp [geoSum]
  | succ k ih =>
    rw [geoSum, ih, Finset.sum_range_succ' (fun i => p ^ i) (k + 1), pow_zero, Finset.sum_mul]
    simp only [pow_succ]

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ d ∈ (p ^ k).divisors, d = geoSum p k := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp [geoSum_eq_sum_range]

private lemma geoSum_mul_sub_one {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    geoSum p k * (p - 1) + 1 = p ^ (k + 1) := by
  induction k with
  | zero => simp [geoSum]; omega
  | succ k ih =>
    rw [geoSum, add_mul, one_mul, mul_assoc, mul_comm p (p - 1), ← mul_assoc, pow_succ]
    have : (geoSum p k * (p - 1) + 1) * p = p ^ (k + 1) * p := congrArg (· * p) ih
    rw [add_mul, one_mul] at this
    omega

private lemma geoSum_lt_bound {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    geoSum p k * (p - 1) < p * p ^ k := by
  have h := geoSum_mul_sub_one (by omega : 1 ≤ p) k
  rw [pow_succ'] at h
  omega

private lemma geoSum_pos (p k : ℕ) : 0 < geoSum p k := by
  cases k <;> simp [geoSum]

private lemma ratio_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have h1 : b * (a - 1) + b = b * a := by
    conv_rhs => rw [show a = (a - 1) + 1 by omega]
    ring
  have h2 : a * (b - 1) + a = a * b := by
    conv_rhs => rw [show b = (b - 1) + 1 by omega]
    ring
  have hcomm : b * a = a * b := mul_comm b a
  omega

private lemma geoSum_mono_bound {q p : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) (k : ℕ) :
    geoSum p k * (q - 1) < q * p ^ k := by
  have h1 : geoSum p k * (p - 1) < p * p ^ k := geoSum_lt_bound (by omega) k
  have h2 : p * (q - 1) ≤ q * (p - 1) := ratio_mono (by omega) hqp
  have hmul : geoSum p k * (p - 1) * (q - 1) < p * p ^ k * (q - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have hle : p * p ^ k * (q - 1) ≤ q * (p - 1) * p ^ k := by
    calc p * p ^ k * (q - 1) = p * (q - 1) * p ^ k := by ring
      _ ≤ q * (p - 1) * p ^ k := Nat.mul_le_mul_right _ h2
  have hlt : (p - 1) * (geoSum p k * (q - 1)) < (p - 1) * (q * p ^ k) := by
    calc (p - 1) * (geoSum p k * (q - 1)) = geoSum p k * (p - 1) * (q - 1) := by ring
      _ < p * p ^ k * (q - 1) := hmul
      _ ≤ q * (p - 1) * p ^ k := hle
      _ = (p - 1) * (q * p ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hlt

private lemma pseudoperfect_of_isDivSum_excess {n E : ℕ} (hn : 0 < n)
    (hE : ∑ d ∈ n.divisors, d = 2 * n + E) (hEn : E < n) (hsum : IsDivSum n E) :
    n.Pseudoperfect := by
  obtain ⟨S, hS_sub, hS_sum⟩ := hsum
  have hn_not_S : n ∉ S := by
    intro hnS
    have hle : n ≤ ∑ d ∈ S, d := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hnS
    omega
  have hS_prop : S ⊆ n.properDivisors := by
    intro d hd
    have hdm := Nat.mem_divisors.mp (hS_sub hd)
    refine Nat.mem_properDivisors.mpr ⟨hdm.1, lt_of_le_of_ne (Nat.le_of_dvd hn hdm.1) ?_⟩
    rintro rfl
    exact hn_not_S hd
  refine ⟨hn, n.properDivisors \ S, Finset.sdiff_subset, ?_⟩
  have htot : ∑ d ∈ n.properDivisors, d + n = 2 * n + E := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, hE]
  have hsplit := Finset.sum_sdiff hS_prop (f := id)
  simp only [id_eq] at hsplit
  omega

private lemma coprime_of_prime_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p.Coprime q :=
  (Nat.coprime_primes hp hq).mpr (by omega)

/- ### Part 3: Certified small-factor filter and checkers -/

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def noSmallFactor (n : ℕ) : Bool :=
  smallPrimes.all (fun d => n % d != 0)

private lemma noSmallFactor_of_prime {p : ℕ} (hp : p.Prime) (h32 : 32 ≤ p) :
    noSmallFactor p = true := by
  have hdvd : ∀ d : ℕ, 1 < d → d < 32 → p % d ≠ 0 := by
    intro d hd1 hd32 hmod
    have hdv : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdv with rfl | rfl <;> omega
  simp only [noSmallFactor, smallPrimes, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hdvd 2 (by decide) (by decide), hdvd 3 (by decide) (by decide),
    hdvd 5 (by decide) (by decide), hdvd 7 (by decide) (by decide),
    hdvd 11 (by decide) (by decide), hdvd 13 (by decide) (by decide),
    hdvd 17 (by decide) (by decide), hdvd 19 (by decide) (by decide),
    hdvd 23 (by decide) (by decide), hdvd 29 (by decide) (by decide),
    hdvd 31 (by decide) (by decide)⟩

/- #### Checker for the large-s edge case (`R3 < 22 + 2 * s`) -/

private def checkSmallSR (p q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, r =>
    if 1176001 < p * q * r then true
    else
      (if noSmallFactor r then
        let M3 := 46575 * p * q * r
        let S3 := 90024 * (p + 1) * (q + 1) * (r + 1)
        if S3 < 2 * M3 then 12 * M3 ≤ (2 * M3 - S3) * (2 * M3 - 63) else true
      else true) && checkSmallSR p q fuel (r + 2)

private def checkSmallSQ (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q =>
    if 1176001 < p * q * (q + 2) then true
    else
      (if noSmallFactor q then checkSmallSR p q 90 (q + 2) else true) &&
      checkSmallSQ p fuel (q + 2)

private def checkSmallSP : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p =>
    if 1176001 < p * (p + 2) * (p + 4) then true
    else
      (if noSmallFactor p then checkSmallSQ p 40 (p + 2) else true) &&
      checkSmallSP fuel (p + 2)

private lemma checkSmallSR_sound {p q fuel r0 r : ℕ}
    (hok : checkSmallSR p q fuel r0 = true)
    (hle : r0 ≤ r) (hpar : r % 2 = r0 % 2)
    (hr_prime : r.Prime) (hr32 : 32 ≤ r)
    (hprod : p * q * r ≤ 1176001)
    (hdef : 90024 * (p + 1) * (q + 1) * (r + 1) < 2 * (46575 * p * q * r))
    (hbig : (2 * (46575 * p * q * r) - 90024 * (p + 1) * (q + 1) * (r + 1)) *
      (2 * (46575 * p * q * r) - 63) < 12 * (46575 * p * q * r)) : False := by
  induction fuel generalizing r0 with
  | zero => simp [checkSmallSR] at hok
  | succ fuel ih =>
    unfold checkSmallSR at hok
    split at hok
    · next hgt =>
      have : p * q * r0 ≤ p * q * r := Nat.mul_le_mul_left (p * q) hle
      omega
    · simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hok
        have hnsf : noSmallFactor r = true := noSmallFactor_of_prime hr_prime hr32
        have h1 := hok.1
        rw [if_pos hnsf, if_pos hdef] at h1
        have hle' : 12 * (46575 * p * q * r) ≤
            (2 * (46575 * p * q * r) - 90024 * (p + 1) * (q + 1) * (r + 1)) *
              (2 * (46575 * p * q * r) - 63) := decide_eq_true_eq.mp h1
        omega
      · exact ih hok.2 (by omega) (by omega)

private lemma checkSmallSQ_sound {p fuel q0 q r : ℕ}
    (hok : checkSmallSQ p fuel q0 = true)
    (hle : q0 ≤ q) (hpar : q % 2 = q0 % 2)
    (hq_prime : q.Prime) (hq_odd : Odd q) (hq32 : 32 ≤ q)
    (hqr : q + 2 ≤ r) (hr_prime : r.Prime) (hr_odd : Odd r) (hr32 : 32 ≤ r)
    (hprod : p * q * r ≤ 1176001)
    (hdef : 90024 * (p + 1) * (q + 1) * (r + 1) < 2 * (46575 * p * q * r))
    (hbig : (2 * (46575 * p * q * r) - 90024 * (p + 1) * (q + 1) * (r + 1)) *
      (2 * (46575 * p * q * r) - 63) < 12 * (46575 * p * q * r)) : False := by
  induction fuel generalizing q0 with
  | zero => simp [checkSmallSQ] at hok
  | succ fuel ih =>
    unfold checkSmallSQ at hok
    split at hok
    · next hgt =>
      have h1 : p * q0 * (q0 + 2) ≤ p * q * r :=
        Nat.mul_le_mul (Nat.mul_le_mul_left p hle) (by omega)
      omega
    · simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hok
        have hnsf : noSmallFactor q = true := noSmallFactor_of_prime hq_prime hq32
        have h1 := hok.1
        rw [if_pos hnsf] at h1
        have hpar_r : r % 2 = (q + 2) % 2 := by
          obtain ⟨u, hu⟩ := hq_odd
          obtain ⟨v, hv⟩ := hr_odd
          omega
        exact checkSmallSR_sound h1 hqr hpar_r hr_prime hr32 hprod hdef hbig
      · exact ih hok.2 (by omega) (by omega)

private lemma checkSmallSP_sound {fuel p0 p q r : ℕ}
    (hok : checkSmallSP fuel p0 = true)
    (hle : p0 ≤ p) (hpar : p % 2 = p0 % 2)
    (hp_prime : p.Prime) (hp_odd : Odd p) (hp32 : 32 ≤ p)
    (hpq : p + 2 ≤ q) (hq_prime : q.Prime) (hq_odd : Odd q) (hq32 : 32 ≤ q)
    (hqr : q + 2 ≤ r) (hr_prime : r.Prime) (hr_odd : Odd r) (hr32 : 32 ≤ r)
    (hprod : p * q * r ≤ 1176001)
    (hdef : 90024 * (p + 1) * (q + 1) * (r + 1) < 2 * (46575 * p * q * r))
    (hbig : (2 * (46575 * p * q * r) - 90024 * (p + 1) * (q + 1) * (r + 1)) *
      (2 * (46575 * p * q * r) - 63) < 12 * (46575 * p * q * r)) : False := by
  induction fuel generalizing p0 with
  | zero => simp [checkSmallSP] at hok
  | succ fuel ih =>
    unfold checkSmallSP at hok
    split at hok
    · next hgt =>
      have h1 : p0 * (p0 + 2) * (p0 + 4) ≤ p * q * r :=
        Nat.mul_le_mul (Nat.mul_le_mul hle (by omega)) (by omega)
      omega
    · simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hok
        have hnsf : noSmallFactor p = true := noSmallFactor_of_prime hp_prime hp32
        have h1 := hok.1
        rw [if_pos hnsf] at h1
        have hpar_q : q % 2 = (p + 2) % 2 := by
          obtain ⟨u, hu⟩ := hp_odd
          obtain ⟨v, hv⟩ := hq_odd
          omega
        exact checkSmallSQ_sound h1 hpq hpar_q hq_prime hq_odd hq32 hqr hr_prime hr_odd hr32
          hprod hdef hbig
      · exact ih hok.2 (by omega) (by omega)

private lemma smallS_ok : checkSmallSP 25 69 = true := by decide +kernel

/- #### Main certified bounded recursive modular search -/

private def checkLeafPow (M3 S3 R s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, se =>
    if B ≤ M3 * se then true
    else
      (R * se != S3 + 2 * (s - 1)) &&
      (R * se != S3 + 7 * (s - 1)) &&
      (R * se != S3 + 11 * (s - 1)) &&
      (R * se != S3 + 22 * (s - 1)) &&
      checkLeafPow M3 S3 R s fuel (se * s)

private def checkLeaf (M3 S3 r : ℕ) : Bool :=
  if 2 * M3 ≤ S3 then true
  else
    let D := 2 * M3 - S3
    let ok2 :=
      if 2 < S3 && (S3 - 2) % D == 0 then
        let s := (S3 - 2) / D
        s < r + 2 || B ≤ M3 * s || s % 2 == 0 ||
          (s + 1) % 3 == 0 || (s + 1) % 5 == 0 || (s + 1) % 23 == 0
      else true
    let ok22 :=
      if 22 < S3 && (S3 - 22) % D == 0 then
        let s := (S3 - 22) / D
        s < r + 2 || B ≤ M3 * s || s % 2 == 0 ||
          (s + 1) % 3 == 0 || (s + 1) % 5 == 0 || (s + 1) % 23 == 0
      else true
    let s := S3 / D + 1
    let R := S3 % D
    let okPow :=
      if R == 0 || s < r + 2 || s % 2 == 0 || B ≤ M3 * s * s then true
      else checkLeafPow M3 S3 R s 10 (s * s)
    ok2 && ok22 && okPow

private def checkExpR (M2 S2 r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, rd, sd =>
    if B ≤ M2 * rd * (r + 2) then true
    else
      (if sd % 3 != 0 && sd % 5 != 0 && sd % 23 != 0 then
        checkLeaf (M2 * rd) (S2 * sd) r
      else true) &&
      checkExpR M2 S2 r fuel (rd * r) (sd * r + 1)

private def checkR (M2 S2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, r =>
    if S2 * r * r ≤ 2 * M2 * (r - 1) * (r - 1) || B ≤ M2 * r * (r + 2) then true
    else
      (if noSmallFactor r then checkExpR M2 S2 r 8 r (1 + r) else true) &&
      checkR M2 S2 fuel (r + 2)

private def checkExpQ (M1 S1 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, qc, sc =>
    if B ≤ M1 * qc * (q + 2) * (q + 4) then true
    else
      (if sc % 3 != 0 && sc % 5 != 0 && sc % 23 != 0 then
        let M2 := M1 * qc
        let S2 := S1 * sc
        if S2 < 2 * M2 then checkR M2 S2 4500 (q + 2) else true
      else true) &&
      checkExpQ M1 S1 q fuel (qc * q) (sc * q + 1)

private def checkQ (M1 S1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q =>
    if S1 * q * q * q ≤ 2 * M1 * (q - 1) * (q - 1) * (q - 1) ||
        B ≤ M1 * q * (q + 2) * (q + 4) then true
    else
      (if noSmallFactor q then checkExpQ M1 S1 q 8 q (1 + q) else true) &&
      checkQ M1 S1 fuel (q + 2)

private def checkExpP (M0 S0 p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pb, sb =>
    if B ≤ M0 * pb * (p + 2) * (p + 4) * (p + 6) then true
    else
      (if sb % 3 != 0 && sb % 5 != 0 && sb % 23 != 0 then
        let M1 := M0 * pb
        let S1 := S0 * sb
        if S1 < 2 * M1 then checkQ M1 S1 130 (p + 2) else true
      else true) &&
      checkExpP M0 S0 p fuel (pb * p) (sb * p + 1)

private def checkPRange (M0 S0 pHi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p =>
    if pHi ≤ p || S0 * p * p * p * p ≤ 2 * M0 * (p - 1) * (p - 1) * (p - 1) * (p - 1) ||
        B ≤ M0 * p * (p + 2) * (p + 4) * (p + 6) then true
    else
      (if noSmallFactor p then checkExpP M0 S0 p 8 p (1 + p) else true) &&
      checkPRange M0 S0 pHi fuel (p + 2)

private def checkRange (a u pLo pHi fuel : ℕ) : Bool :=
  checkPRange (81 * 5 ^ a * 23 ^ u) (121 * geoSum 5 a * geoSum 23 u) pHi fuel pLo

/- ### Soundness of the main certified checker -/

private lemma checkLeafPow_sound {M3 S3 R s fuel k0 e E : ℕ}
    (hok : checkLeafPow M3 S3 R s fuel (s ^ k0) = true)
    (hs : 1 ≤ s) (hle : k0 ≤ e) (hbound : M3 * s ^ e < B)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22) (heq : R * s ^ e = S3 + E * (s - 1)) : False := by
  induction fuel generalizing k0 with
  | zero => simp [checkLeafPow] at hok
  | succ fuel ih =>
    unfold checkLeafPow at hok
    split at hok
    · next hge =>
      have : M3 * s ^ k0 ≤ M3 * s ^ e :=
        Nat.mul_le_mul_left M3 (Nat.pow_le_pow_right hs hle)
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rcases hE with rfl | rfl | rfl | rfl
        · exact hok.1.1.1.1 heq
        · exact hok.1.1.1.2 heq
        · exact hok.1.1.2 heq
        · exact hok.1.2 heq
      · have hnext : s ^ k0 * s = s ^ (k0 + 1) := (pow_succ s k0).symm
        rw [hnext] at hok
        exact ih hok.2 (by omega)

private lemma checkLeaf_sound {M3 S3 r s e E : ℕ}
    (hok : checkLeaf M3 S3 r = true)
    (hdef : S3 < 2 * M3) (hS3 : 22 < S3)
    (hrs : r + 2 ≤ s) (hs2 : 2 ≤ s) (hs_odd : Odd s) (he1 : 1 ≤ e) (hbound : M3 * s ^ e < B)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hmod3 : geoSum s e % 3 ≠ 0) (hmod5 : geoSum s e % 5 ≠ 0) (hmod23 : geoSum s e % 23 ≠ 0)
    (hexc : S3 * geoSum s e = 2 * M3 * s ^ e + E) : False := by
  unfold checkLeaf at hok
  rw [if_neg (by omega)] at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hok2, hok22⟩, hokPow⟩ := hok
  set D := 2 * M3 - S3
  have hDpos : 0 < D := by omega
  have hs_m2 : s % 2 ≠ 0 := by obtain ⟨k, hk⟩ := hs_odd; omega
  rcases eq_or_lt_of_le he1 with rfl | he2
  · have hg1 : geoSum s 1 = s + 1 := by simp [geoSum]
    rw [hg1] at hexc hmod3 hmod5 hmod23
    rw [pow_one] at hexc hbound
    have hE_even : E = 2 ∨ E = 22 := by
      have h2_s1 : 2 ∣ s + 1 := by obtain ⟨k, hk⟩ := hs_odd; exact ⟨k + 1, by omega⟩
      obtain ⟨t, ht⟩ := h2_s1
      have heven : 2 * (S3 * t) = 2 * (M3 * s) + E := by
        calc 2 * (S3 * t) = S3 * (2 * t) := by ring
          _ = S3 * (s + 1) := by rw [← ht]
          _ = 2 * M3 * s + E := hexc
          _ = 2 * (M3 * s) + E := by ring
      rcases hE with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · omega
      · omega
      · exact Or.inr rfl
    have hDs : D * s + E = S3 := by
      have : 2 * M3 = S3 + D := by omega
      nlinarith
    rcases hE_even with rfl | rfl
    · have hdvd : (S3 - 2) % D = 0 := by
        have : S3 - 2 = D * s := by omega
        rw [this, Nat.mul_mod_right]
      have hs_eq : (S3 - 2) / D = s := by
        have : S3 - 2 = D * s := by omega
        rw [this, Nat.mul_div_cancel_left s hDpos]
      have hcond : decide (2 < S3) = true ∧ ((S3 - 2) % D == 0) = true :=
        ⟨decide_eq_true (by omega), beq_iff_eq.mpr hdvd⟩
      rw [if_pos hcond, hs_eq] at hok2
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hok2
      rcases hok2 with ((((h | h) | h) | h) | h) | h <;> omega
    · have hdvd : (S3 - 22) % D = 0 := by
        have : S3 - 22 = D * s := by omega
        rw [this, Nat.mul_mod_right]
      have hs_eq : (S3 - 22) / D = s := by
        have : S3 - 22 = D * s := by omega
        rw [this, Nat.mul_div_cancel_left s hDpos]
      have hcond : decide (22 < S3) = true ∧ ((S3 - 22) % D == 0) = true :=
        ⟨decide_eq_true hS3, beq_iff_eq.mpr hdvd⟩
      rw [if_pos hcond, hs_eq] at hok22
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hok22
      rcases hok22 with ((((h | h) | h) | h) | h) | h <;> omega
  · have hgeo := geoSum_mul_sub_one (by omega : 1 ≤ s) e
    have hexc_mul : S3 * (geoSum s e * (s - 1) + 1) = (2 * M3 * s ^ e + E) * (s - 1) + S3 := by
      calc S3 * (geoSum s e * (s - 1) + 1) = S3 * geoSum s e * (s - 1) + S3 := by ring
        _ = (2 * M3 * s ^ e + E) * (s - 1) + S3 := by rw [hexc]
    rw [hgeo, pow_succ] at hexc_mul
    have h2m : 2 * M3 = S3 + D := by omega
    have hsp : s ^ e * s = s ^ e * (s - 1) + s ^ e := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    have hmain_id : D * (s - 1) * s ^ e + S3 + E * (s - 1) = S3 * s ^ e := by
      rw [hsp, h2m] at hexc_mul
      have hL : S3 * (s ^ e * (s - 1) + s ^ e) = S3 * (s - 1) * s ^ e + S3 * s ^ e := by ring
      have hR : ((S3 + D) * s ^ e + E) * (s - 1) + S3 =
          S3 * (s - 1) * s ^ e + (D * (s - 1) * s ^ e + S3 + E * (s - 1)) := by ring
      rw [hL, hR] at hexc_mul
      exact (Nat.add_left_cancel hexc_mul).symm
    have hD_lt : D * (s - 1) < S3 := by
      have hlt : D * (s - 1) * s ^ e < S3 * s ^ e := by omega
      exact Nat.lt_of_mul_lt_mul_right hlt
    have hD_gt : S3 < D * s := by
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
      have hge_geo : s ^ (k + 2) + s ^ (k + 1) + 1 ≤ geoSum s (k + 2) := by
        rw [geoSum_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ' (fun i => s ^ i) k, pow_zero]
        omega
      have hSE : E < S3 := by omega
      have hmul_le : S3 * (s ^ (k + 2) + s ^ (k + 1) + 1) ≤ S3 * geoSum s (k + 2) :=
        Nat.mul_le_mul_left S3 hge_geo
      rw [hexc, h2m] at hmul_le
      have hL : S3 * (s ^ (k + 2) + s ^ (k + 1) + 1) =
          S3 * s ^ (k + 2) + S3 * s ^ (k + 1) + S3 := by ring
      have hR : (S3 + D) * s ^ (k + 2) + E = S3 * s ^ (k + 2) + D * s ^ (k + 2) + E := by ring
      rw [hL, hR] at hmul_le
      have hlt : S3 * s ^ (k + 1) < D * s ^ (k + 2) := by omega
      have hlt2 : s ^ (k + 1) * S3 < s ^ (k + 1) * (D * s) := by
        calc s ^ (k + 1) * S3 = S3 * s ^ (k + 1) := by ring
          _ < D * s ^ (k + 2) := hlt
          _ = s ^ (k + 1) * (D * s) := by rw [pow_succ]; ring
      exact Nat.lt_of_mul_lt_mul_left hlt2
    have hdivmod := Nat.div_add_mod S3 D
    have hmod_lt : S3 % D < D := Nat.mod_lt S3 hDpos
    have hlt1 : S3 / D < s := by
      have : D * (S3 / D) < D * s := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hlt2 : s - 1 < S3 / D + 1 := by
      have : D * (s - 1) < D * (S3 / D + 1) := by
        rw [mul_add_one]
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hs_eq : S3 / D + 1 = s := by omega
    have hR_pos : 0 < S3 % D := by
      have : D * (s - 1) = D * (S3 / D) := by rw [← hs_eq]; simp
      omega
    have hR_eq : (S3 % D) * s ^ e = S3 + E * (s - 1) := by
      have h2 : D * (s - 1) + S3 % D = S3 := by
        have : s - 1 = S3 / D := by omega
        rw [this, hdivmod]
      have hmul : D * (s - 1) * s ^ e + (S3 % D) * s ^ e = S3 * s ^ e := by
        rw [← add_mul, h2]
      omega
    have hM3ss : M3 * s * s < B := by
      have : s ^ 2 ≤ s ^ e := Nat.pow_le_pow_right (by omega) he2
      have hle : M3 * s * s ≤ M3 * s ^ e := by
        calc M3 * s * s = M3 * s ^ 2 := by ring
          _ ≤ M3 * s ^ e := Nat.mul_le_mul_left M3 this
      omega
    have hR0 : (S3 % D == 0) = false := beq_false_of_ne (by omega)
    have hlt_r : decide (S3 / D + 1 < r + 2) = false := decide_eq_false (by omega)
    have hpar_s : ((S3 / D + 1) % 2 == 0) = false := beq_false_of_ne (by rw [hs_eq]; omega)
    have hB_le : decide (B ≤ M3 * (S3 / D + 1) * (S3 / D + 1)) = false :=
      decide_eq_false (by rw [hs_eq]; omega)
    rw [hR0, hlt_r, hpar_s, hB_le] at hokPow
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hokPow
    rw [hs_eq] at hokPow
    have hsq : s * s = s ^ 2 := by ring
    rw [hsq] at hokPow
    exact checkLeafPow_sound hokPow (by omega) he2 hbound hE hR_eq

private lemma checkExpR_sound {M2 S2 r fuel d0 d s e E : ℕ}
    (hok : checkExpR M2 S2 r fuel (r ^ d0) (geoSum r d0) = true)
    (hr2 : 2 ≤ r) (hle : d0 ≤ d) (hrs : r + 2 ≤ s) (hs2 : 2 ≤ s) (hs_odd : Odd s) (he1 : 1 ≤ e)
    (hbound : M2 * r ^ d * s ^ e < B)
    (hdef3 : S2 * geoSum r d < 2 * (M2 * r ^ d)) (hS2 : 22 < S2)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hmod3r : geoSum r d % 3 ≠ 0) (hmod5r : geoSum r d % 5 ≠ 0) (hmod23r : geoSum r d % 23 ≠ 0)
    (hmod3s : geoSum s e % 3 ≠ 0) (hmod5s : geoSum s e % 5 ≠ 0) (hmod23s : geoSum s e % 23 ≠ 0)
    (hexc : S2 * geoSum r d * geoSum s e = 2 * (M2 * r ^ d) * s ^ e + E) : False := by
  induction fuel generalizing d0 with
  | zero => simp [checkExpR] at hok
  | succ fuel ih =>
    unfold checkExpR at hok
    split at hok
    · next hge =>
      have h1 : r ^ d0 ≤ r ^ d := Nat.pow_le_pow_right (by omega) hle
      have h2 : r + 2 ≤ s ^ e := hrs.trans (Nat.le_self_pow (by omega) s)
      have h3 : M2 * r ^ d0 * (r + 2) ≤ M2 * r ^ d * s ^ e :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M2 h1) h2
      omega
    · simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hok
        have hcond : ((geoSum r d % 3 != 0) = true ∧ (geoSum r d % 5 != 0) = true) ∧
            (geoSum r d % 23 != 0) = true :=
          ⟨⟨bne_iff_ne.mpr hmod3r, bne_iff_ne.mpr hmod5r⟩, bne_iff_ne.mpr hmod23r⟩
        have hleaf : checkLeaf (M2 * r ^ d) (S2 * geoSum r d) r = true := by
          have h1 := hok.1
          rw [if_pos hcond] at h1
          exact h1
        have hS3_gt : 22 < S2 * geoSum r d := by
          have : 1 ≤ geoSum r d := geoSum_pos r d
          nlinarith
        exact checkLeaf_sound hleaf hdef3 hS3_gt hrs hs2 hs_odd he1 hbound hE
          hmod3s hmod5s hmod23s hexc
      · have hnext1 : r ^ d0 * r = r ^ (d0 + 1) := (pow_succ r d0).symm
        have hnext2 : geoSum r d0 * r + 1 = geoSum r (d0 + 1) := rfl
        rw [hnext1, hnext2] at hok
        exact ih hok.2 (by omega)

private lemma checkR_sound {M2 S2 fuel r0 r d s e E : ℕ}
    (hok : checkR M2 S2 fuel r0 = true)
    (hr0_2 : 2 ≤ r0) (hle : r0 ≤ r) (hpar : r % 2 = r0 % 2)
    (hr_prime : r.Prime) (hr32 : 32 ≤ r) (hd1 : 1 ≤ d)
    (hrs : r + 2 ≤ s) (hs2 : 2 ≤ s) (hs_odd : Odd s) (he1 : 1 ≤ e)
    (hbound : M2 * r ^ d * s ^ e < B)
    (hdef3 : S2 * geoSum r d < 2 * (M2 * r ^ d)) (hS2 : 22 < S2)
    (habund : 2 * (M2 * r ^ d * s ^ e) < S2 * geoSum r d * geoSum s e)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hmod3r : geoSum r d % 3 ≠ 0) (hmod5r : geoSum r d % 5 ≠ 0) (hmod23r : geoSum r d % 23 ≠ 0)
    (hmod3s : geoSum s e % 3 ≠ 0) (hmod5s : geoSum s e % 5 ≠ 0) (hmod23s : geoSum s e % 23 ≠ 0)
    (hexc : S2 * geoSum r d * geoSum s e = 2 * (M2 * r ^ d) * s ^ e + E) : False := by
  induction fuel generalizing r0 with
  | zero => simp [checkR] at hok
  | succ fuel ih =>
    unfold checkR at hok
    split at hok
    · next hstop =>
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      rcases hstop with hratio | hsize
      · have hgr : geoSum r d * (r0 - 1) < r0 * r ^ d := geoSum_mono_bound hr0_2 hle d
        have hgs : geoSum s e * (r0 - 1) < r0 * s ^ e :=
          geoSum_mono_bound hr0_2 (by omega) e
        have hprod : (geoSum r d * (r0 - 1)) * (geoSum s e * (r0 - 1)) <
            (r0 * r ^ d) * (r0 * s ^ e) := Nat.mul_lt_mul'' hgr hgs
        have hS2pos : 0 < S2 := by omega
        have h1 : S2 * geoSum r d * geoSum s e * ((r0 - 1) * (r0 - 1)) <
            S2 * r0 * r0 * (r ^ d * s ^ e) := by
          calc S2 * geoSum r d * geoSum s e * ((r0 - 1) * (r0 - 1))
              = S2 * ((geoSum r d * (r0 - 1)) * (geoSum s e * (r0 - 1))) := by ring
            _ < S2 * ((r0 * r ^ d) * (r0 * s ^ e)) := Nat.mul_lt_mul_of_pos_left hprod hS2pos
            _ = S2 * r0 * r0 * (r ^ d * s ^ e) := by ring
        have h2 : 2 * M2 * (r0 - 1) * (r0 - 1) * (r ^ d * s ^ e) <
            S2 * geoSum r d * geoSum s e * ((r0 - 1) * (r0 - 1)) := by
          have hpos : 0 < (r0 - 1) * (r0 - 1) := Nat.mul_pos (by omega) (by omega)
          calc 2 * M2 * (r0 - 1) * (r0 - 1) * (r ^ d * s ^ e)
              = 2 * (M2 * r ^ d * s ^ e) * ((r0 - 1) * (r0 - 1)) := by ring
            _ < S2 * geoSum r d * geoSum s e * ((r0 - 1) * (r0 - 1)) :=
                Nat.mul_lt_mul_of_pos_right habund hpos
        have h3 : 2 * M2 * (r0 - 1) * (r0 - 1) * (r ^ d * s ^ e) <
            S2 * r0 * r0 * (r ^ d * s ^ e) := h2.trans h1
        have h4 : 2 * M2 * (r0 - 1) * (r0 - 1) < S2 * r0 * r0 :=
          Nat.lt_of_mul_lt_mul_right h3
        omega
      · have h1 : r0 ≤ r ^ d := hle.trans (Nat.le_self_pow (by omega) r)
        have h2 : r0 + 2 ≤ s ^ e := (by omega : r0 + 2 ≤ s).trans (Nat.le_self_pow (by omega) s)
        have h3 : M2 * r0 * (r0 + 2) ≤ M2 * r ^ d * s ^ e :=
          Nat.mul_le_mul (Nat.mul_le_mul_left M2 h1) h2
        omega
    · simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hok
        have hnsf : noSmallFactor r = true := noSmallFactor_of_prime hr_prime hr32
        have hexp : checkExpR M2 S2 r 8 (r ^ 1) (geoSum r 1) = true := by
          have h1 := hok.1
          rw [if_pos hnsf] at h1
          simpa [geoSum, add_comm] using h1
        exact checkExpR_sound hexp (by omega) hd1 hrs hs2 hs_odd he1 hbound hdef3 hS2 hE
          hmod3r hmod5r hmod23r hmod3s hmod5s hmod23s hexc
      · exact ih hok.2 (by omega) (by omega) (by omega)

private lemma checkExpQ_sound {M1 S1 q fuel c0 c r d s e E : ℕ}
    (hok : checkExpQ M1 S1 q fuel (q ^ c0) (geoSum q c0) = true)
    (hq2 : 2 ≤ q) (hq_odd : Odd q) (hle : c0 ≤ c)
    (hqr : q + 2 ≤ r) (hr_prime : r.Prime) (hr_odd : Odd r) (hr32 : 32 ≤ r) (hd1 : 1 ≤ d)
    (hrs : r + 2 ≤ s) (hs2 : 2 ≤ s) (hs_odd : Odd s) (he1 : 1 ≤ e)
    (hbound : M1 * q ^ c * r ^ d * s ^ e < B)
    (hdef2 : S1 * geoSum q c < 2 * (M1 * q ^ c))
    (hdef3 : S1 * geoSum q c * geoSum r d < 2 * (M1 * q ^ c * r ^ d))
    (hS1 : 22 < S1)
    (habund : 2 * (M1 * q ^ c * r ^ d * s ^ e) < S1 * geoSum q c * geoSum r d * geoSum s e)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hmod3q : geoSum q c % 3 ≠ 0) (hmod5q : geoSum q c % 5 ≠ 0) (hmod23q : geoSum q c % 23 ≠ 0)
    (hmod3r : geoSum r d % 3 ≠ 0) (hmod5r : geoSum r d % 5 ≠ 0) (hmod23r : geoSum r d % 23 ≠ 0)
    (hmod3s : geoSum s e % 3 ≠ 0) (hmod5s : geoSum s e % 5 ≠ 0) (hmod23s : geoSum s e % 23 ≠ 0)
    (hexc : S1 * geoSum q c * geoSum r d * geoSum s e = 2 * (M1 * q ^ c * r ^ d) * s ^ e + E) :
    False := by
  induction fuel generalizing c0 with
  | zero => simp [checkExpQ] at hok
  | succ fuel ih =>
    unfold checkExpQ at hok
    split at hok
    · next hge =>
      have h1 : q ^ c0 ≤ q ^ c := Nat.pow_le_pow_right (by omega) hle
      have h2 : q + 2 ≤ r ^ d := hqr.trans (Nat.le_self_pow (by omega) r)
      have h3 : q + 4 ≤ s ^ e := (by omega : q + 4 ≤ s).trans (Nat.le_self_pow (by omega) s)
      have h4 : M1 * q ^ c0 * (q + 2) * (q + 4) ≤ M1 * q ^ c * r ^ d * s ^ e :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2) h3
      omega
    · simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hok
        have hcond : ((geoSum q c % 3 != 0) = true ∧ (geoSum q c % 5 != 0) = true) ∧
            (geoSum q c % 23 != 0) = true :=
          ⟨⟨bne_iff_ne.mpr hmod3q, bne_iff_ne.mpr hmod5q⟩, bne_iff_ne.mpr hmod23q⟩
        have hr_ok : checkR (M1 * q ^ c) (S1 * geoSum q c) 4500 (q + 2) = true := by
          have h1 := hok.1
          rw [if_pos hcond, if_pos hdef2] at h1
          exact h1
        have hS2_gt : 22 < S1 * geoSum q c := by
          have : 1 ≤ geoSum q c := geoSum_pos q c
          nlinarith
        have hpar : r % 2 = (q + 2) % 2 := by
          obtain ⟨u, hu⟩ := hq_odd
          obtain ⟨v, hv⟩ := hr_odd
          omega
        exact checkR_sound hr_ok (by omega) hqr hpar hr_prime hr32 hd1 hrs hs2 hs_odd he1
          hbound hdef3 hS2_gt habund hE hmod3r hmod5r hmod23r hmod3s hmod5s hmod23s hexc
      · have hnext1 : q ^ c0 * q = q ^ (c0 + 1) := (pow_succ q c0).symm
        have hnext2 : geoSum q c0 * q + 1 = geoSum q (c0 + 1) := rfl
        rw [hnext1, hnext2] at hok
        exact ih hok.2 (by omega)

private lemma checkQ_sound {M1 S1 fuel q0 q c r d s e E : ℕ}
    (hok : checkQ M1 S1 fuel q0 = true)
    (hq0_2 : 2 ≤ q0) (hle : q0 ≤ q) (hpar : q % 2 = q0 % 2)
    (hq_prime : q.Prime) (hq_odd : Odd q) (hq32 : 32 ≤ q) (hc1 : 1 ≤ c)
    (hqr : q + 2 ≤ r) (hr_prime : r.Prime) (hr_odd : Odd r) (hr32 : 32 ≤ r) (hd1 : 1 ≤ d)
    (hrs : r + 2 ≤ s) (hs2 : 2 ≤ s) (hs_odd : Odd s) (he1 : 1 ≤ e)
    (hbound : M1 * q ^ c * r ^ d * s ^ e < B)
    (hdef2 : S1 * geoSum q c < 2 * (M1 * q ^ c))
    (hdef3 : S1 * geoSum q c * geoSum r d < 2 * (M1 * q ^ c * r ^ d))
    (hS1 : 22 < S1)
    (habund : 2 * (M1 * q ^ c * r ^ d * s ^ e) < S1 * geoSum q c * geoSum r d * geoSum s e)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hmod3q : geoSum q c % 3 ≠ 0) (hmod5q : geoSum q c % 5 ≠ 0) (hmod23q : geoSum q c % 23 ≠ 0)
    (hmod3r : geoSum r d % 3 ≠ 0) (hmod5r : geoSum r d % 5 ≠ 0) (hmod23r : geoSum r d % 23 ≠ 0)
    (hmod3s : geoSum s e % 3 ≠ 0) (hmod5s : geoSum s e % 5 ≠ 0) (hmod23s : geoSum s e % 23 ≠ 0)
    (hexc : S1 * geoSum q c * geoSum r d * geoSum s e = 2 * (M1 * q ^ c * r ^ d) * s ^ e + E) :
    False := by
  induction fuel generalizing q0 with
  | zero => simp [checkQ] at hok
  | succ fuel ih =>
    unfold checkQ at hok
    split at hok
    · next hstop =>
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      rcases hstop with hratio | hsize
      · have hgq : geoSum q c * (q0 - 1) < q0 * q ^ c := geoSum_mono_bound hq0_2 hle c
        have hgr : geoSum r d * (q0 - 1) < q0 * r ^ d :=
          geoSum_mono_bound hq0_2 (by omega) d
        have hgs : geoSum s e * (q0 - 1) < q0 * s ^ e :=
          geoSum_mono_bound hq0_2 (by omega) e
        have hprod1 : (geoSum q c * (q0 - 1)) * (geoSum r d * (q0 - 1)) <
            (q0 * q ^ c) * (q0 * r ^ d) := Nat.mul_lt_mul'' hgq hgr
        have hprod : ((geoSum q c * (q0 - 1)) * (geoSum r d * (q0 - 1))) *
            (geoSum s e * (q0 - 1)) <
            ((q0 * q ^ c) * (q0 * r ^ d)) * (q0 * s ^ e) := Nat.mul_lt_mul'' hprod1 hgs
        have hS1pos : 0 < S1 := by omega
        have h1 : S1 * geoSum q c * geoSum r d * geoSum s e *
            ((q0 - 1) * (q0 - 1) * (q0 - 1)) <
            S1 * q0 * q0 * q0 * (q ^ c * r ^ d * s ^ e) := by
          calc S1 * geoSum q c * geoSum r d * geoSum s e * ((q0 - 1) * (q0 - 1) * (q0 - 1))
              = S1 * (((geoSum q c * (q0 - 1)) * (geoSum r d * (q0 - 1))) *
                  (geoSum s e * (q0 - 1))) := by ring
            _ < S1 * (((q0 * q ^ c) * (q0 * r ^ d)) * (q0 * s ^ e)) :=
                Nat.mul_lt_mul_of_pos_left hprod hS1pos
            _ = S1 * q0 * q0 * q0 * (q ^ c * r ^ d * s ^ e) := by ring
        have h2 : 2 * M1 * (q0 - 1) * (q0 - 1) * (q0 - 1) * (q ^ c * r ^ d * s ^ e) <
            S1 * geoSum q c * geoSum r d * geoSum s e *
            ((q0 - 1) * (q0 - 1) * (q0 - 1)) := by
          have hpos : 0 < (q0 - 1) * (q0 - 1) * (q0 - 1) :=
            Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
          calc 2 * M1 * (q0 - 1) * (q0 - 1) * (q0 - 1) * (q ^ c * r ^ d * s ^ e)
              = 2 * (M1 * q ^ c * r ^ d * s ^ e) * ((q0 - 1) * (q0 - 1) * (q0 - 1)) := by ring
            _ < S1 * geoSum q c * geoSum r d * geoSum s e *
                  ((q0 - 1) * (q0 - 1) * (q0 - 1)) :=
                Nat.mul_lt_mul_of_pos_right habund hpos
        have h3 : 2 * M1 * (q0 - 1) * (q0 - 1) * (q0 - 1) * (q ^ c * r ^ d * s ^ e) <
            S1 * q0 * q0 * q0 * (q ^ c * r ^ d * s ^ e) := h2.trans h1
        have h4 : 2 * M1 * (q0 - 1) * (q0 - 1) * (q0 - 1) < S1 * q0 * q0 * q0 :=
          Nat.lt_of_mul_lt_mul_right h3
        omega
      · have h1 : q0 ≤ q ^ c := hle.trans (Nat.le_self_pow (by omega) q)
        have h2 : q0 + 2 ≤ r ^ d := (by omega : q0 + 2 ≤ r).trans (Nat.le_self_pow (by omega) r)
        have h3 : q0 + 4 ≤ s ^ e := (by omega : q0 + 4 ≤ s).trans (Nat.le_self_pow (by omega) s)
        have h4 : M1 * q0 * (q0 + 2) * (q0 + 4) ≤ M1 * q ^ c * r ^ d * s ^ e :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2) h3
        omega
    · simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hok
        have hnsf : noSmallFactor q = true := noSmallFactor_of_prime hq_prime hq32
        have hexp : checkExpQ M1 S1 q 8 (q ^ 1) (geoSum q 1) = true := by
          have h1 := hok.1
          rw [if_pos hnsf] at h1
          simpa [geoSum, add_comm] using h1
        exact checkExpQ_sound hexp (by omega) hq_odd hc1 hqr hr_prime hr_odd hr32 hd1
          hrs hs2 hs_odd he1 hbound hdef2 hdef3 hS1 habund hE hmod3q hmod5q hmod23q
          hmod3r hmod5r hmod23r hmod3s hmod5s hmod23s hexc
      · exact ih hok.2 (by omega) (by omega) (by omega)

private lemma checkExpP_sound {M0 S0 p fuel b0 b q c r d s e E : ℕ}
    (hok : checkExpP M0 S0 p fuel (p ^ b0) (geoSum p b0) = true)
    (hp2 : 2 ≤ p) (hp_odd : Odd p) (hle : b0 ≤ b)
    (hpq : p + 2 ≤ q) (hq_prime : q.Prime) (hq_odd : Odd q) (hq32 : 32 ≤ q) (hc1 : 1 ≤ c)
    (hqr : q + 2 ≤ r) (hr_prime : r.Prime) (hr_odd : Odd r) (hr32 : 32 ≤ r) (hd1 : 1 ≤ d)
    (hrs : r + 2 ≤ s) (hs2 : 2 ≤ s) (hs_odd : Odd s) (he1 : 1 ≤ e)
    (hbound : M0 * p ^ b * q ^ c * r ^ d * s ^ e < B)
    (hdef1 : S0 * geoSum p b < 2 * (M0 * p ^ b))
    (hdef2 : S0 * geoSum p b * geoSum q c < 2 * (M0 * p ^ b * q ^ c))
    (hdef3 : S0 * geoSum p b * geoSum q c * geoSum r d < 2 * (M0 * p ^ b * q ^ c * r ^ d))
    (hS0 : 22 < S0)
    (habund : 2 * (M0 * p ^ b * q ^ c * r ^ d * s ^ e) <
      S0 * geoSum p b * geoSum q c * geoSum r d * geoSum s e)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hmod3p : geoSum p b % 3 ≠ 0) (hmod5p : geoSum p b % 5 ≠ 0) (hmod23p : geoSum p b % 23 ≠ 0)
    (hmod3q : geoSum q c % 3 ≠ 0) (hmod5q : geoSum q c % 5 ≠ 0) (hmod23q : geoSum q c % 23 ≠ 0)
    (hmod3r : geoSum r d % 3 ≠ 0) (hmod5r : geoSum r d % 5 ≠ 0) (hmod23r : geoSum r d % 23 ≠ 0)
    (hmod3s : geoSum s e % 3 ≠ 0) (hmod5s : geoSum s e % 5 ≠ 0) (hmod23s : geoSum s e % 23 ≠ 0)
    (hexc : S0 * geoSum p b * geoSum q c * geoSum r d * geoSum s e =
      2 * (M0 * p ^ b * q ^ c * r ^ d) * s ^ e + E) : False := by
  induction fuel generalizing b0 with
  | zero => simp [checkExpP] at hok
  | succ fuel ih =>
    unfold checkExpP at hok
    split at hok
    · next hge =>
      have h1 : p ^ b0 ≤ p ^ b := Nat.pow_le_pow_right (by omega) hle
      have h2 : p + 2 ≤ q ^ c := hpq.trans (Nat.le_self_pow (by omega) q)
      have h3 : p + 4 ≤ r ^ d := (by omega : p + 4 ≤ r).trans (Nat.le_self_pow (by omega) r)
      have h4 : p + 6 ≤ s ^ e := (by omega : p + 6 ≤ s).trans (Nat.le_self_pow (by omega) s)
      have h5 : M0 * p ^ b0 * (p + 2) * (p + 4) * (p + 6) ≤
          M0 * p ^ b * q ^ c * r ^ d * s ^ e :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M0 h1) h2) h3) h4
      omega
    · simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hok
        have hcond : ((geoSum p b % 3 != 0) = true ∧ (geoSum p b % 5 != 0) = true) ∧
            (geoSum p b % 23 != 0) = true :=
          ⟨⟨bne_iff_ne.mpr hmod3p, bne_iff_ne.mpr hmod5p⟩, bne_iff_ne.mpr hmod23p⟩
        have hq_ok : checkQ (M0 * p ^ b) (S0 * geoSum p b) 130 (p + 2) = true := by
          have h1 := hok.1
          rw [if_pos hcond, if_pos hdef1] at h1
          exact h1
        have hS1_gt : 22 < S0 * geoSum p b := by
          have : 1 ≤ geoSum p b := geoSum_pos p b
          nlinarith
        have hpar : q % 2 = (p + 2) % 2 := by
          obtain ⟨u, hu⟩ := hp_odd
          obtain ⟨v, hv⟩ := hq_odd
          omega
        exact checkQ_sound hq_ok (by omega) hpq hpar hq_prime hq_odd hq32 hc1 hqr
          hr_prime hr_odd hr32 hd1 hrs hs2 hs_odd he1 hbound hdef2 hdef3 hS1_gt habund hE
          hmod3q hmod5q hmod23q hmod3r hmod5r hmod23r hmod3s hmod5s hmod23s hexc
      · have hnext1 : p ^ b0 * p = p ^ (b0 + 1) := (pow_succ p b0).symm
        have hnext2 : geoSum p b0 * p + 1 = geoSum p (b0 + 1) := rfl
        rw [hnext1, hnext2] at hok
        exact ih hok.2 (by omega)

private lemma checkPRange_sound {M0 S0 pHi fuel p0 p b q c r d s e E : ℕ}
    (hok : checkPRange M0 S0 pHi fuel p0 = true)
    (hp0_2 : 2 ≤ p0) (hle : p0 ≤ p) (hlt_hi : p < pHi) (hpar : p % 2 = p0 % 2)
    (hp_prime : p.Prime) (hp_odd : Odd p) (hp32 : 32 ≤ p) (hb1 : 1 ≤ b)
    (hpq : p + 2 ≤ q) (hq_prime : q.Prime) (hq_odd : Odd q) (hq32 : 32 ≤ q) (hc1 : 1 ≤ c)
    (hqr : q + 2 ≤ r) (hr_prime : r.Prime) (hr_odd : Odd r) (hr32 : 32 ≤ r) (hd1 : 1 ≤ d)
    (hrs : r + 2 ≤ s) (hs2 : 2 ≤ s) (hs_odd : Odd s) (he1 : 1 ≤ e)
    (hbound : M0 * p ^ b * q ^ c * r ^ d * s ^ e < B)
    (hdef1 : S0 * geoSum p b < 2 * (M0 * p ^ b))
    (hdef2 : S0 * geoSum p b * geoSum q c < 2 * (M0 * p ^ b * q ^ c))
    (hdef3 : S0 * geoSum p b * geoSum q c * geoSum r d < 2 * (M0 * p ^ b * q ^ c * r ^ d))
    (hS0 : 22 < S0)
    (habund : 2 * (M0 * p ^ b * q ^ c * r ^ d * s ^ e) <
      S0 * geoSum p b * geoSum q c * geoSum r d * geoSum s e)
    (hE : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22)
    (hmod3p : geoSum p b % 3 ≠ 0) (hmod5p : geoSum p b % 5 ≠ 0) (hmod23p : geoSum p b % 23 ≠ 0)
    (hmod3q : geoSum q c % 3 ≠ 0) (hmod5q : geoSum q c % 5 ≠ 0) (hmod23q : geoSum q c % 23 ≠ 0)
    (hmod3r : geoSum r d % 3 ≠ 0) (hmod5r : geoSum r d % 5 ≠ 0) (hmod23r : geoSum r d % 23 ≠ 0)
    (hmod3s : geoSum s e % 3 ≠ 0) (hmod5s : geoSum s e % 5 ≠ 0) (hmod23s : geoSum s e % 23 ≠ 0)
    (hexc : S0 * geoSum p b * geoSum q c * geoSum r d * geoSum s e =
      2 * (M0 * p ^ b * q ^ c * r ^ d) * s ^ e + E) : False := by
  induction fuel generalizing p0 with
  | zero => simp [checkPRange] at hok
  | succ fuel ih =>
    unfold checkPRange at hok
    split at hok
    · next hstop =>
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      rcases hstop with (hhi | hratio) | hsize
      · omega
      · have hgp : geoSum p b * (p0 - 1) < p0 * p ^ b := geoSum_mono_bound hp0_2 hle b
        have hgq : geoSum q c * (p0 - 1) < p0 * q ^ c :=
          geoSum_mono_bound hp0_2 (by omega) c
        have hgr : geoSum r d * (p0 - 1) < p0 * r ^ d :=
          geoSum_mono_bound hp0_2 (by omega) d
        have hgs : geoSum s e * (p0 - 1) < p0 * s ^ e :=
          geoSum_mono_bound hp0_2 (by omega) e
        have hp12 : (geoSum p b * (p0 - 1)) * (geoSum q c * (p0 - 1)) <
            (p0 * p ^ b) * (p0 * q ^ c) := Nat.mul_lt_mul'' hgp hgq
        have hp34 : (geoSum r d * (p0 - 1)) * (geoSum s e * (p0 - 1)) <
            (p0 * r ^ d) * (p0 * s ^ e) := Nat.mul_lt_mul'' hgr hgs
        have hprod : ((geoSum p b * (p0 - 1)) * (geoSum q c * (p0 - 1))) *
            ((geoSum r d * (p0 - 1)) * (geoSum s e * (p0 - 1))) <
            ((p0 * p ^ b) * (p0 * q ^ c)) * ((p0 * r ^ d) * (p0 * s ^ e)) :=
          Nat.mul_lt_mul'' hp12 hp34
        have hS0pos : 0 < S0 := by omega
        have h1 : S0 * geoSum p b * geoSum q c * geoSum r d * geoSum s e *
            ((p0 - 1) * (p0 - 1) * (p0 - 1) * (p0 - 1)) <
            S0 * p0 * p0 * p0 * p0 * (p ^ b * q ^ c * r ^ d * s ^ e) := by
          calc S0 * geoSum p b * geoSum q c * geoSum r d * geoSum s e *
                ((p0 - 1) * (p0 - 1) * (p0 - 1) * (p0 - 1))
              = S0 * (((geoSum p b * (p0 - 1)) * (geoSum q c * (p0 - 1))) *
                  ((geoSum r d * (p0 - 1)) * (geoSum s e * (p0 - 1)))) := by ring
            _ < S0 * (((p0 * p ^ b) * (p0 * q ^ c)) * ((p0 * r ^ d) * (p0 * s ^ e))) :=
                Nat.mul_lt_mul_of_pos_left hprod hS0pos
            _ = S0 * p0 * p0 * p0 * p0 * (p ^ b * q ^ c * r ^ d * s ^ e) := by ring
        have h2 : 2 * M0 * (p0 - 1) * (p0 - 1) * (p0 - 1) * (p0 - 1) *
            (p ^ b * q ^ c * r ^ d * s ^ e) <
            S0 * geoSum p b * geoSum q c * geoSum r d * geoSum s e *
            ((p0 - 1) * (p0 - 1) * (p0 - 1) * (p0 - 1)) := by
          have hpos : 0 < (p0 - 1) * (p0 - 1) * (p0 - 1) * (p0 - 1) :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
          calc 2 * M0 * (p0 - 1) * (p0 - 1) * (p0 - 1) * (p0 - 1) *
                (p ^ b * q ^ c * r ^ d * s ^ e)
              = 2 * (M0 * p ^ b * q ^ c * r ^ d * s ^ e) *
                ((p0 - 1) * (p0 - 1) * (p0 - 1) * (p0 - 1)) := by ring
            _ < S0 * geoSum p b * geoSum q c * geoSum r d * geoSum s e *
                ((p0 - 1) * (p0 - 1) * (p0 - 1) * (p0 - 1)) :=
                Nat.mul_lt_mul_of_pos_right habund hpos
        have h3 : 2 * M0 * (p0 - 1) * (p0 - 1) * (p0 - 1) * (p0 - 1) *
            (p ^ b * q ^ c * r ^ d * s ^ e) <
            S0 * p0 * p0 * p0 * p0 * (p ^ b * q ^ c * r ^ d * s ^ e) := h2.trans h1
        have h4 : 2 * M0 * (p0 - 1) * (p0 - 1) * (p0 - 1) * (p0 - 1) <
            S0 * p0 * p0 * p0 * p0 := Nat.lt_of_mul_lt_mul_right h3
        omega
      · have h1 : p0 ≤ p ^ b := hle.trans (Nat.le_self_pow (by omega) p)
        have h2 : p0 + 2 ≤ q ^ c := (by omega : p0 + 2 ≤ q).trans (Nat.le_self_pow (by omega) q)
        have h3 : p0 + 4 ≤ r ^ d := (by omega : p0 + 4 ≤ r).trans (Nat.le_self_pow (by omega) r)
        have h4 : p0 + 6 ≤ s ^ e := (by omega : p0 + 6 ≤ s).trans (Nat.le_self_pow (by omega) s)
        have h5 : M0 * p0 * (p0 + 2) * (p0 + 4) * (p0 + 6) ≤
            M0 * p ^ b * q ^ c * r ^ d * s ^ e :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M0 h1) h2) h3) h4
        omega
    · simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hok
        have hnsf : noSmallFactor p = true := noSmallFactor_of_prime hp_prime hp32
        have hexp : checkExpP M0 S0 p 8 (p ^ 1) (geoSum p 1) = true := by
          have h1 := hok.1
          rw [if_pos hnsf] at h1
          simpa [geoSum, add_comm] using h1
        exact checkExpP_sound hexp (by omega) hp_odd hb1 hpq hq_prime hq_odd hq32 hc1 hqr
          hr_prime hr_odd hr32 hd1 hrs hs2 hs_odd he1 hbound hdef1 hdef2 hdef3 hS0 habund hE
          hmod3p hmod5p hmod23p hmod3q hmod5q hmod23q hmod3r hmod5r hmod23r hmod3s hmod5s hmod23s hexc
      · exact ih hok.2 (by omega) (by omega) (by omega)

/- ### Certified evaluation of all surviving `(a, u, p)` ranges -/

set_option maxHeartbeats 8000000 in
private lemma case_2_2 : checkRange 2 2 69 167 52 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma case_2_4 : checkRange 2 4 69 167 52 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma case_2_6 : checkRange 2 6 69 167 52 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma case_4_2_a : checkRange 4 2 69 81 10 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma case_4_2_b : checkRange 4 2 81 95 10 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma case_4_2_c : checkRange 4 2 95 167 40 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma case_4_4 : checkRange 4 4 69 167 52 = true := by decide +kernel
private lemma case_4_6 : checkRange 4 6 69 167 52 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma case_6_2_a : checkRange 6 2 69 95 16 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma case_6_2_b : checkRange 6 2 95 167 40 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma case_6_4 : checkRange 6 4 69 167 52 = true := by decide +kernel
private lemma case_6_6 : checkRange 6 6 69 167 52 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma case_8_2 : checkRange 8 2 69 167 52 = true := by decide +kernel
private lemma case_8_4 : checkRange 8 4 69 167 52 = true := by decide +kernel
private lemma case_8_6 : checkRange 8 6 69 167 52 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma case_10_2 : checkRange 10 2 69 167 52 = true := by decide +kernel
private lemma case_10_4 : checkRange 10 4 69 167 52 = true := by decide +kernel
private lemma case_10_6 : checkRange 10 6 69 167 52 = true := by decide +kernel

private lemma case_12_2 : checkRange 12 2 69 167 52 = true := by decide +kernel
private lemma case_12_4 : checkRange 12 4 69 167 52 = true := by decide +kernel
private lemma case_12_6 : checkRange 12 6 69 167 52 = true := by decide +kernel

/- ### Part 4: Multiplicativity of sigma and main assembly -/

private lemma sum_divisors_mul_prime_pow {m p k : ℕ} (hp : p.Prime) (hcop : m.Coprime p) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * geoSum p k := by
  rw [(hcop.pow_right k).sum_divisors_mul, sum_divisors_prime_pow hp k]

private lemma sum_divisors_base (a u : ℕ) :
    ∑ d ∈ (81 * 5 ^ a * 23 ^ u).divisors, d = 121 * geoSum 5 a * geoSum 23 u := by
  have h81_5 : (81 : ℕ).Coprime 5 := by decide
  have h81_23 : (81 : ℕ).Coprime 23 := by decide
  have h5_23 : (5 : ℕ).Coprime 23 := by decide
  have hcop23 : (81 * 5 ^ a).Coprime 23 := h81_23.mul_left (h5_23.pow_left a)
  rw [sum_divisors_mul_prime_pow (by decide : Nat.Prime 23) hcop23,
    sum_divisors_mul_prime_pow (by decide : Nat.Prime 5) h81_5]
  have h81 : ∑ d ∈ (81 : ℕ).divisors, d = 121 := by decide
  rw [h81]

private lemma coprime_base_of_gt_23 {a u q : ℕ} (hq : q.Prime) (h23 : 23 < q) :
    (81 * 5 ^ a * 23 ^ u).Coprime q := by
  have h3 : Nat.Coprime 3 q := coprime_of_prime_lt (by decide) hq (by omega)
  have h5 : Nat.Coprime 5 q := coprime_of_prime_lt (by decide) hq (by omega)
  have h23c : Nat.Coprime 23 q := coprime_of_prime_lt (by decide) hq h23
  have h81 : Nat.Coprime 81 q := by
    rw [show (81 : ℕ) = 3 ^ 4 by decide]
    exact h3.pow_left 4
  exact (h81.mul_left (h5.pow_left a)).mul_left (h23c.pow_left u)

private lemma mod_ne_zero_of_eq_mul_add {S n m E : ℕ} (h : S = 2 * n + E)
    (hdvd : m ∣ n) (hE : E % m ≠ 0) : S % m ≠ 0 := by
  obtain ⟨k, rfl⟩ := hdvd
  rw [h, show 2 * (m * k) + E = E + m * (2 * k) by ring, Nat.add_mul_mod_self_left]
  exact hE

set_option maxHeartbeats 2000000 in
private lemma main_body :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro xs ys ⟨hslots, hseq, hlen⟩ hpc n0 hlt hweird hproper
  have hxl : xs.length = 3 := hslots.length_eq.symm
  obtain ⟨⟨p0, e0⟩, ⟨p1, a⟩, ⟨p2, u⟩, rfl⟩ := List.length_eq_three.mp hxl
  obtain ⟨⟨p, b⟩, ⟨q, c⟩, ⟨r, d⟩, ⟨s, e⟩, rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.forall₂_cons, true_implies] at hslots
  rcases hslots with ⟨⟨_, rfl, _, rfl⟩, ⟨_, rfl, ha2, _⟩, ⟨_, rfl, hu1, _⟩, _⟩
  change (69 ≤ p ∧ 2 < p ∧ p.Prime ∧ Odd p ∧ 0 < b ∧
          p + 2 ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < c ∧
          q + 2 ≤ r ∧ 2 < r ∧ r.Prime ∧ Odd r ∧ 0 < d ∧
          r + 2 ≤ s ∧ 2 < s ∧ s.Prime ∧ Odd s ∧ 0 < e ∧ True) at hseq
  rcases hseq with ⟨hp69, _, hp_prime, hp_odd, hb1,
    hpq, _, hq_prime, hq_odd, hc1,
    hqr, _, hr_prime, hr_odd, hd1,
    hrs, _, hs_prime, hs_odd, he1, _⟩
  -- Define prefix products M0, M1, M2, M3 and full n
  set M0 : ℕ := 81 * 5 ^ a * 23 ^ u
  set M1 : ℕ := M0 * p ^ b
  set M2 : ℕ := M1 * q ^ c
  set M3 : ℕ := M2 * r ^ d
  set n : ℕ := M3 * s ^ e
  have hn_eq : n0 = n := by
    simp only [n0, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, n, M3, M2, M1, M0]
    ring
  rw [hn_eq] at hlt hweird hproper
  have hbound : n < B := hlt
  have hM0_ge : 46575 ≤ M0 := by
    have h5 : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha2
    have h23 : 23 ^ 1 ≤ 23 ^ u := Nat.pow_le_pow_right (by decide) hu1
    have : 81 * 5 ^ 2 * 23 ^ 1 ≤ 81 * 5 ^ a * 23 ^ u :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5) h23
    dsimp only [M0]
    omega
  have hM1_ge : 46575 * 69 ≤ M1 := by
    have : 69 ≤ p ^ b := hp69.trans (Nat.le_self_pow (by omega) p)
    exact Nat.mul_le_mul hM0_ge this
  have hM2_ge : 46575 * 69 * 71 ≤ M2 := by
    have : 71 ≤ q ^ c := (by omega : 71 ≤ q).trans (Nat.le_self_pow (by omega) q)
    exact Nat.mul_le_mul hM1_ge this
  have hM3_ge : 46575 * 69 * 71 * 73 ≤ M3 := by
    have : 73 ≤ r ^ d := (by omega : 73 ≤ r).trans (Nat.le_self_pow (by omega) r)
    exact Nat.mul_le_mul hM2_ge this
  -- Coprimality between prefix products and successive primes
  have hcop_23 : (81 * 5 ^ a).Coprime 23 :=
    (by decide : Nat.Coprime 81 23).mul_left ((by decide : Nat.Coprime 5 23).pow_left a)
  have hcop_p : M0.Coprime p := coprime_base_of_gt_23 hp_prime (by omega)
  have hcop_q : M1.Coprime q :=
    (coprime_base_of_gt_23 hq_prime (by omega)).mul_left
      ((coprime_of_prime_lt hp_prime hq_prime (by omega)).pow_left b)
  have hcop_r : M2.Coprime r :=
    ((coprime_base_of_gt_23 hr_prime (by omega)).mul_left
      ((coprime_of_prime_lt hp_prime hr_prime (by omega)).pow_left b)).mul_left
      ((coprime_of_prime_lt hq_prime hr_prime (by omega)).pow_left c)
  have hcop_s : M3.Coprime s :=
    (((coprime_base_of_gt_23 hs_prime (by omega)).mul_left
      ((coprime_of_prime_lt hp_prime hs_prime (by omega)).pow_left b)).mul_left
      ((coprime_of_prime_lt hq_prime hs_prime (by omega)).pow_left c)).mul_left
      ((coprime_of_prime_lt hr_prime hs_prime (by omega)).pow_left d)
  -- Exact divisor sums
  set S0 : ℕ := 121 * geoSum 5 a * geoSum 23 u
  set S1 : ℕ := S0 * geoSum p b
  set S2 : ℕ := S1 * geoSum q c
  set S3 : ℕ := S2 * geoSum r d
  set S4 : ℕ := S3 * geoSum s e
  have hsig0 : ∑ d ∈ M0.divisors, d = S0 := sum_divisors_base a u
  have hsig1 : ∑ d ∈ M1.divisors, d = S1 := by
    rw [show M1 = M0 * p ^ b from rfl, sum_divisors_mul_prime_pow hp_prime hcop_p, hsig0]
  have hsig2 : ∑ d ∈ M2.divisors, d = S2 := by
    rw [show M2 = M1 * q ^ c from rfl, sum_divisors_mul_prime_pow hq_prime hcop_q, hsig1]
  have hsig3 : ∑ d ∈ M3.divisors, d = S3 := by
    rw [show M3 = M2 * r ^ d from rfl, sum_divisors_mul_prime_pow hr_prime hcop_r, hsig2]
  have hsig4 : ∑ d ∈ n.divisors, d = S4 := by
    rw [show n = M3 * s ^ e from rfl, sum_divisors_mul_prime_pow hs_prime hcop_s, hsig3]
  -- Abundance of n
  have habund : 2 * n < S4 := by
    have ha := hweird.1
    unfold Nat.Abundant at ha
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [hsig4] at htot
    omega
  -- Upper bound p < 167 directly from abundance
  have hp_lt_167 : p < 167 := by
    by_contra! hp167
    have h5_bd : geoSum 5 a * 4 < 5 * 5 ^ a := geoSum_lt_bound (by decide) a
    have h23_bd : geoSum 23 u * 22 < 23 * 23 ^ u := geoSum_lt_bound (by decide) u
    have h523 := Nat.mul_lt_mul'' h5_bd h23_bd
    have hS0_bd : 7128 * S0 < 13915 * M0 := by
      have hL : 7128 * S0 = 81 * 121 * ((geoSum 5 a * 4) * (geoSum 23 u * 22)) := by
        dsimp only [S0]; ring
      have hR : 13915 * M0 = 81 * 121 * ((5 * 5 ^ a) * (23 * 23 ^ u)) := by
        dsimp only [M0]; ring
      rw [hL, hR]
      exact Nat.mul_lt_mul_of_pos_left h523 (by decide)
    have hgp : geoSum p b * 166 < 167 * p ^ b := geoSum_mono_bound (q := 167) (by decide) hp167 b
    have hgq : geoSum q c * 166 < 167 * q ^ c := geoSum_mono_bound (q := 167) (by decide) (by omega) c
    have hgr : geoSum r d * 166 < 167 * r ^ d := geoSum_mono_bound (q := 167) (by decide) (by omega) d
    have hgs : geoSum s e * 166 < 167 * s ^ e := geoSum_mono_bound (q := 167) (by decide) (by omega) e
    have hp12 : (geoSum p b * 166) * (geoSum q c * 166) < (167 * p ^ b) * (167 * q ^ c) :=
      Nat.mul_lt_mul'' hgp hgq
    have hp34 : (geoSum r d * 166) * (geoSum s e * 166) < (167 * r ^ d) * (167 * s ^ e) :=
      Nat.mul_lt_mul'' hgr hgs
    have htail : ((geoSum p b * 166) * (geoSum q c * 166)) *
        ((geoSum r d * 166) * (geoSum s e * 166)) <
        ((167 * p ^ b) * (167 * q ^ c)) * ((167 * r ^ d) * (167 * s ^ e)) :=
      Nat.mul_lt_mul'' hp12 hp34
    have hall := Nat.mul_lt_mul'' hS0_bd htail
    have hLHS : 7128 * S0 * (((geoSum p b * 166) * (geoSum q c * 166)) *
        ((geoSum r d * 166) * (geoSum s e * 166))) = 7128 * 166 ^ 4 * S4 := by
      dsimp only [S4, S3, S2, S1]; ring
    have hRHS : 13915 * M0 * (((167 * p ^ b) * (167 * q ^ c)) *
        ((167 * r ^ d) * (167 * s ^ e))) = 13915 * 167 ^ 4 * n := by
      dsimp only [n, M3, M2, M1]; ring
    rw [hLHS, hRHS] at hall
    have hnum : 13915 * 167 ^ 4 ≤ 14256 * 166 ^ 4 := by norm_num
    have h1 : 14256 * 166 ^ 4 * n < 7128 * 166 ^ 4 * S4 := by
      have : 14256 * 166 ^ 4 * n = 7128 * 166 ^ 4 * (2 * n) := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left habund (by norm_num)
    have h2 : 13915 * 167 ^ 4 * n ≤ 14256 * 166 ^ 4 * n := Nat.mul_le_mul_right n hnum
    omega
  -- Proper divisor deficiency of M1, M2, M3
  have hM1_def : S1 < 2 * M1 := by
    have hdvd : M1 ∣ n := ⟨q ^ c * r ^ d * s ^ e, by dsimp only [n, M3, M2]; ring⟩
    have hlt_n : M1 < n := by
      have h1 : 1 < q ^ c * r ^ d * s ^ e := by
        have hq1 : 1 < q ^ c := Nat.one_lt_pow (by omega) hq_prime.one_lt
        have hr1 : 1 ≤ r ^ d := Nat.one_le_pow d r hr_prime.pos
        have hs1 : 1 ≤ s ^ e := Nat.one_le_pow e s hs_prime.pos
        have hqr1 : 1 < q ^ c * r ^ d := by nlinarith
        nlinarith
      calc M1 = M1 * 1 := (mul_one M1).symm
        _ < M1 * (q ^ c * r ^ d * s ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ = n := by dsimp only [n, M3, M2]; ring
    have hdef := hproper M1 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt_n⟩)
    unfold Nat.Deficient at hdef
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := M1)
    rw [hsig1] at htot
    omega
  have hM2_def : S2 < 2 * M2 := by
    have hdvd : M2 ∣ n := ⟨r ^ d * s ^ e, by dsimp only [n, M3]; ring⟩
    have hlt_n : M2 < n := by
      have h1 : 1 < r ^ d * s ^ e := by
        have hr1 : 1 < r ^ d := Nat.one_lt_pow (by omega) hr_prime.one_lt
        have hs1 : 1 ≤ s ^ e := Nat.one_le_pow e s hs_prime.pos
        nlinarith
      calc M2 = M2 * 1 := (mul_one M2).symm
        _ < M2 * (r ^ d * s ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ = n := by dsimp only [n, M3]; ring
    have hdef := hproper M2 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt_n⟩)
    unfold Nat.Deficient at hdef
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := M2)
    rw [hsig2] at htot
    omega
  have hM3_def : S3 < 2 * M3 := by
    have hdvd : M3 ∣ n := ⟨s ^ e, rfl⟩
    have hlt_n : M3 < n := by
      have hs1 : 1 < s ^ e := Nat.one_lt_pow (by omega) hs_prime.one_lt
      exact lt_mul_of_one_lt_right (by omega) hs1
    have hdef := hproper M3 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt_n⟩)
    unfold Nat.Deficient at hdef
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := M3)
    rw [hsig3] at htot
    omega
  -- Subset-sum lifting from 81 * 5^a through 23^u, p^b, q^c, r^d
  obtain ⟨Ra, hcova, hRa_bd⟩ := goodCov_base_5 a ha2
  have h81a_ge : 2025 ≤ 81 * 5 ^ a := by
    have : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha2
    nlinarith
  have h23_step : 22 + 2 * 23 ≤ Ra := by omega
  set R0 : ℕ := 23 ^ u * Ra
  have hcov0 : GoodCov M0 R0 :=
    goodCov_mul_prime_pow (by positivity) (by decide : Nat.Prime 23) hcop_23 hcova h23_step hu1
  have hR0_bd : 2 * M0 ≤ 3 * R0 := by
    calc 2 * M0 = 23 ^ u * (2 * (81 * 5 ^ a)) := by dsimp only [M0]; ring
      _ ≤ 23 ^ u * (3 * Ra) := Nat.mul_le_mul_left _ hRa_bd
      _ = 3 * R0 := by dsimp only [R0]; ring
  have hp_step : 22 + 2 * p ≤ R0 := by omega
  set R1 : ℕ := p ^ b * R0
  have hcov1 : GoodCov M1 R1 :=
    goodCov_mul_prime_pow (by omega) hp_prime hcop_p hcov0 hp_step hb1
  have hR1_bd : 2 * M1 ≤ 3 * R1 := by
    calc 2 * M1 = p ^ b * (2 * M0) := by dsimp only [M1]; ring
      _ ≤ p ^ b * (3 * R0) := Nat.mul_le_mul_left _ hR0_bd
      _ = 3 * R1 := by dsimp only [R1]; ring
  have hq_step : 22 + 2 * q ≤ R1 := by
    have hq3 : M1 * q ^ 3 < B := by
      have h1 : q ≤ q ^ c := Nat.le_self_pow (by omega) q
      have h2 : q ≤ r ^ d := (by omega : q ≤ r).trans (Nat.le_self_pow (by omega) r)
      have h3 : q ≤ s ^ e := (by omega : q ≤ s).trans (Nat.le_self_pow (by omega) s)
      have h4 : M1 * q ^ 3 ≤ n := by
        calc M1 * q ^ 3 = M1 * q * q * q := by ring
          _ ≤ M1 * q ^ c * r ^ d * s ^ e :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 h1) h2) h3
          _ = n := rfl
      omega
    have hq_le : q < 100000 := by
      by_contra! hbig
      have h1 : 46575 * 69 * 100000 ^ 3 ≤ M1 * q ^ 3 :=
        Nat.mul_le_mul hM1_ge (Nat.pow_le_pow_left hbig 3)
      have h2 : B ≤ 46575 * 69 * 100000 ^ 3 := by norm_num [B]
      omega
    omega
  set R2 : ℕ := q ^ c * R1
  have hcov2 : GoodCov M2 R2 :=
    goodCov_mul_prime_pow (by positivity) hq_prime hcop_q hcov1 hq_step hc1
  have hR2_bd : 2 * M2 ≤ 3 * R2 := by
    calc 2 * M2 = q ^ c * (2 * M1) := by dsimp only [M2]; ring
      _ ≤ q ^ c * (3 * R1) := Nat.mul_le_mul_left _ hR1_bd
      _ = 3 * R2 := by dsimp only [R2]; ring
  have hr_step : 22 + 2 * r ≤ R2 := by
    have hr2 : M2 * r ^ 2 < B := by
      have h1 : r ≤ r ^ d := Nat.le_self_pow (by omega) r
      have h2 : r ≤ s ^ e := (by omega : r ≤ s).trans (Nat.le_self_pow (by omega) s)
      have h3 : M2 * r ^ 2 ≤ n := by
        calc M2 * r ^ 2 = M2 * r * r := by ring
          _ ≤ M2 * r ^ d * s ^ e := Nat.mul_le_mul (Nat.mul_le_mul_left M2 h1) h2
          _ = n := rfl
      omega
    have hr_le : r < 2500000 := by
      by_contra! hbig
      have h1 : 46575 * 69 * 71 * 2500000 ^ 2 ≤ M2 * r ^ 2 :=
        Nat.mul_le_mul hM2_ge (Nat.pow_le_pow_left hbig 2)
      have h2 : B ≤ 46575 * 69 * 71 * 2500000 ^ 2 := by norm_num [B]
      omega
    omega
  set R3 : ℕ := r ^ d * R2
  have hcov3 : GoodCov M3 R3 :=
    goodCov_mul_prime_pow (by positivity) hr_prime hcop_r hcov2 hr_step hd1
  have hR3_bd : 2 * M3 ≤ 3 * R3 := by
    calc 2 * M3 = r ^ d * (2 * M2) := by dsimp only [M3]; ring
      _ ≤ r ^ d * (3 * R2) := Nat.mul_le_mul_left _ hR2_bd
      _ = 3 * R3 := by dsimp only [R3]; ring
  -- Discharge the edge case R3 < 22 + 2 * s
  have hs_step : 22 + 2 * s ≤ R3 := by
    by_contra! hR3_lt
    have hM3_s_lt : M3 * s < B := by
      have h1 : s ≤ s ^ e := Nat.le_self_pow (by omega) s
      have h2 : M3 * s ≤ n := Nat.mul_le_mul_left M3 h1
      omega
    have hM3_le_3s : 2 * M3 ≤ 63 + 6 * s := by omega
    have hM3_bound : M3 ≤ 54772255783 := by
      by_contra! hbig
      have h1 : 2 * M3 - 63 ≤ 6 * s := by omega
      have h2 : M3 * (2 * M3 - 63) ≤ M3 * (6 * s) := Nat.mul_le_mul_left M3 h1
      have h3 : M3 * (6 * s) < 6 * B := by
        calc M3 * (6 * s) = 6 * (M3 * s) := by ring
          _ < 6 * B := Nat.mul_lt_mul_of_pos_left hM3_s_lt (by decide)
      have h4 : 54772255784 * (2 * 54772255784 - 63) ≤ M3 * (2 * M3 - 63) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h5 : 6 * B ≤ 54772255784 * (2 * 54772255784 - 63) := by norm_num [B]
      omega
    have ha_eq : a = 2 := by
      by_contra hne
      have ha3 : 3 ≤ a := by omega
      have h5 : 5 ^ 3 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha3
      have h23 : 23 ^ 1 ≤ 23 ^ u := Nat.pow_le_pow_right (by decide) hu1
      have hp1 : 69 ≤ p ^ b := hp69.trans (Nat.le_self_pow (by omega) p)
      have hq1 : 71 ≤ q ^ c := (by omega : 71 ≤ q).trans (Nat.le_self_pow (by omega) q)
      have hr1 : 73 ≤ r ^ d := (by omega : 73 ≤ r).trans (Nat.le_self_pow (by omega) r)
      have hge : 81 * 5 ^ 3 * 23 ^ 1 * 69 * 71 * 73 ≤ M3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5) h23) hp1) hq1) hr1
      omega
    have hu_eq : u = 1 := by
      by_contra hne
      have hu2 : 2 ≤ u := by omega
      have h5 : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha2
      have h23 : 23 ^ 2 ≤ 23 ^ u := Nat.pow_le_pow_right (by decide) hu2
      have hp1 : 69 ≤ p ^ b := hp69.trans (Nat.le_self_pow (by omega) p)
      have hq1 : 71 ≤ q ^ c := (by omega : 71 ≤ q).trans (Nat.le_self_pow (by omega) q)
      have hr1 : 73 ≤ r ^ d := (by omega : 73 ≤ r).trans (Nat.le_self_pow (by omega) r)
      have hge : 81 * 5 ^ 2 * 23 ^ 2 * 69 * 71 * 73 ≤ M3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5) h23) hp1) hq1) hr1
      omega
    have hb_eq : b = 1 := by
      by_contra hne
      have hb2 : 2 ≤ b := by omega
      have hp2 : 69 ^ 2 ≤ p ^ b :=
        (Nat.pow_le_pow_left hp69 2).trans (Nat.pow_le_pow_right (by omega) hb2)
      have hq1 : 71 ≤ q ^ c := (by omega : 71 ≤ q).trans (Nat.le_self_pow (by omega) q)
      have hr1 : 73 ≤ r ^ d := (by omega : 73 ≤ r).trans (Nat.le_self_pow (by omega) r)
      have hge : 46575 * 69 ^ 2 * 71 * 73 ≤ M3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM0_ge hp2) hq1) hr1
      omega
    have hc_eq : c = 1 := by
      by_contra hne
      have hc2 : 2 ≤ c := by omega
      have hq2 : 71 ^ 2 ≤ q ^ c :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) hc2)
      have hr1 : 73 ≤ r ^ d := (by omega : 73 ≤ r).trans (Nat.le_self_pow (by omega) r)
      have hge : 46575 * 69 * 71 ^ 2 * 73 ≤ M3 :=
        Nat.mul_le_mul (Nat.mul_le_mul hM1_ge hq2) hr1
      omega
    have hd_eq : d = 1 := by
      by_contra hne
      have hd2 : 2 ≤ d := by omega
      have hr2 : 73 ^ 2 ≤ r ^ d :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) hd2)
      have hge : 46575 * 69 * 71 * 73 ^ 2 ≤ M3 :=
        Nat.mul_le_mul hM2_ge hr2
      omega
    have hM3_exact : M3 = 46575 * p * q * r := by
      dsimp only [M3, M2, M1, M0]
      rw [ha_eq, hu_eq, hb_eq, hc_eq, hd_eq]
      ring
    have hS3_exact : S3 = 90024 * (p + 1) * (q + 1) * (r + 1) := by
      dsimp only [S3, S2, S1, S0]
      rw [ha_eq, hu_eq, hb_eq, hc_eq, hd_eq]
      simp only [geoSum]
      ring
    have hpqr_le : p * q * r ≤ 1176001 := by
      have hmul : 46575 * (p * q * r) ≤ 54772255783 := by
        calc 46575 * (p * q * r) = 46575 * p * q * r := by ring
          _ = M3 := hM3_exact.symm
          _ ≤ 54772255783 := hM3_bound
      omega
    have hS3_pos : 0 < S3 := by
      rw [hS3_exact]
      positivity
    have hDs_lt : (2 * M3 - S3) * s < 2 * M3 := by
      have hgs : geoSum s e * (s - 1) < s * s ^ e := geoSum_lt_bound (by omega) e
      have h1 : 2 * M3 * s ^ e * (s - 1) < S3 * (s * s ^ e) := by
        calc 2 * M3 * s ^ e * (s - 1) = 2 * n * (s - 1) := by dsimp only [n]; ring
          _ < S4 * (s - 1) := Nat.mul_lt_mul_of_pos_right habund (by omega)
          _ = S3 * (geoSum s e * (s - 1)) := by dsimp only [S4]; ring
          _ < S3 * (s * s ^ e) := Nat.mul_lt_mul_of_pos_left hgs hS3_pos
      have h2 : 2 * M3 * (s - 1) * s ^ e < S3 * s * s ^ e := by
        calc 2 * M3 * (s - 1) * s ^ e = 2 * M3 * s ^ e * (s - 1) := by ring
          _ < S3 * (s * s ^ e) := h1
          _ = S3 * s * s ^ e := by ring
      have h3 : 2 * M3 * (s - 1) < S3 * s := Nat.lt_of_mul_lt_mul_right h2
      have h4 : 2 * M3 * s = 2 * M3 * (s - 1) + 2 * M3 := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
      have h5 : (2 * M3 - S3) * s + S3 * s = 2 * M3 * s := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hbig : (2 * M3 - S3) * (2 * M3 - 63) < 12 * M3 := by
      have h1 : (2 * M3 - S3) * (2 * M3 - 63) ≤ (2 * M3 - S3) * (6 * s) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : (2 * M3 - S3) * (6 * s) = 6 * ((2 * M3 - S3) * s) := by ring
      omega
    rw [hM3_exact, hS3_exact] at hM3_def hbig
    have hp_par : p % 2 = 1 := by obtain ⟨k, hk⟩ := hp_odd; omega
    exact checkSmallSP_sound smallS_ok hp69 (by omega) hp_prime hp_odd (by omega)
      hpq hq_prime hq_odd (by omega) hqr hr_prime hr_odd (by omega) hpqr_le hM3_def hbig
  -- Main branch: 22 + 2 * s <= R3, so GoodCov n R4 holds
  set R4 : ℕ := s ^ e * R3
  have hcov4 : GoodCov n R4 :=
    goodCov_mul_prime_pow (by positivity) hs_prime hcop_s hcov3 hs_step he1
  have hR4_bd : 2 * n ≤ 3 * R4 := by
    calc 2 * n = s ^ e * (2 * M3) := by dsimp only [n]; ring
      _ ≤ s ^ e * (3 * R3) := Nat.mul_le_mul_left _ hR3_bd
      _ = 3 * R4 := by dsimp only [R4]; ring
  -- Excess E = S4 - 2 * n in {2, 7, 11, 22}
  set E : ℕ := S4 - 2 * n
  have hE_eq : S4 = 2 * n + E := by omega
  have hE_lt_R4 : E ≤ R4 ∧ E < n := by
    have hgs := geoSum_lt_bound (by omega : 2 ≤ s) e
    have h1 : S4 * (s - 1) < 2 * n * s := by
      calc S4 * (s - 1) = S3 * (geoSum s e * (s - 1)) := by dsimp only [S4]; ring
        _ < (2 * M3) * (s * s ^ e) := Nat.mul_lt_mul'' hM3_def hgs
        _ = 2 * n * s := by dsimp only [n]; ring
    have h2 : E * (s - 1) < 2 * n := by
      have hsplit : 2 * n * s = 2 * n * (s - 1) + 2 * n := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
      rw [hE_eq, add_mul, hsplit] at h1
      exact Nat.lt_of_add_lt_add_left h1
    have h3 : 74 * E ≤ E * (s - 1) := by
      calc 74 * E = E * 74 := mul_comm _ _
        _ ≤ E * (s - 1) := Nat.mul_le_mul_left E (by omega)
    have h4 : 74 * E < 2 * n := lt_of_le_of_lt h3 h2
    exact ⟨by omega, by omega⟩
  have hE_cases : E = 2 ∨ E = 7 ∨ E = 11 ∨ E = 22 := by
    by_contra hnot
    push Not at hnot
    have hdiv := hcov4 E hE_lt_R4.1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
    have hpp := pseudoperfect_of_isDivSum_excess (by positivity) (hsig4.trans hE_eq)
      hE_lt_R4.2 hdiv
    exact hweird.2 hpp
  -- Modular consequences from 3 | n, 5 | n, 23 | n and E in {2, 7, 11, 22}
  have h3_dvd_n : 3 ∣ n := ⟨27 * 5 ^ a * 23 ^ u * p ^ b * q ^ c * r ^ d * s ^ e, by
    dsimp only [n, M3, M2, M1, M0]; ring⟩
  have h5_dvd_n : 5 ∣ n := by
    obtain ⟨k, hk⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    refine ⟨81 * 5 ^ k * 23 ^ u * p ^ b * q ^ c * r ^ d * s ^ e, ?_⟩
    dsimp only [n, M3, M2, M1, M0]
    rw [hk, pow_succ]
    ring
  have h23_dvd_n : 23 ∣ n := by
    obtain ⟨k, hk⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
    refine ⟨81 * 5 ^ a * 23 ^ k * p ^ b * q ^ c * r ^ d * s ^ e, ?_⟩
    dsimp only [n, M3, M2, M1, M0]
    rw [hk, pow_succ]
    ring
  have hS4_m3 : S4 % 3 ≠ 0 :=
    mod_ne_zero_of_eq_mul_add hE_eq h3_dvd_n
      (by rcases hE_cases with h | h | h | h <;> rw [h] <;> decide)
  have hS4_m5 : S4 % 5 ≠ 0 :=
    mod_ne_zero_of_eq_mul_add hE_eq h5_dvd_n
      (by rcases hE_cases with h | h | h | h <;> rw [h] <;> decide)
  have hS4_m23 : S4 % 23 ≠ 0 :=
    mod_ne_zero_of_eq_mul_add hE_eq h23_dvd_n
      (by rcases hE_cases with h | h | h | h <;> rw [h] <;> decide)
  have factor_ndvd : ∀ m x y : ℕ, (x * y) % m ≠ 0 → x % m ≠ 0 ∧ y % m ≠ 0 := by
    intro m x y hxy
    constructor
    · intro hx; apply hxy; rw [Nat.mul_mod, hx, zero_mul, Nat.zero_mod]
    · intro hy; apply hxy; rw [Nat.mul_mod, hy, mul_zero, Nat.zero_mod]
  have hm3_s : geoSum s e % 3 ≠ 0 := (factor_ndvd 3 _ _ hS4_m3).2
  have hm3_3 : S3 % 3 ≠ 0 := (factor_ndvd 3 _ _ hS4_m3).1
  have hm3_r : geoSum r d % 3 ≠ 0 := (factor_ndvd 3 _ _ hm3_3).2
  have hm3_2 : S2 % 3 ≠ 0 := (factor_ndvd 3 _ _ hm3_3).1
  have hm3_q : geoSum q c % 3 ≠ 0 := (factor_ndvd 3 _ _ hm3_2).2
  have hm3_1 : S1 % 3 ≠ 0 := (factor_ndvd 3 _ _ hm3_2).1
  have hm3_p : geoSum p b % 3 ≠ 0 := (factor_ndvd 3 _ _ hm3_1).2
  have hm3_0 : S0 % 3 ≠ 0 := (factor_ndvd 3 _ _ hm3_1).1
  have hm3_23 : geoSum 23 u % 3 ≠ 0 := (factor_ndvd 3 _ _ hm3_0).2
  have hm3_5 : geoSum 5 a % 3 ≠ 0 := (factor_ndvd 3 _ _ (factor_ndvd 3 _ _ hm3_0).1).2
  have hm5_s : geoSum s e % 5 ≠ 0 := (factor_ndvd 5 _ _ hS4_m5).2
  have hm5_3 : S3 % 5 ≠ 0 := (factor_ndvd 5 _ _ hS4_m5).1
  have hm5_r : geoSum r d % 5 ≠ 0 := (factor_ndvd 5 _ _ hm5_3).2
  have hm5_2 : S2 % 5 ≠ 0 := (factor_ndvd 5 _ _ hm5_3).1
  have hm5_q : geoSum q c % 5 ≠ 0 := (factor_ndvd 5 _ _ hm5_2).2
  have hm5_1 : S1 % 5 ≠ 0 := (factor_ndvd 5 _ _ hm5_2).1
  have hm5_p : geoSum p b % 5 ≠ 0 := (factor_ndvd 5 _ _ hm5_1).2
  have hm23_s : geoSum s e % 23 ≠ 0 := (factor_ndvd 23 _ _ hS4_m23).2
  have hm23_3 : S3 % 23 ≠ 0 := (factor_ndvd 23 _ _ hS4_m23).1
  have hm23_r : geoSum r d % 23 ≠ 0 := (factor_ndvd 23 _ _ hm23_3).2
  have hm23_2 : S2 % 23 ≠ 0 := (factor_ndvd 23 _ _ hm23_3).1
  have hm23_q : geoSum q c % 23 ≠ 0 := (factor_ndvd 23 _ _ hm23_2).2
  have hm23_1 : S1 % 23 ≠ 0 := (factor_ndvd 23 _ _ hm23_2).1
  have hm23_p : geoSum p b % 23 ≠ 0 := (factor_ndvd 23 _ _ hm23_1).2
  -- Bound u < 8 and force u in {2, 4, 6}
  have hu_lt8 : u < 8 := by
    by_contra! hu8
    have h5 : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha2
    have h23 : 23 ^ 8 ≤ 23 ^ u := Nat.pow_le_pow_right (by decide) hu8
    have h2 : 69 ≤ p ^ b := hp69.trans (Nat.le_self_pow (by omega) p)
    have h3 : 71 ≤ q ^ c := (by omega : 71 ≤ q).trans (Nat.le_self_pow (by omega) q)
    have h4 : 73 ≤ r ^ d := (by omega : 73 ≤ r).trans (Nat.le_self_pow (by omega) r)
    have h6 : 75 ≤ s ^ e := (by omega : 75 ≤ s).trans (Nat.le_self_pow (by omega) s)
    have hprod : 81 * 5 ^ 2 * 23 ^ 8 * 69 * 71 * 73 * 75 ≤ n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5) h23) h2) h3) h4) h6
    have hB : B ≤ 81 * 5 ^ 2 * 23 ^ 8 * 69 * 71 * 73 * 75 := by norm_num [B]
    omega
  have hu_cases : u = 2 ∨ u = 4 ∨ u = 6 := by
    interval_cases u <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr rfl) | exact absurd hm3_23 (by decide)
  have hu2 : 2 ≤ u := by rcases hu_cases with rfl | rfl | rfl <;> omega
  -- Bound a < 14 and force a in {2, 4, 6, 8, 10, 12}
  have ha_lt14 : a < 14 := by
    by_contra! ha14
    have h5 : 5 ^ 14 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha14
    have h23 : 23 ^ 2 ≤ 23 ^ u := Nat.pow_le_pow_right (by decide) hu2
    have h2 : 69 ≤ p ^ b := hp69.trans (Nat.le_self_pow (by omega) p)
    have h3 : 71 ≤ q ^ c := (by omega : 71 ≤ q).trans (Nat.le_self_pow (by omega) q)
    have h4 : 73 ≤ r ^ d := (by omega : 73 ≤ r).trans (Nat.le_self_pow (by omega) r)
    have h6 : 75 ≤ s ^ e := (by omega : 75 ≤ s).trans (Nat.le_self_pow (by omega) s)
    have hprod : 81 * 5 ^ 14 * 23 ^ 2 * 69 * 71 * 73 * 75 ≤ n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5) h23) h2) h3) h4) h6
    have hB : B ≤ 81 * 5 ^ 14 * 23 ^ 2 * 69 * 71 * 73 * 75 := by norm_num [B]
    omega
  have ha_cases : a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8 ∨ a = 10 ∨ a = 12 := by
    interval_cases a <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) |
      exact absurd hm3_5 (by decide)
  have hS0_gt : 22 < S0 := by
    have h1 : 1 ≤ geoSum 5 a := geoSum_pos 5 a
    have h2 : 1 ≤ geoSum 23 u := geoSum_pos 23 u
    have h12 : 1 ≤ geoSum 5 a * geoSum 23 u := Nat.mul_pos h1 h2
    have hS0_eq : S0 = 121 * (geoSum 5 a * geoSum 23 u) := by dsimp only [S0]; ring
    rw [hS0_eq]
    exact lt_of_lt_of_le (by decide : 22 < 121) (Nat.le_mul_of_pos_right 121 h12)
  have hE_eq' : S0 * geoSum p b * geoSum q c * geoSum r d * geoSum s e =
      2 * (M0 * p ^ b * q ^ c * r ^ d) * s ^ e + E := by
    dsimp only [S4, S3, S2, S1, n, M3, M2, M1] at hE_eq
    rw [hE_eq]
    ring
  have hp_par : p % 2 = 1 := by obtain ⟨k, hk⟩ := hp_odd; omega
  have dispatch : ∀ pLo pHi fuel, checkRange a u pLo pHi fuel = true →
      2 ≤ pLo → pLo ≤ p → p < pHi → pLo % 2 = 1 → False := by
    intro pLo pHi fuel hok h2 hlo hhi hpar0
    exact checkPRange_sound hok h2 hlo hhi (by omega) hp_prime hp_odd (by omega) hb1 hpq
      hq_prime hq_odd (by omega) hc1 hqr hr_prime hr_odd (by omega) hd1 hrs (by omega) hs_odd he1
      hbound hM1_def hM2_def hM3_def hS0_gt habund hE_cases
      hm3_p hm5_p hm23_p hm3_q hm5_q hm23_q hm3_r hm5_r hm23_r hm3_s hm5_s hm23_s hE_eq'
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hu_cases with rfl | rfl | rfl
  · exact dispatch 69 167 52 case_2_2 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_2_4 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_2_6 (by decide) hp69 hp_lt_167 (by decide)
  · by_cases h1 : p < 81
    · exact dispatch 69 81 10 case_4_2_a (by decide) hp69 h1 (by decide)
    · by_cases h2 : p < 95
      · exact dispatch 81 95 10 case_4_2_b (by decide) (by omega) h2 (by decide)
      · exact dispatch 95 167 40 case_4_2_c (by decide) (by omega) hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_4_4 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_4_6 (by decide) hp69 hp_lt_167 (by decide)
  · by_cases h1 : p < 95
    · exact dispatch 69 95 16 case_6_2_a (by decide) hp69 h1 (by decide)
    · exact dispatch 95 167 40 case_6_2_b (by decide) (by omega) hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_6_4 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_6_6 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_8_2 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_8_4 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_8_6 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_10_2 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_10_4 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_10_6 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_12_2 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_12_4 (by decide) hp69 hp_lt_167 (by decide)
  · exact dispatch 69 167 52 case_12_6 (by decide) hp69 hp_lt_167 (by decide)

end OMA.E470R2H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H4_R1_H1_R1.H2 :=
  OMA.E470R2H2.main_body
