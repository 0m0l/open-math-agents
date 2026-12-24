import OMAReductions.R_opg_sets_with_distinct_subset_sums_R1_H2_R1
import Mathlib

/-!
# Distinct Subset Sums: Exponential Pigeonhole Threshold (`190651 ≤ n`, `22 ≤ |S|`) and Top-Octave Split

Refines `opg-sets-with-distinct-subset-sums.R1.H2.R1.H2` by proving unconditionally:
1. From `S ⊆ Icc 1 n` and `21 * n < S.sum id`, we have `S.sum id ≤ S.card * n`, hence
   `22 ≤ S.card`.
2. From `HasDistinctSubsetSums S`, the subset-sum map injects `S.powerset` (`2 ^ S.card`
   subsets) into `Finset.range (S.sum id + 1)`, giving `2 ^ S.card ≤ S.sum id + 1 ≤ S.card * n + 1`.
3. By induction on `k ≥ 22`, `190650 * k + 1 < 2 ^ k`, which forces `190651 ≤ n` (upgrading
   the parent lower bound `42 ≤ n` by more than four orders of magnitude).

We then split the remaining high-energy, dyadically suffix-dense regime according to the
top-octave multiplicity `(S.filter (n / 2 < ·)).card` into `H1` (`5` to `7` elements in
`(n / 2, n]`) and `H2` (at least `8` elements in `(n / 2, n]`).
-/

namespace OMA.R_opg_sets_with_distinct_subset_sums_R1_H2_R1_H2_R1

open OMA.S_opg_sets_with_distinct_subset_sums

private lemma card_ge_22 {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (hsum : 21 * n < S.sum id) : 22 ≤ S.card := by
  have hle : S.sum id ≤ S.card * n := by
    calc S.sum id ≤ S.sum (fun _ => n) := Finset.sum_le_sum fun x hx => (Finset.mem_Icc.mp (hS hx)).2
      _ = S.card * n := by simp
  by_contra h
  have hlt : S.card ≤ 21 := by omega
  have hmul : S.card * n ≤ 21 * n := Nat.mul_le_mul_right n hlt
  omega

private lemma two_pow_card_le_sum_add_one {S : Finset ℕ} (hd : HasDistinctSubsetSums S) :
    2 ^ S.card ≤ S.sum id + 1 := by
  have hinj : Set.InjOn (fun A : Finset ℕ => A.sum id) (S.powerset : Set (Finset ℕ)) := by
    intro A hA B hB hEq
    exact hd A B (Finset.mem_powerset.mp (Finset.mem_coe.mp hA))
      (Finset.mem_powerset.mp (Finset.mem_coe.mp hB)) hEq
  have hsub : S.powerset.image (fun A : Finset ℕ => A.sum id) ⊆ Finset.range (S.sum id + 1) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨A, hA, rfl⟩
    rw [Finset.mem_range]
    have hle : A.sum id ≤ S.sum id := Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hA)
    omega
  calc 2 ^ S.card
      = S.powerset.card := (Finset.card_powerset S).symm
    _ = (S.powerset.image (fun A : Finset ℕ => A.sum id)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (S.sum id + 1)).card := Finset.card_le_card hsub
    _ = S.sum id + 1 := Finset.card_range _

private lemma linear_lt_two_pow (k : ℕ) (hk : 22 ≤ k) :
    190650 * k + 1 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    omega

private lemma n_ge_190651 {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (hd : HasDistinctSubsetSums S) (hsum : 21 * n < S.sum id) :
    190651 ≤ n ∧ 22 ≤ S.card ∧ 2 ^ S.card ≤ S.sum id + 1 := by
  have hk : 22 ≤ S.card := card_ge_22 hS hsum
  have hpow : 2 ^ S.card ≤ S.sum id + 1 := two_pow_card_le_sum_add_one hd
  have hsum_le : S.sum id ≤ S.card * n := by
    calc S.sum id ≤ S.sum (fun _ => n) := Finset.sum_le_sum fun x hx => (Finset.mem_Icc.mp (hS hx)).2
      _ = S.card * n := by simp
  have hlt : 190650 * S.card + 1 < 2 ^ S.card := linear_lt_two_pow S.card hk
  have hkn : 190650 * S.card < S.card * n := by omega
  have hn : 190651 ≤ n := by
    by_contra h
    have hnle : n ≤ 190650 := by omega
    have hmul : S.card * n ≤ S.card * 190650 := Nat.mul_le_mul_left S.card hnle
    omega
  exact ⟨hn, hk, hpow⟩

/-- Intermediate top-octave multiplicity (`5` to `7` elements in `(n / 2, n]`) with proved
thresholds `190651 ≤ n`, `22 ≤ S.card`, and `2 ^ S.card ≤ S.sum id + 1`. -/
def H1 : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (S : Finset ℕ), 190651 ≤ n → 22 ≤ S.card →
    S ⊆ Finset.Icc 1 n →
    HasDistinctSubsetSums S →
    2 ^ S.card ≤ S.sum id + 1 →
    21 * n < S.sum id →
    21 * n ^ 2 < S.sum (fun x => x ^ 2) →
    (∀ j : ℕ, 1 ≤ j → 2 ^ j ≤ n → j + 1 ≤ (S.filter (n / 2 ^ j < ·)).card) →
    (S.filter (n / 2 < ·)).card ∈ Finset.Icc 5 7 →
      (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + c

/-- Large top-octave multiplicity (at least `8` elements in `(n / 2, n]`) with proved
thresholds `190651 ≤ n`, `22 ≤ S.card`, and `2 ^ S.card ≤ S.sum id + 1`. -/
def H2 : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (S : Finset ℕ), 190651 ≤ n → 22 ≤ S.card →
    S ⊆ Finset.Icc 1 n →
    HasDistinctSubsetSums S →
    2 ^ S.card ≤ S.sum id + 1 →
    21 * n < S.sum id →
    21 * n ^ 2 < S.sum (fun x => x ^ 2) →
    (∀ j : ℕ, 1 ≤ j → 2 ^ j ≤ n → j + 1 ≤ (S.filter (n / 2 ^ j < ·)).card) →
    8 ≤ (S.filter (n / 2 < ·)).card →
      (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + c

theorem main :
    H1 → H2 → OMA.R_opg_sets_with_distinct_subset_sums_R1_H2_R1.H2 := by
  rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩
  refine ⟨max c1 c2, ?_⟩
  intro n S _hn42 hS hd hsum hsq hdense htop5
  obtain ⟨hn190, hk22, hpow⟩ := n_ge_190651 hS hd hsum
  by_cases htop7 : (S.filter (n / 2 < ·)).card ≤ 7
  · have hmem : (S.filter (n / 2 < ·)).card ∈ Finset.Icc 5 7 :=
      Finset.mem_Icc.mpr ⟨htop5, htop7⟩
    exact (hc1 n S hn190 hk22 hS hd hpow hsum hsq hdense hmem).trans
      (by linarith [le_max_left c1 c2])
  · exact (hc2 n S hn190 hk22 hS hd hpow hsum hsq hdense (by omega)).trans
      (by linarith [le_max_right c1 c2])

end OMA.R_opg_sets_with_distinct_subset_sums_R1_H2_R1_H2_R1
