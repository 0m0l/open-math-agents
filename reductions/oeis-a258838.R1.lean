import OMAStatements.S_oeis_a258838

/-!
Sun's ratio conjecture for practical numbers flanked by twin primes.
The integer-ratio question is stated separately in OEIS A258836. For a
nonintegral ratio in lowest terms, the remaining search is for one multiplier
shared by its two entries. Reciprocation removes the ordering choice.

Fourteen explicit centers certify all reduced ratios with entries at most
seven, including 6/7 = 2340/2730. Each center's subset-sum coverage and both
neighboring primes are checked below.
-/

namespace OMA.R_oeis_a258838_R1

open OMA.S_oeis_a258838

/-- A fresh divisor at most one above the covered interval leaves no gap. -/
private lemma represent (ds : List ℕ) (nd : ds.Nodup) (k : ℕ)
    (hk : k ≤ ds.foldr (fun d m => if d ≤ m + 1 then m + d else m) 0) :
    ∃ s : Finset ℕ, s ⊆ ds.toFinset ∧ (∑ x ∈ s, x) = k := by
  induction ds generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp nd
    let m := ds.foldr (fun d m => if d ≤ m + 1 then m + d else m) 0
    change k ≤ (if d ≤ m + 1 then m + d else m) at hk
    by_cases small : k ≤ m
    · obtain ⟨s, hs, total⟩ := ih distinct k small
      exact ⟨s, hs.trans (by simp), total⟩
    · have step : d ≤ m + 1 := by
        by_contra noStep
        exact small (by simpa [noStep] using hk)
      rw [if_pos step] at hk
      have rem : k - d ≤ m := by omega
      obtain ⟨s, hs, total⟩ := ih distinct (k - d) rem
      have hd : d ∉ s := fun h => fresh (List.mem_toFinset.mp (hs h))
      refine ⟨insert d s, ?_, ?_⟩
      · simpa using Finset.insert_subset_insert d hs
      · rw [Finset.sum_insert hd, total]
        omega

set_option maxRecDepth 12000 in
private lemma small_ratios (a b : ℕ) (ha : a ∈ Finset.Icc 1 7) (hb : b ∈ Finset.Icc 1 7) :
    ∃ q q' : ℕ, IsSandwichOfSecondKind q ∧ IsSandwichOfSecondKind q' ∧ a * q = b * q' := by
  let centers : List ℕ := [4, 6, 12, 18, 30, 42, 60, 72, 180, 192, 240, 420, 2340, 2730]
  let divs := fun n : ℕ => ((List.range (n + 1)).filter fun d => decide (d ∣ n)).reverse
  have cert : ∀ c ∈ centers, 0 < c ∧ (c - 1).Prime ∧ (c + 1).Prime ∧
      (divs c).Nodup ∧ c ≤ (divs c).foldr (fun d m => if d ≤ m + 1 then m + d else m) 0 := by
    dsimp only [centers, divs]
    decide +kernel
  have good (q : ℕ) (hq : q ∈ centers) : IsSandwichOfSecondKind q := by
    obtain ⟨positive, leftPrime, rightPrime, distinct, coverage⟩ := cert q hq
    refine ⟨⟨positive, ?_⟩, leftPrime, rightPrime⟩
    intro k _ hk
    obtain ⟨s, hs, total⟩ := represent _ distinct k (hk.trans coverage)
    refine ⟨s, ?_, total⟩
    intro d hd
    have hm := List.mem_toFinset.mp (hs hd)
    simp only [divs, List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hm
    exact Nat.mem_divisors.mpr ⟨hm.2, positive.ne'⟩
  have table : ∀ i ∈ Finset.Icc 1 7, ∀ j ∈ Finset.Icc 1 7,
      ∃ q ∈ centers, ∃ q' ∈ centers, i * q = j * q' := by
    dsimp only [centers]
    decide +kernel
  obtain ⟨q, hq, q', hq', eq⟩ := table a ha b hb
  exact ⟨q, q', good q hq, good q' hq', eq⟩

/-- Integer ratios still needing a pair of centers. -/
def H1 : Prop := ∀ n : ℕ, 7 < n → ∃ t : ℕ,
  IsSandwichOfSecondKind t ∧ IsSandwichOfSecondKind (n * t)

/-- Proper reduced fractions with both entries greater than one. -/
def H2 : Prop := ∀ u v : ℕ, 1 < u → u < v → 7 < v → u.Coprime v → ∃ t : ℕ,
  IsSandwichOfSecondKind (u * t) ∧ IsSandwichOfSecondKind (v * t)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258838.main := by
  intro integers fractions
  have ordered (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) (cop : u.Coprime v) :
      ∃ q q' : ℕ, IsSandwichOfSecondKind q ∧ IsSandwichOfSecondKind q' ∧ u * q = v * q' := by
    by_cases small : v ≤ 7
    · exact small_ratios u v (Finset.mem_Icc.mpr ⟨hu, huv.trans small⟩)
        (Finset.mem_Icc.mpr ⟨hu.trans_le huv, small⟩)
    by_cases unit : u = 1
    · subst u
      obtain ⟨t, ht, hv⟩ := integers v (by omega)
      exact ⟨v * t, t, hv, ht, by simp⟩
    have unequal : u ≠ v := by
      rintro rfl
      exact unit (by simpa using cop)
    obtain ⟨t, htu, htv⟩ := fractions u v (by omega) (by omega) (by omega) cop
    exact ⟨v * t, u * t, htv, htu, by ac_rfl⟩
  intro a b ha hb
  obtain ⟨g, u, v, _, cop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hu := Nat.pos_of_mul_pos_right ha
  have hv := Nat.pos_of_mul_pos_right hb
  have reduced : ∃ q q' : ℕ, IsSandwichOfSecondKind q ∧ IsSandwichOfSecondKind q' ∧
      u * q = v * q' := by
    rcases le_total u v with h | h
    · exact ordered u v hu h cop
    · obtain ⟨q, q', hq, hq', eq⟩ := ordered v u hv h cop.symm
      exact ⟨q', q, hq', hq, eq.symm⟩
  obtain ⟨q, q', hq, hq', eq⟩ := reduced
  refine ⟨q, q', hq, hq', ?_⟩
  calc
    u * g * q = (u * q) * g := Nat.mul_right_comm _ _ _
    _ = (v * q') * g := congrArg (· * g) eq
    _ = v * g * q' := Nat.mul_right_comm _ _ _

end OMA.R_oeis_a258838_R1
