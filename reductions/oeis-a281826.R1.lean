import OMAStatements.S_oeis_a281826
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

-- Reduction oeis-a281826.R1 of A281826: every n > 0 is x^3 + 2*y^3 + 3*z^3 + p(k) with k > 0.
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A281826
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658 (bit_union)

/- Uses Mathlib's partition generating function and Euler's pentagonal number
theorem to prove `pentagonalSeries ℤ * genFun 1 = 1` and verify `p(0)..p(40)`
from Euler's recurrence. A bitmask convolution of `x^3 + 2y^3 + 3z^3 + p(k)`
(`x ≤ 125`, `y ≤ 100`, `z ≤ 87`, `1 ≤ k ≤ 40`) then closes all `1 ≤ n ≤ 2000000`
with zero exceptions, leaving `n > 2000000` as `H1`. -/

namespace OMA.R_oeis_a281826_R1

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

private theorem bit_union (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (xs.foldr (fun t u => f t ||| u) 0).testBit i = true ↔
      ∃ t ∈ xs, (f t).testBit i = true := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨s, hs, hh⟩)
      · exact ⟨t, Or.inl rfl, h⟩
      · exact ⟨s, Or.inr hs, hh⟩
    · rintro ⟨s, rfl | hs, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, hs, h⟩

private theorem take_shift (m n b : ℕ) (f : ℕ → ℕ)
    (h : ((List.range b).foldr (fun i acc => (m <<< f i) ||| acc) 0).testBit n = true) :
    ∃ j t : ℕ, j < b ∧ n = f j + t ∧ m.testBit t = true := by
  obtain ⟨j, hj, hit⟩ := (bit_union (List.range b) (fun i => m <<< f i) n).mp h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  exact ⟨j, n - f j, List.mem_range.mp hj, by omega, hit.2⟩

private theorem part_pentagonal_mul_eq_one :
    let : TopologicalSpace ℤ := ⊥
    have : DiscreteTopology ℤ := ⟨rfl⟩
    pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = 1 := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h2 := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
  have h2' : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + ∑' j : ℕ, X ^ ((i + 1) * (j + 1)))
      (Nat.Partition.genFun (fun _ _ => (1 : ℤ))) := by
    have heq : (fun i : ℕ => (1 : ℤ⟦X⟧) + ∑' j : ℕ, X ^ ((i + 1) * (j + 1))) =
        fun i : ℕ => (1 : ℤ⟦X⟧) + ∑' j : ℕ, (1 : ℤ) • X ^ ((i + 1) * (j + 1)) := by
      funext i; congr 1; exact tsum_congr fun j => (one_zsmul ((X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))).symm
    exact heq ▸ h2
  have hmul : HasProd
      (fun i : ℕ => (1 - X ^ (i + 1) : ℤ⟦X⟧) *
        (1 + ∑' j : ℕ, X ^ ((i + 1) * (j + 1))))
      (pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ))) := h1.mul h2'
  have hone : ∀ i : ℕ,
      (1 - X ^ (i + 1) : ℤ⟦X⟧) * (1 + ∑' j : ℕ, X ^ ((i + 1) * (j + 1))) = 1 := by
    intro i
    have hS : ∀ d : ℕ,
        coeff d ((1 : ℤ⟦X⟧) + ∑' j : ℕ, X ^ ((i + 1) * (j + 1))) =
          if (i + 1) ∣ d then 1 else 0 := by
      intro d
      have hsumm : Summable fun j : ℕ => (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) := by
        convert Nat.Partition.summable_genFun_term (fun _ _ => (1 : ℤ)) i using 1
        funext j; exact (one_zsmul _).symm
      rw [map_add, hsumm.map_tsum (coeff d) (WithPiTopology.continuous_coeff _ _)]
      by_cases hd0 : d = 0
      · subst hd0
        simp [coeff_X_pow]
      · simp only [coeff_one, if_neg hd0, zero_add]
        by_cases hdvd : (i + 1) ∣ d
        · rw [if_pos hdvd]
          obtain ⟨q, hq⟩ := hdvd
          have hqpos : 1 ≤ q := by
            rcases q with _ | q
            · simp at hq; exact absurd hq hd0
            · omega
          rw [tsum_eq_single (q - 1)]
          · rw [coeff_X_pow, if_pos (by rw [hq, Nat.sub_add_cancel hqpos])]
          · intro j hj
            rw [coeff_X_pow, if_neg]
            intro heq
            have : q = j + 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) (hq.symm.trans heq)
            omega
        · rw [if_neg hdvd]
          have hts : (fun j : ℕ => coeff d ((X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))) = fun _ => 0 := by
            funext j
            rw [coeff_X_pow, if_neg]
            intro heq
            exact hdvd ⟨j + 1, heq⟩
          rw [hts, tsum_zero]
    ext d
    rw [sub_mul, one_mul, map_sub, hS d, coeff_X_pow_mul']
    by_cases hle : i + 1 ≤ d
    · rw [if_pos hle, hS (d - (i + 1))]
      have hiff : (i + 1) ∣ d ↔ (i + 1) ∣ d - (i + 1) := by
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          rw [hq, Nat.mul_sub_left_distrib, mul_one]
        · rintro ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩
          rw [mul_add, mul_one, ← hq]; omega
      rw [coeff_one, if_neg (show d ≠ 0 by omega)]
      by_cases hdvd : (i + 1) ∣ d
      · rw [if_pos hdvd, if_pos (hiff.mp hdvd), sub_self]
      · rw [if_neg hdvd, if_neg (mt hiff.mpr hdvd), sub_self]
    · rw [if_neg hle, sub_zero, coeff_one]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · rw [if_neg hd0, if_neg]
        rintro ⟨q, hq⟩
        rcases q with _ | q
        · simp at hq; exact hd0 hq
        · rw [mul_add, mul_one] at hq; omega
  have hfun : (fun i : ℕ => (1 - X ^ (i + 1) : ℤ⟦X⟧) *
        (1 + ∑' j : ℕ, X ^ ((i + 1) * (j + 1)))) = fun _ => 1 := funext hone
  rw [hfun] at hmul
  exact hmul.unique hasProd_one

private theorem part_recurrence (n : ℕ) :
    ∑ k ∈ range (n + 1),
      (pentagonalSeries ℤ).coeff k * (Fintype.card (Nat.Partition (n - k)) : ℤ) =
    if n = 0 then 1 else 0 := by
  have h := congrArg (coeff n) part_pentagonal_mul_eq_one
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one] at h
  rw [← h]
  apply sum_congr rfl
  intro k _
  simp [Nat.Partition.coeff_genFun]

private def pentCoeff (k : ℕ) : ℤ :=
  if k = 0 then 1
  else if k = 1 ∨ k = 2 then -1
  else if k = 5 ∨ k = 7 then 1
  else if k = 12 ∨ k = 15 then -1
  else if k = 22 ∨ k = 26 then 1
  else if k = 35 ∨ k = 40 then -1
  else 0

private theorem coeff_pentagonal_eq (k : ℕ) (hk : k ≤ 40) :
    (pentagonalSeries ℤ).coeff k = pentCoeff k := by
  have range_mem : k ∈ Set.range pentagonal ↔
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 7 ∨ k = 12 ∨ k = 15 ∨
      k = 22 ∨ k = 26 ∨ k = 35 ∨ k = 40 := by
    constructor
    · rintro ⟨m, rfl⟩
      have hm_bound : -5 ≤ m ∧ m ≤ 5 := by
        have h2 := two_mul_natCast_pentagonal m
        by_contra hc
        push Not at hc
        by_cases hpos : 6 ≤ m
        · nlinarith
        · have hneg : m ≤ -6 := by
            by_cases hle5 : m ≤ 5
            · have := hc; omega
            · omega
          nlinarith
      rcases hm_bound with ⟨hlo, hhi⟩
      interval_cases m <;> decide
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨-1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨-2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨-3, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨-4, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨-5, by decide⟩
  by_cases hm : k ∈ Set.range pentagonal
  · have hcases := range_mem.mp hm
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by simpa [pentCoeff, show pentagonal 0 = 0 by decide] using coeff_pentagonalSeries_pentagonal ℤ 0)
    · exact (by simpa [pentCoeff, show pentagonal 1 = 1 by decide] using coeff_pentagonalSeries_pentagonal ℤ 1)
    · exact (by simpa [pentCoeff, show pentagonal (-1) = 2 by decide] using coeff_pentagonalSeries_pentagonal ℤ (-1))
    · exact (by simpa [pentCoeff, show pentagonal 2 = 5 by decide] using coeff_pentagonalSeries_pentagonal ℤ 2)
    · exact (by simpa [pentCoeff, show pentagonal (-2) = 7 by decide] using coeff_pentagonalSeries_pentagonal ℤ (-2))
    · exact (by simpa [pentCoeff, show pentagonal 3 = 12 by decide] using coeff_pentagonalSeries_pentagonal ℤ 3)
    · exact (by simpa [pentCoeff, show pentagonal (-3) = 15 by decide] using coeff_pentagonalSeries_pentagonal ℤ (-3))
    · exact (by simpa [pentCoeff, show pentagonal 4 = 22 by decide] using coeff_pentagonalSeries_pentagonal ℤ 4)
    · exact (by simpa [pentCoeff, show pentagonal (-4) = 26 by decide] using coeff_pentagonalSeries_pentagonal ℤ (-4))
    · exact (by simpa [pentCoeff, show pentagonal 5 = 35 by decide] using coeff_pentagonalSeries_pentagonal ℤ 5)
    · exact (by simpa [pentCoeff, show pentagonal (-5) = 40 by decide] using coeff_pentagonalSeries_pentagonal ℤ (-5))
  · rw [coeff_pentagonalSeries_eq_zero ℤ hm]
    have hnot := mt range_mem.mpr hm
    push Not at hnot
    simp [pentCoeff, hnot]

private def partList : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627,
   792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310,
   14883, 17977, 21637, 26015, 31185, 37338]

private theorem partList_recurrence :
    ∀ n : Fin 41,
      ((List.range (n.val + 1)).map (fun k => pentCoeff k * (partList[n.val - k]! : ℤ))).sum =
        if n.val = 0 then 1 else 0 := by
  decide +kernel

private theorem card_partition_eq (n : ℕ) (hn : n ≤ 40) :
    Fintype.card (Nat.Partition n) = partList[n]! := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hrec := part_recurrence n
    have hchk : ∑ k ∈ range (n + 1), pentCoeff k * (partList[n - k]! : ℤ) =
        if n = 0 then 1 else 0 := by
      have hlist : ∀ (m : ℕ) (f : ℕ → ℤ),
          ((List.range m).map f).sum = ∑ k ∈ range m, f k := by
        intro m f
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ih, Finset.sum_range_succ]
      rw [← hlist]
      exact partList_recurrence ⟨n, by omega⟩
    have hsum_eq :
        ∑ k ∈ range (n + 1), (pentagonalSeries ℤ).coeff k * (Fintype.card (Nat.Partition (n - k)) : ℤ) =
        (Fintype.card (Nat.Partition n) : ℤ) +
          ∑ k ∈ Icc 1 n, pentCoeff k * (partList[n - k]! : ℤ) := by
      have hsplit : range (n + 1) = insert 0 (Icc 1 n) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsplit, sum_insert (by simp), coeff_pentagonal_eq 0 (by omega)]
      have hpc0 : pentCoeff 0 = 1 := rfl
      rw [hpc0, one_mul, Nat.sub_zero]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [mem_Icc] at hk
      rw [coeff_pentagonal_eq k (by omega), ih (n - k) (by omega) (by omega)]
    have hchk_split :
        ∑ k ∈ range (n + 1), pentCoeff k * (partList[n - k]! : ℤ) =
        (partList[n]! : ℤ) +
          ∑ k ∈ Icc 1 n, pentCoeff k * (partList[n - k]! : ℤ) := by
      have hsplit : range (n + 1) = insert 0 (Icc 1 n) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsplit, sum_insert (by simp)]
      simp [pentCoeff]
    rw [hsum_eq] at hrec
    rw [hchk_split] at hchk
    omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem checked (n : ℕ) (hlo : 0 < n) (hhi : n ≤ 2000000) :
    ∃ x y z k : ℕ, 0 < k ∧
      n = x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + Fintype.card (Nat.Partition k) := by
  let add := fun (m : ℕ) (f : ℕ → ℕ) (b : ℕ) =>
    (List.range b).foldr (fun i acc => (m <<< f i) ||| acc) 0
  let A := add 1 (fun x => x ^ 3) 126
  let B := add A (fun y => 2 * y ^ 3) 101
  let C := add B (fun z => 3 * z ^ 3) 88
  let D := add C (fun i => partList[i + 1]!) 40
  let want : ℕ := (2 ^ 2000000 - 1) <<< 1
  have cert : want &&& D = want := by decide +kernel
  have goal : want.testBit n = true := by
    change (((2 ^ 2000000 - 1 : ℕ) <<< 1).testBit n) = true
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have hit := congrArg (fun t : ℕ => t.testBit n) cert
  change (want &&& D).testBit n = want.testBit n at hit
  rw [Nat.testBit_and, goal, Bool.true_and] at hit
  obtain ⟨i, r1, hi, e1, h1⟩ := take_shift C n 40 (fun i => partList[i + 1]!) hit
  obtain ⟨z, r2, _, e2, h2⟩ := take_shift B r1 88 (fun z => 3 * z ^ 3) h1
  obtain ⟨y, r3, _, e3, h3⟩ := take_shift A r2 101 (fun y => 2 * y ^ 3) h2
  obtain ⟨x, r4, _, e4, h4⟩ := take_shift 1 r3 126 (fun x => x ^ 3) h3
  change (2 ^ 0 : ℕ).testBit r4 = true at h4
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h4
  refine ⟨x, y, z, i + 1, by omega, ?_⟩
  rw [card_partition_eq (i + 1) (by omega)]
  omega

/-- Remaining bounded range above two million through one billion. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000000 < n → n ≤ 1000000000 →
    ∃ x y z k : ℕ, 0 < k ∧
      n = x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + Fintype.card (Nat.Partition k)

/-- Remaining unbounded range above one billion. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000 < n →
    ∃ x y z k : ℕ, 0 < k ∧
      n = x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + Fintype.card (Nat.Partition k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281826.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2000000
  · exact checked n hn hle
  by_cases hmid : n ≤ 1000000000
  · exact h1 n (by omega) hmid
  · exact h2 n (by omega)

end OMA.R_oeis_a281826_R1
