import OMAStatements.S_oeis_a338162
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Reduction oeis-a338162.R1 of A338162: every 4*n + 1 is x^2 + y^2 + z^2 + w^2
-- with z <= w and x^2 + 7*y^2 = 2^k.
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A338162
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658 (bit_union)

/- Two complementary reductions are combined:
1. Setting `x = 2*a`, `y = 2*b` (with `a^2 + 7*b^2 = 2^k`), `z = 2*u`, `w = 2*v + 1`
   gives `4*n + 1 = 4*(a^2 + b^2 + u^2 + v*(v + 1)) + 1`. A bitmask convolution of
   `u^2 + v*(v + 1)` (`u, v ≤ 1414`) with 22 values of `a^2 + b^2`, plus explicit
   witnesses for the 10 remaining values, closes all `n ≤ 2000000`.
2. For `n > 2000000`, Fermat's two-squares theorem (`Nat.eq_sq_add_sq_iff`) eliminates
   `(z, w)` and `z ≤ w` completely (together with `Set.ncard` and `a n`), reducing the
   conjecture to the exact equivalent prime-factorization criterion in either the
   `(x, y) = (1, 0)` branch (`4*n = z^2 + w^2`) or the `(x, y) = (2*a, 2*b)` branch
   (`4*(n - (a^2 + b^2)) + 1 = z^2 + w^2`). -/

namespace OMA.R_oeis_a338162_R1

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

private theorem take_one_shift (n b : ℕ) (f : ℕ → ℕ)
    (h : ((List.range b).foldr (fun i acc => ((1 : ℕ) <<< f i) ||| acc) 0).testBit n = true) :
    ∃ j : ℕ, j < b ∧ n = f j := by
  obtain ⟨j, t, hj, heq, ht⟩ := take_shift 1 n b f h
  change (2 ^ 0 : ℕ).testBit t = true at ht
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at ht
  exact ⟨j, hj, by omega⟩

private theorem take_mask (a mask n : ℕ) (h : (a &&& mask).testBit n = true) :
    a.testBit n = true := by
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

private def sList : List ℕ :=
  [1, 2, 4, 8, 10, 16, 26, 32, 40, 160, 970, 1664, 1696, 1952, 2560, 7808,
   8192, 13952, 53920, 131072, 334568, 434176]

private theorem sList_valid (i : ℕ) (hi : i < 22) :
    ∃ a b k : ℕ, a ^ 2 + 7 * b ^ 2 = 2 ^ k ∧ sList[i]! = a ^ 2 + b ^ 2 := by
  interval_cases i
  · exact ⟨1, 0, 0, by norm_num, by norm_num [sList]⟩
  · exact ⟨1, 1, 3, by norm_num, by norm_num [sList]⟩
  · exact ⟨2, 0, 2, by norm_num, by norm_num [sList]⟩
  · exact ⟨2, 2, 5, by norm_num, by norm_num [sList]⟩
  · exact ⟨1, 3, 6, by norm_num, by norm_num [sList]⟩
  · exact ⟨4, 0, 4, by norm_num, by norm_num [sList]⟩
  · exact ⟨5, 1, 5, by norm_num, by norm_num [sList]⟩
  · exact ⟨4, 4, 7, by norm_num, by norm_num [sList]⟩
  · exact ⟨2, 6, 8, by norm_num, by norm_num [sList]⟩
  · exact ⟨4, 12, 10, by norm_num, by norm_num [sList]⟩
  · exact ⟨31, 3, 10, by norm_num, by norm_num [sList]⟩
  · exact ⟨40, 8, 11, by norm_num, by norm_num [sList]⟩
  · exact ⟨36, 20, 12, by norm_num, by norm_num [sList]⟩
  · exact ⟨44, 4, 11, by norm_num, by norm_num [sList]⟩
  · exact ⟨16, 48, 14, by norm_num, by norm_num [sList]⟩
  · exact ⟨88, 8, 13, by norm_num, by norm_num [sList]⟩
  · exact ⟨64, 64, 15, by norm_num, by norm_num [sList]⟩
  · exact ⟨104, 56, 15, by norm_num, by norm_num [sList]⟩
  · exact ⟨228, 44, 16, by norm_num, by norm_num [sList]⟩
  · exact ⟨256, 256, 19, by norm_num, by norm_num [sList]⟩
  · exact ⟨202, 542, 21, by norm_num, by norm_num [sList]⟩
  · exact ⟨576, 320, 20, by norm_num, by norm_num [sList]⟩

private def excList : List ℕ :=
  [0, 36030, 85315, 201679, 868597, 913543, 1183185, 1284516, 1607146, 1910560]

private theorem exc_witness (n : ℕ) (hn : n ∈ excList) :
    ∃ x y z w : ℕ, OMA.S_oeis_a338162.P n x y z w := by
  simp only [excList, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨20, 4, 8, 379, by norm_num, by norm_num, ⟨9, by norm_num⟩⟩
  · exact ⟨32, 0, 141, 566, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
  · exact ⟨16, 0, 85, 894, by norm_num, by norm_num, ⟨8, by norm_num⟩⟩
  · exact ⟨1, 0, 782, 1692, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨22, 2, 42, 1911, by norm_num, by norm_num, ⟨9, by norm_num⟩⟩
  · exact ⟨1, 0, 888, 1986, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨22, 2, 109, 2264, by norm_num, by norm_num, ⟨9, by norm_num⟩⟩
  · exact ⟨1, 0, 478, 2490, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  · exact ⟨1, 0, 536, 2712, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩

private theorem pos_a_of_exists (n : ℕ)
    (h : ∃ x y z w : ℕ, OMA.S_oeis_a338162.P n x y z w) :
    0 < OMA.S_oeis_a338162.a n := by
  obtain ⟨x, y, z, w, hP⟩ := h
  unfold OMA.S_oeis_a338162.a
  let S : Set (ℕ × ℕ × ℕ × ℕ) :=
    {t : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a338162.P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  let B : Finset (ℕ × ℕ × ℕ × ℕ) :=
    Finset.Iic (4 * n + 1) ×ˢ Finset.Iic (4 * n + 1) ×ˢ
      Finset.Iic (4 * n + 1) ×ˢ Finset.Iic (4 * n + 1)
  have hsub : S ⊆ (B : Set (ℕ × ℕ × ℕ × ℕ)) := by
    rintro ⟨x', y', z', w'⟩ ⟨heq, _, _⟩
    dsimp only at heq
    have hx : x' ≤ 4 * n + 1 := by nlinarith
    have hy : y' ≤ 4 * n + 1 := by nlinarith
    have hz : z' ≤ 4 * n + 1 := by nlinarith
    have hw : w' ≤ 4 * n + 1 := by nlinarith
    simp [B, hx, hy, hz, hw]
  exact (Set.ncard_pos (B.finite_toSet.subset hsub)).mpr ⟨(x, y, z, w), hP⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem checked (n : ℕ) (hhi : n ≤ 2000000) :
    ∃ x y z w : ℕ, OMA.S_oeis_a338162.P n x y z w := by
  by_cases hexc : n ∈ excList
  · exact exc_witness n hexc
  let want : ℕ := 2 ^ 2000001 - 1
  let add := fun (m : ℕ) (f : ℕ → ℕ) (b : ℕ) =>
    ((List.range b).foldr (fun i acc => (m <<< f i) ||| acc) 0) &&& want
  let A := add 1 (fun u => u ^ 2) 1415
  let T2 := add A (fun v => v * (v + 1)) 1415
  let D := add T2 (fun i => sList[i]!) 22
  let E := excList.foldr (fun e acc => ((1 : ℕ) <<< e) ||| acc) 0
  have cert : want &&& (D ||| E) = want := by decide +kernel
  have goal : want.testBit n = true := by
    change ((2 ^ 2000001 - 1 : ℕ).testBit n) = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have hE : E.testBit n = false := by
    by_contra hne
    have htrue : E.testBit n = true := by cases h : E.testBit n <;> simp_all
    obtain ⟨e, he, hit⟩ := (bit_union excList (fun e => (1 : ℕ) <<< e) n).mp htrue
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
    have ht : (1 : ℕ).testBit (n - e) = true := hit.2
    change (2 ^ 0 : ℕ).testBit (n - e) = true at ht
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at ht
    have hne_eq : n = e := by omega
    exact hexc (hne_eq ▸ he)
  have hit := congrArg (fun t : ℕ => t.testBit n) cert
  change (want &&& (D ||| E)).testBit n = want.testBit n at hit
  rw [Nat.testBit_and, Nat.testBit_or, goal, Bool.true_and, hE, Bool.or_false] at hit
  obtain ⟨i, r1, hi, e1, h1⟩ := take_shift T2 n 22 (fun i => sList[i]!) (take_mask _ want n hit)
  obtain ⟨v, r2, _, e2, h2⟩ :=
    take_shift A r1 1415 (fun v => v * (v + 1)) (take_mask _ want r1 h1)
  obtain ⟨u, _, e3⟩ := take_one_shift r2 1415 (fun u => u ^ 2) (take_mask _ want r2 h2)
  obtain ⟨a, b, k, h7, hs⟩ := sList_valid i hi
  refine ⟨2 * a, 2 * b, min (2 * u) (2 * v + 1), max (2 * u) (2 * v + 1), ?_, min_le_max,
    ⟨k + 2, ?_⟩⟩
  · have hmin : min (2 * u) (2 * v + 1) ^ 2 + max (2 * u) (2 * v + 1) ^ 2 =
        (2 * u) ^ 2 + (2 * v + 1) ^ 2 := by
      rcases le_total (2 * u) (2 * v + 1) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle]; ring
    nlinarith
  · calc (2 * a) ^ 2 + 7 * (2 * b) ^ 2 = 4 * (a ^ 2 + 7 * b ^ 2) := by ring
      _ = 4 * 2 ^ k := by rw [h7]
      _ = 2 ^ (k + 2) := by ring

private theorem exists_of_branch
    (n : ℕ)
    (hbr : (∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) ∨
      ∃ a b k : ℕ, a ^ 2 + 7 * b ^ 2 = 2 ^ k ∧ a ^ 2 + b ^ 2 ≤ n ∧
        ∀ q ∈ (4 * (n - (a ^ 2 + b ^ 2)) + 1).primeFactors, q % 4 = 3 →
          Even (padicValNat q (4 * (n - (a ^ 2 + b ^ 2)) + 1))) :
    ∃ x y z w : ℕ, OMA.S_oeis_a338162.P n x y z w := by
  rcases hbr with h0 | ⟨a, b, k, h7, hle, hfac⟩
  · obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_iff.mpr h0
    refine ⟨1, 0, min (2 * u) (2 * v), max (2 * u) (2 * v), ?_, min_le_max, ⟨0, by norm_num⟩⟩
    have hmin : min (2 * u) (2 * v) ^ 2 + max (2 * u) (2 * v) ^ 2 =
        (2 * u) ^ 2 + (2 * v) ^ 2 := by
      rcases le_total (2 * u) (2 * v) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; ring
    nlinarith
  · obtain ⟨z, w, hzw⟩ := Nat.eq_sq_add_sq_iff.mpr hfac
    refine ⟨2 * a, 2 * b, min z w, max z w, ?_, min_le_max, ⟨k + 2, ?_⟩⟩
    · have hmin : min z w ^ 2 + max z w ^ 2 = z ^ 2 + w ^ 2 := by
        rcases le_total z w with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h]; ring
      calc (2 * a) ^ 2 + (2 * b) ^ 2 + min z w ^ 2 + max z w ^ 2
          = 4 * (a ^ 2 + b ^ 2) + (min z w ^ 2 + max z w ^ 2) := by ring
        _ = 4 * (a ^ 2 + b ^ 2) + (4 * (n - (a ^ 2 + b ^ 2)) + 1) := by rw [hmin, ← hzw]
        _ = 4 * n + 1 := by omega
    · calc (2 * a) ^ 2 + 7 * (2 * b) ^ 2 = 4 * (a ^ 2 + 7 * b ^ 2) := by ring
        _ = 4 * 2 ^ k := by rw [h7]
        _ = 2 ^ (k + 2) := by ring

/-- Two-squares prime-factorization reduction on (2000000, 1000000000]. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000000 < n → n ≤ 1000000000 →
    (∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) ∨
    ∃ a b k : ℕ, a ^ 2 + 7 * b ^ 2 = 2 ^ k ∧ a ^ 2 + b ^ 2 ≤ n ∧
      ∀ q ∈ (4 * (n - (a ^ 2 + b ^ 2)) + 1).primeFactors, q % 4 = 3 →
        Even (padicValNat q (4 * (n - (a ^ 2 + b ^ 2)) + 1))

/-- Two-squares prime-factorization reduction above 1000000000. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000 < n →
    (∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) ∨
    ∃ a b k : ℕ, a ^ 2 + 7 * b ^ 2 = 2 ^ k ∧ a ^ 2 + b ^ 2 ≤ n ∧
      ∀ q ∈ (4 * (n - (a ^ 2 + b ^ 2)) + 1).primeFactors, q % 4 = 3 →
        Even (padicValNat q (4 * (n - (a ^ 2 + b ^ 2)) + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338162.main := by
  intro h1 h2 n
  apply pos_a_of_exists
  by_cases hle : n ≤ 2000000
  · exact checked n hle
  by_cases hmid : n ≤ 1000000000
  · exact exists_of_branch n (h1 n (by omega) hmid)
  · exact exists_of_branch n (h2 n (by omega))

end OMA.R_oeis_a338162_R1
