import OMAStatements.S_oeis_a373321
import Mathlib

namespace A373321

open OMA.S_oeis_a373321

/-- `scan n l a b`: some cut of `l` has imbalance `n`, where `a` is the weight already on the left
and `b` the weight of `l` itself. One pass over the list. -/
def scan (n : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], a, b => Nat.dist a b == n
  | x :: l, a, b => Nat.dist a b == n || scan n l (a + x) (b - x)

theorem scan_iff (n : ℕ) : ∀ (l : List ℕ) (a b : ℕ),
    scan n l a b = true ↔
      ∃ i ≤ l.length, Nat.dist (a + (l.take i).sum) (b - (l.take i).sum) = n
  | [], a, b => by simp [scan]
  | x :: l, a, b => by
    rw [scan, Bool.or_eq_true, scan_iff n l (a + x) (b - x), beq_iff_eq]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, Nat.zero_le _, by simpa using h⟩
      · refine ⟨i + 1, by simpa using hi, ?_⟩
        simpa [Nat.add_assoc, Nat.sub_sub] using h
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => left; simpa using h
      | succ i =>
        right
        refine ⟨i, by simpa using hi, ?_⟩
        simpa [Nat.add_assoc, Nat.sub_sub] using h

theorem scan_sum_iff (n : ℕ) (L : List ℕ) :
    scan n L 0 L.sum = true ↔
      ∃ i ≤ L.length, Nat.dist (L.take i).sum (L.drop i).sum = n := by
  rw [scan_iff]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  have h := List.sum_take_add_sum_drop L i
  rw [Nat.zero_add, show L.sum - (L.take i).sum = (L.drop i).sum by omega]

/-- Bool test of the statement for one `n` below 1000. -/
def chk (n : ℕ) : Bool :=
  scan n (threeDigits n true) 0 (threeDigits n true).sum == decide (n ∈ listed)

theorem chk_c0 : ∀ n < 100, chk (n + 1) = true := by decide +kernel

theorem chk_c1 : ∀ n < 100, chk (n + 101) = true := by decide +kernel

theorem chk_c2 : ∀ n < 100, chk (n + 201) = true := by decide +kernel

theorem chk_c3 : ∀ n < 100, chk (n + 301) = true := by decide +kernel

theorem chk_c4 : ∀ n < 100, chk (n + 401) = true := by decide +kernel

theorem chk_c5 : ∀ n < 100, chk (n + 501) = true := by decide +kernel

theorem chk_c6 : ∀ n < 100, chk (n + 601) = true := by decide +kernel

theorem chk_c7 : ∀ n < 100, chk (n + 701) = true := by decide +kernel

theorem chk_c8 : ∀ n < 100, chk (n + 801) = true := by decide +kernel

theorem chk_c9 : ∀ n < 99, chk (n + 901) = true := by decide +kernel

theorem chk_all (n : ℕ) (h0 : 0 < n) (h : n < 1000) : chk n = true := by
  by_cases h0 : n < 101
  · have := chk_c0 (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at this
  by_cases h1 : n < 201
  · have := chk_c1 (n - 101) (by omega)
    rwa [show n - 101 + 101 = n by omega] at this
  by_cases h2 : n < 301
  · have := chk_c2 (n - 201) (by omega)
    rwa [show n - 201 + 201 = n by omega] at this
  by_cases h3 : n < 401
  · have := chk_c3 (n - 301) (by omega)
    rwa [show n - 301 + 301 = n by omega] at this
  by_cases h4 : n < 501
  · have := chk_c4 (n - 401) (by omega)
    rwa [show n - 401 + 401 = n by omega] at this
  by_cases h5 : n < 601
  · have := chk_c5 (n - 501) (by omega)
    rwa [show n - 501 + 501 = n by omega] at this
  by_cases h6 : n < 701
  · have := chk_c6 (n - 601) (by omega)
    rwa [show n - 601 + 601 = n by omega] at this
  by_cases h7 : n < 801
  · have := chk_c7 (n - 701) (by omega)
    rwa [show n - 701 + 701 = n by omega] at this
  by_cases h8 : n < 901
  · have := chk_c8 (n - 801) (by omega)
    rwa [show n - 801 + 801 = n by omega] at this
  by_cases h9 : n < 1000
  · have := chk_c9 (n - 901) (by omega)
    rwa [show n - 901 + 901 = n by omega] at this
  omega

theorem sum3_le : ∀ m < 1000,
    (threeDigits m true).sum ≤ 401 ∧ (threeDigits m false).sum ≤ 401 := by decide +kernel

theorem sum_letters_le (s : String) : (letters s).sum ≤ 26 * s.length := by
  unfold letters
  have h := List.sum_le_card_nsmul (s.toList.map fun c => min 26 (c.toNat - 64)) 26 (by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨c, -, rfl⟩ := hx
    exact min_le_left _ _)
  simpa [String.length_toList, mul_comm] using h

theorem spelling_small (scale : ℕ → String) (n : ℕ) (h0 : 0 < n) (h : n < 1000) :
    spelling scale n 0 = threeDigits n true := by
  rw [spelling, if_neg (by omega), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, spelling]
  simp [group]
  omega

theorem sum_group0_le (scale : ℕ → String) (m : ℕ) (hm : m < 1000) :
    (group scale m 0).sum ≤ 401 := by
  by_cases h0 : m = 0
  · simp [group, h0]
  · have e : group scale m 0 = threeDigits m true := by simp [group, h0]
    rw [e]
    exact (sum3_le m hm).1

theorem sum_group1_le (scale : ℕ → String) (m : ℕ) (hm : m < 1000) :
    (group scale m 1).sum ≤ 452 := by
  by_cases h0 : m = 0
  · simp [group, h0]
  · have e : group scale m 1 = (if m = 1 then [] else threeDigits m false) ++ mille := by
      simp [group, h0]
    have h3 := (sum3_le m hm).2
    have hmi : mille.sum = 51 := by simp [mille]
    rw [e, List.sum_append, hmi]
    split_ifs
    · simp
    · omega

theorem sum_groupK_le (scale : ℕ → String) (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    (m k : ℕ) (hm : m < 1000) : (group scale m (k + 2)).sum ≤ 420 + 520 * (k + 3) := by
  by_cases h0 : m = 0
  · simp [group, h0]
  · have e : group scale m (k + 2) =
        threeDigits m true ++ letters (scale (k + 2)) ++ (if m = 1 then [] else [19]) := by
      simp [group, h0]
    have h3 := (sum3_le m hm).1
    have hl := sum_letters_le (scale (k + 2))
    have hk := hs (k + 2) (by omega)
    rw [e, List.sum_append, List.sum_append]
    split_ifs
    · simp only [List.sum_nil]
      omega
    · simp only [List.sum_cons, List.sum_nil]
      omega

theorem sum_group_le (scale : ℕ → String) (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    (m k : ℕ) (hm : m < 1000) : (group scale m k).sum ≤ 420 + 520 * (k + 1) := by
  match k with
  | 0 => have := sum_group0_le scale m hm; omega
  | 1 => have := sum_group1_le scale m hm; omega
  | k + 2 => have := sum_groupK_le scale hs m k hm; omega

theorem arith_step (a S G q n : ℕ) (ha : 520 ≤ a) (hq : S ≤ (a + 520) * q) (hg : G ≤ a)
    (hn : 1000 * q ≤ n) (hpos : 1 ≤ n) : S + G ≤ a * n := by
  rcases Nat.eq_zero_or_pos q with hq0 | hq1
  · rw [hq0, Nat.mul_zero] at hq
    have h1 : a * 1 ≤ a * n := Nat.mul_le_mul_left a hpos
    omega
  · have h1 : a * (1000 * q) ≤ a * n := Nat.mul_le_mul_left a hn
    have h2 : a * 1 ≤ a * q := Nat.mul_le_mul_left a hq1
    have h3 : 520 * q ≤ a * q := Nat.mul_le_mul_right q ha
    nlinarith [h1, h2, h3]

theorem sum_spelling_le (scale : ℕ → String) (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1)) :
    ∀ n k, (spelling scale n k).sum ≤ (420 + 520 * (k + 1)) * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    rw [spelling]
    by_cases h0 : n = 0
    · simp [h0]
    · rw [if_neg h0, List.sum_append]
      have hg := sum_group_le scale hs (n % 1000) k (Nat.mod_lt _ (by norm_num))
      have hq := ih (n / 1000) (Nat.div_lt_self (by omega) (by norm_num)) (k + 1)
      have hn : 1000 * (n / 1000) ≤ n := Nat.mul_div_le n 1000
      have hpos : 1 ≤ n := by omega
      have hq' : (spelling scale (n / 1000) (k + 1)).sum ≤
          (420 + 520 * (k + 1) + 520) * (n / 1000) := hq.trans (le_of_eq (by ring))
      exact arith_step _ _ _ _ _ (by omega) hq' hg hn hpos

theorem sum_spelling_lt (scale : ℕ → String) (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    (n : ℕ) (hn : 1000 ≤ n) : (spelling scale n 0).sum < n := by
  have e0 : spelling scale n 0 =
      spelling scale (n / 1000) 1 ++ group scale (n % 1000) 0 := by
    rw [spelling, if_neg (by omega)]
  have e1 : spelling scale (n / 1000) 1 =
      spelling scale (n / 1000 / 1000) 2 ++ group scale (n / 1000 % 1000) 1 := by
    rw [spelling, if_neg (by omega)]
  have h2 := sum_spelling_le scale hs (n / 1000 / 1000) 2
  have g1 := sum_group1_le scale (n / 1000 % 1000) (Nat.mod_lt _ (by norm_num))
  have g0 := sum_group0_le scale (n % 1000) (Nat.mod_lt _ (by norm_num))
  rw [e0, e1, List.sum_append, List.sum_append]
  omega

end A373321

theorem OMA.solution : type_of% @OMA.S_oeis_a373321.main := by
  intro scale hs n hn
  by_cases h : n < 1000
  · rw [A373321.spelling_small scale n hn h]
    have hc := A373321.chk_all n hn h
    simp only [A373321.chk, beq_iff_eq] at hc
    rw [← A373321.scan_sum_iff, hc]
    simp
  · have hlt := A373321.sum_spelling_lt scale hs n (by omega)
    constructor
    · rintro ⟨i, _, hd⟩
      exfalso
      have hsum := List.sum_take_add_sum_drop (OMA.S_oeis_a373321.spelling scale n 0) i
      unfold Nat.dist at hd
      omega
    · intro hmem
      exfalso
      simp [OMA.S_oeis_a373321.listed] at hmem
      omega
