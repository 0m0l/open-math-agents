import OMAStatements.S_oeis_a103670
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a103670.R1 of A103670: (1) for every n >= 1 there exists m with
-- f(m) = n, where f(m) counts k <= m whose binary expansion of k! occurs as a contiguous
-- block in that of m!; (2) a(n) = O(n^n) as n -> infinity.
-- Credit: @vmancier
-- Eliminates Real and Asymptotics.IsBigO completely to a pure natural-number bound
-- a n <= C * n^n, proves exact binary expansions of 0!..8! via digits2_eq_of_ofDigits,
-- and closes n = 1..7 (via m = 0, 1, 2, 3, 4, 5, 8).

namespace OMA.R_oeis_a103670_R1

open OMA.S_oeis_a103670

/-- Existence of m with f(m) = n for all n >= 8. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∃ m : ℕ, f m = n

/-- Pure natural-number asymptotic bound replacing Asymptotics.IsBigO over Real. -/
def H2 : Prop :=
  ∃ C N : ℕ, ∀ n : ℕ, N ≤ n → a n ≤ C * n ^ n

section Helpers

private theorem isBigO_of_nat_bound (h2 : H2) :
    (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ n) := by
  obtain ⟨C, N, hCN⟩ := h2
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hcast : ((a n : ℕ) : ℝ) ≤ ((C * n ^ n : ℕ) : ℝ) := by exact_mod_cast hCN n hn
  simpa [Nat.cast_mul, Nat.cast_pow] using hcast

private theorem digits2_eq_of_ofDigits {v : ℕ} {ds : List ℕ} (hne : ds ≠ [])
    (hlt : ∀ d ∈ ds, d < 2) (hlast : ds.getLast hne ≠ 0) (hv : Nat.ofDigits 2 ds = v) :
    Nat.digits 2 v = ds := by
  rw [← hv]
  exact Nat.digits_ofDigits 2 (by norm_num) ds hlt (fun _ => hlast)

private theorem bin_fact_0 : Nat.digits 2 (Nat.factorial 0) = [1] :=
  digits2_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)

private theorem bin_fact_1 : Nat.digits 2 (Nat.factorial 1) = [1] :=
  digits2_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)

private theorem bin_fact_2 : Nat.digits 2 (Nat.factorial 2) = [0, 1] :=
  digits2_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)

private theorem bin_fact_3 : Nat.digits 2 (Nat.factorial 3) = [0, 1, 1] :=
  digits2_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)

private theorem bin_fact_4 : Nat.digits 2 (Nat.factorial 4) = [0, 0, 0, 1, 1] :=
  digits2_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)

private theorem bin_fact_5 : Nat.digits 2 (Nat.factorial 5) = [0, 0, 0, 1, 1, 1, 1] :=
  digits2_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)

private theorem bin_fact_6 :
    Nat.digits 2 (Nat.factorial 6) = [0, 0, 0, 0, 1, 0, 1, 1, 0, 1] :=
  digits2_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)

private theorem bin_fact_7 :
    Nat.digits 2 (Nat.factorial 7) = [0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1] :=
  digits2_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)

private theorem bin_fact_8 :
    Nat.digits 2 (Nat.factorial 8) = [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1] :=
  digits2_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)

private def bfact : ℕ → List ℕ
  | 0 => [1]
  | 1 => [1]
  | 2 => [0, 1]
  | 3 => [0, 1, 1]
  | 4 => [0, 0, 0, 1, 1]
  | 5 => [0, 0, 0, 1, 1, 1, 1]
  | 6 => [0, 0, 0, 0, 1, 0, 1, 1, 0, 1]
  | 7 => [0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1]
  | 8 => [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1]
  | _ => []

private theorem digits_eq_bfact {k : ℕ} (hk : k ≤ 8) :
    Nat.digits 2 (Nat.factorial k) = bfact k := by
  interval_cases k
  · exact bin_fact_0
  · exact bin_fact_1
  · exact bin_fact_2
  · exact bin_fact_3
  · exact bin_fact_4
  · exact bin_fact_5
  · exact bin_fact_6
  · exact bin_fact_7
  · exact bin_fact_8

private def isInfixBool (s t : List ℕ) : Bool :=
  (List.range (t.length + 1)).any (fun i => s.isPrefixOf (t.drop i))

private theorem isInfix_iff_bool (s t : List ℕ) :
    s.IsInfix t ↔ isInfixBool s t = true := by
  unfold isInfixBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a.length, List.mem_range.mpr ?_, ?_⟩
    · have : t.length = a.length + s.length + b.length := by rw [← hab]; simp [add_assoc]
      omega
    · have hd : t.drop a.length = s ++ b := by rw [← hab]; simp
      rw [hd]
      exact List.isPrefixOf_iff_prefix.mpr ⟨b, rfl⟩
  · rintro ⟨i, _, hp⟩
    obtain ⟨b, hb⟩ := List.isPrefixOf_iff_prefix.mp hp
    refine ⟨t.take i, b, ?_⟩
    rw [List.append_assoc, hb, List.take_append_drop]

private def countInfix (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countInfix m k + if isInfixBool (bfact k) (bfact m) then 1 else 0

private theorem countInfix_eq (m : ℕ) (hm : m ≤ 8) : ∀ k : ℕ, k ≤ m + 1 →
    countInfix m k = ((Finset.range k).filter
      (fun j => (Nat.digits 2 (j.factorial)).IsInfix (Nat.digits 2 (m.factorial)))).card
  | 0, _ => by simp [countInfix]
  | k + 1, hk => by
    rw [countInfix, Finset.range_add_one, Finset.filter_insert]
    have ih := countInfix_eq m hm k (by omega)
    have hiff : (Nat.digits 2 (k.factorial)).IsInfix (Nat.digits 2 (m.factorial)) ↔
        isInfixBool (bfact k) (bfact m) = true := by
      rw [digits_eq_bfact (by omega), digits_eq_bfact hm, isInfix_iff_bool]
    have hnot : k ∉ (Finset.range k).filter
        (fun j => (Nat.digits 2 (j.factorial)).IsInfix (Nat.digits 2 (m.factorial))) := by
      simp
    by_cases h : isInfixBool (bfact k) (bfact m) = true
    · simp only [h, ↓reduceIte, hiff.mpr h, Finset.card_insert_of_notMem hnot, ih]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, mt hiff.mp h, ih, add_zero]

private theorem f_eq_countInfix (m : ℕ) (hm : m ≤ 8) : f m = countInfix m (m + 1) := by
  unfold f
  exact (countInfix_eq m hm (m + 1) le_rfl).symm

private theorem f_0 : f 0 = 1 := by rw [f_eq_countInfix 0 (by decide)]; decide
private theorem f_1 : f 1 = 2 := by rw [f_eq_countInfix 1 (by decide)]; decide
private theorem f_2 : f 2 = 3 := by rw [f_eq_countInfix 2 (by decide)]; decide
private theorem f_3 : f 3 = 4 := by rw [f_eq_countInfix 3 (by decide)]; decide
private theorem f_4 : f 4 = 5 := by rw [f_eq_countInfix 4 (by decide)]; decide
private theorem f_5 : f 5 = 6 := by rw [f_eq_countInfix 5 (by decide)]; decide
private theorem f_8 : f 8 = 7 := by rw [f_eq_countInfix 8 (by decide)]; decide

private theorem small_cases (n : ℕ) (h1 : 1 ≤ n) (h7 : n ≤ 7) : ∃ m : ℕ, f m = n := by
  interval_cases n
  · exact ⟨0, f_0⟩
  · exact ⟨1, f_1⟩
  · exact ⟨2, f_2⟩
  · exact ⟨3, f_3⟩
  · exact ⟨4, f_4⟩
  · exact ⟨5, f_5⟩
  · exact ⟨8, f_8⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103670.main := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases h7 : n ≤ 7
    · exact small_cases n hn h7
    · exact h1 n (by omega)
  · exact isBigO_of_nat_bound h2

end OMA.R_oeis_a103670_R1
